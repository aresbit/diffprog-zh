# 第12章: 线性否定与反向AD的可靠性 (Reverse AD with Linear Negation and Its Soundness)

> 原课程: An Introduction to Differentiable Programming, FoPSS 2023
> 主讲: Damiano Mazza (CNRS, LIPN, Universite Sorbonne Paris Nord)

---

## 一、本章概要 (Overview)

第11章介绍了回传器 (backpropagator) 的概念以及梯度计算的形式化框架。我们看到了反向模式 AD 的核心思想：将链式法则的计算顺序颠倒，从输出端向输入端逐层传播灵敏度 (sensitivity)。但那一章的讨论仍然是半形式化的——我们描述了回传器的行为，却没有在一个严格类型化 (typed) 的程序语言中精确刻画反向模式 AD 变换的结构。

本章的目标是在 PCF 的形式化框架中完成反向模式 AD 的构造和可靠性证明。这需要我们引入一个关键的数学工具——**线性否定 (linear negation)**，即线性逻辑中的线性蕴涵 (linear implication) 概念。这一工具之所以必要，是因为回传器在本质上是**线性函数**：给定一个输入灵敏度标量 $$a$$，回传器计算对上游的贡献，而这个过程关于 $$a$$ 是线性的。

本章的核心内容包括：

1. **线性类型的引入**: 在 PCF 中增加线性蕴涵类型 $$R \multimap A$$（从 $$R$$ 到 $$A$$ 的线性函数空间），以及线性变量和非线性变量的双区类型判断 (two-zone typing judgment)。
2. **线性因式分解规则 (linear factoring rule)** : `x* M + x* N` $$\to$$ `x* (M+N)`。这是保证反向 AD **效率**的关键优化——它避免了回传器代码的指数级膨胀。
3. **反向模式 AD 变换** $$\mathcal{D}\!\vec{\,}_E(-)$$: 以"答案类型" $$E$$ 为参数的类型层面和项层面变换。$$\mathcal{D}\!\vec{\,}_E(R) = R \times (R \multimap E)$$——原值和回传器的配对。
4. **模拟引理 (Simulation Lemma)**: $$M \to N$$ 蕴含 $$\mathcal{D}\!\vec{\,}(M) \to^* \mathcal{D}\!\vec{\,}(N)$$——反向模式的 AD 变换与程序归约的交换性。
5. **梯度提取 (gradient extraction)** : $$\text{grad}(M) = (\pi_2 \mathcal{D}\!\vec{\,}(M)[\langle x_1, \iota_1\rangle/x_1]\cdots[\langle x_n, \iota_n\rangle/x_n])\,1$$。用注入基 (injection basis) 播种 (seed) 回传器，然后在输出端施加单位灵敏度 $$1$$，**一次计算**即得到完整梯度向量。
6. **可靠性定理 (Soundness Theorem)** : $$\mathcal{D}\!\vec{\,}$$ 在 $$d(M)$$ 的稳定点上可靠，进而在几乎整个 $$d(M)$$ 上可靠——与前向 AD 相同的"几乎处处"保证。
7. **效率分析**: 在没有线性因式分解的情况下，回传器被复制，导致指数级膨胀。线性因式分解将简单程序的复杂度控制在 $$O(m)$$。
8. **文献简史 (1964-2023)** : 从 Wengert 的反向模式到 JAX 的实现，勾勒 AD 研究七十年的发展脉络。

本章最核心的洞察是：**线性逻辑为反向模式 AD 提供了天然的数学基础**。回传器的线性性质（对灵敏度标量的齐次性和可加性）恰好对应于线性函数的语义，而线性因式分解规则则是线性逻辑中"资源使用恰好一次"这一原则在程序变换层面的体现。

---

## 二、线性类型与PCF扩展 (Linear Types and PCF Extension)

### 2.1 为什么需要线性类型？

在第7章中，PCF 的类型系统只有三种类型构造器：基类型 $$R$$（实数）、积类型 $$A \times B$$、以及函数类型 $$A \to B$$。这个类型系统足以表达前向模式 AD 的变换——前向 AD 的"对偶值" $$(v, \dot{v})$$ 自然地建模为 $$R \times R$$（即积类型）。

然而，反向模式 AD 引入了**回传器 (backpropagator)** 的概念。回传器是一个函数，它接受"输出端的灵敏度"（一个标量 $$a : R$$）并产生"对输入端的贡献"（类型 $$E$$，通常是某个向量空间）。关键观察是：

> **回传器关于灵敏度参数是线性的。**

具体来说，如果回传器 $$b : R \multimap E$$ 接收灵敏度 $$a$$，那么：
- 齐次性 (homogeneity): $$b(\alpha \cdot a) = \alpha \cdot b(a)$$（将灵敏度放大 $$\alpha$$ 倍，贡献也放大 $$\alpha$$ 倍）
- 可加性 (additivity): $$b(a_1 + a_2) = b(a_1) + b(a_2)$$（两个灵敏度分别产生的贡献之和等于灵敏度和产生的贡献）

这两个性质恰好是**线性函数**的定义特征。在程序语言的类型系统中，我们需要一种方式来标记"这是一个线性函数"，以确保上述性质在语义层面成立，并允许编译器/变换器利用这些性质进行优化。

线性逻辑 (Linear Logic, Girard 1987) 提供了这样一种类型系统。在线性逻辑中，$$A \multimap B$$（线性蕴涵, linear implication）表示从 $$A$$ 到 $$B$$ 的函数，且**参数恰好被使用一次**。在我们的场景中，$$R \multimap E$$ 表示从实数到答案类型的线性函数——即回传器的类型。

### 2.2 扩展的类型系统

在标准 PCF 的基础上，我们增加线性蕴涵类型构造器：

$$
\boxed{\;A, B \;::=\; R \;\;\vert \;\; A \times B \;\;\vert \;\; A \to B \;\;\vert \;\; R \multimap A\;}
$$

**逐条解释**：

1. **$$R$$ (实数类型)** : 与 PCF 中相同，基类型。所有实数的集合。
2. **$$A \times B$$ (积类型)** : 有序对的类型，保持原有语义。
3. **$$A \to B$$ (函数类型)** : 一般（非线性）函数类型。PCF 的标准函数空间——函数可以使用其参数任意多次（包括零次或多次）。
4. **$$R \multimap A$$ (线性蕴涵)** : 这是新增的类型构造器。$$R \multimap A$$ 是从 $$R$$ 到 $$A$$ 的**线性函数**的类型。在语义上，类型为 $$R \multimap A$$ 的函数必须是 $$\mathbb{R}$$-线性的：对任意实数 $$\alpha, \beta$$ 和任意输入 $$x, y$$，满足 $$f(\alpha x + \beta y) = \alpha f(x) + \beta f(y)$$。

**为什么只允许 $$R$$ 作为线性蕴涵的源类型？** 在这个简化的系统中，我们只关心从实数出发的线性函数。这是因为回传器总是接收一个实数的灵敏度并产生贡献。更一般的系统可以允许 $$A \multimap B$$ 对任意类型 $$A, B$$，但在本课程的范围内，$$R \multimap A$$ 已经足够。这也是术语"线性否定"的来历：在线性逻辑中，$$R^\bot = R \multimap \bot$$ 但这里的记法 $$R \multimap A$$ 是受范畴论中紧致闭范畴 (compact closed category) 的启发。

### 2.3 双区类型判断 (Two-Zone Typing Judgments)

在引入线性类型后，类型上下文需要区分**非线性变量**和**线性变量**。前者可以被任意使用（零次、一次或多次），后者必须被恰好使用一次。这通过双区类型判断 (two-zone typing judgment) 来实现：

$$
\boxed{\;\Gamma; \Delta \vdash M : A\;}
$$

其中：
- $$\Gamma$$ 是**非线性上下文 (non-linear context)** : 包含可以任意使用的变量
- $$\Delta$$ 是**线性上下文 (linear context)** : 包含必须恰好使用一次的变量
- 分号 `;` 分隔两个区域

**直观理解**：在反向 AD 的语境中：
- 非线性变量 $$\Gamma$$ 包含程序中的常规变量（输入参数、中间变量等），它们可以被重复使用
- 线性变量 $$\Delta$$ 包含**回传器变量**，类型为 $$R \multimap A$$。这些回传器必须恰好被调用一次——每次调用消耗一个线性资源。线性因式分解规则允许我们将多个调用合并为一个，从而"节省"线性资源。

**类型规则（节选）**：

线性变量的使用规则（对应通常的变量规则）：

$$
\frac{}{\Gamma; x : A \vdash x : A}\;(\text{LinVar})
$$

非线性变量的提升规则 (dereliction)：

$$
\frac{\Gamma, x : A; \Delta \vdash M : B}{\Gamma, x : A; \Delta, x : A \vdash M : B}\;(\text{Der})
$$

实际上，完整的线性 PCF 类型系统超出了本章的范围。这里我们只需要知道：类型系统区分线性和非线性变量，并且线性因式分解规则在该类型系统中是可容许的。

### 2.4 线性因式分解规则 (Linear Factoring Rule)

这是线性 PCF 中最重要的归约规则，也是保证反向 AD 效率的关键：

$$
\boxed{\;x^*\,M + x^*\,N \;\longrightarrow\; x^*\,(M + N)\;}
$$

**记法约定**：
- $$x^*$$ 表示线性上下文中的一个变量，其类型为 $$R \multimap A$$
- $$x^*\,M$$ 表示将线性函数 $$x^*$$ 应用于参数 $$M$$（类型为 $$R$$）
- $$+$$ 是答案类型 $$A$$ 上的加法运算（在具体情形中，$$A$$ 通常是一个向量空间，加法即向量加法）
- $$M + N$$ 是 $$R$$ 上的实数加法

**规则的语义正确性**：这条规则之所以成立，正是因为 $$x^*$$ 是**线性函数**。对任意线性函数 $$f$$ 和任意标量 $$a, b$$，有：
$$
f(a) + f(b) = f(a + b)
$$
这是线性函数的基本性质（可加性）。因式分解规则将这个数学等式提升为程序归约规则。

**为什么这条规则至关重要？** 考虑反向 AD 变换产生的代码。原程序中的每个子表达式都会产生一个回传器。如果某个子表达式（及其回传器）在变换后的代码中出现多次，而没有因式分解，那么回传器会被**复制**——每次出现都需要独立计算。这导致：

1. **代码膨胀 (code bloat)** : 回传器的代码被重复嵌入
2. **计算浪费 (computational waste)** : 相同的回传器被多次执行

线性因式分解规则通过合并线性函数的多次应用来解决这个问题。我们将在第五部分通过具体示例展示其效果。

### 2.5 线性逻辑与反向AD的深层联系

引入线性类型绝非偶然。事实上，线性逻辑与反向模式 AD 之间存在深层范畴论对应：

1. **回传器是线性函数**: 回传器 $$b : R \multimap E$$ 对灵敏度参数的线性性 (linearity) 恰好对应线性蕴涵的语义。这不是一个巧合，而是反向模式 AD 的结构性质：链式法则中，每一层的导数（雅可比矩阵的转置）作用在"上游灵敏度"上，这个作用是线性的。

2. **线性否定与紧致闭范畴**: 在线性逻辑中，$$R \multimap E$$ 同构于 $$R^* \otimes E$$（其中 $$R^*$$ 是 $$R$$ 的对偶空间）。在有限维向量空间的范畴中，$$R^n \multimap R^m \cong (R^n)^* \otimes R^m \cong R^n \multimap R^m$$。回传器 $$R \multimap R^n$$ 恰好是梯度向量在类型层面的对应——一个协向量 (covector) / 线性泛函。

3. **资源敏感性 (resource sensitivity)** : 线性逻辑中"恰好使用一次"的约束与反向 AD 中"每个回传器恰好被调用一次以收集梯度贡献"的需求完全吻合。线性因式分解规则正是这种资源敏感性的程序变换层面表达。

---

## 三、反向模式AD变换 (The Reverse Mode AD Transformation)

### 3.1 变换的概览

反向模式 AD 变换记为 $$\mathcal{D}\!\vec{\,}_E(-)$$，其中下标 $$E$$ 是"答案类型 (answer type)"——即回传器产生的结果类型。在计算梯度时，$$E$$ 通常是 $$R^n$$（其中 $$n$$ 是输入变量的个数）。

变换的输入是一个 PCF 程序，输出是一个带线性类型的扩展 PCF 程序。这个变换是**类型驱动的 (type-directed)** : 我们先在类型层面定义变换，然后在项层面给出每个语法构造的变换规则。

**与前向 AD 的对比**：

| 特征 | 前向 AD ($$\mathcal{D}\!\vec{\,}(-)$$) | 反向 AD ($$\mathcal{D}\!\vec{\,}_E(-)$$) |
|---|---|---|
| 基类型变换 | $$\mathcal{D}\!\vec{\,}(R) = R \times R$$ | $$\mathcal{D}\!\vec{\,}_E(R) = R \times (R \multimap E)$$ |
| 导数分量 | 切线 (tangent): $$R$$ | 回传器 (backpropagator): $$R \multimap E$$ |
| 计算方向 | 输入 → 输出（与前向传播同步） | 输出 → 输入（对偶传播） |
| 复杂度 | $$O(n)$$ for $$f: R^n \to R$$ | $$O(m)$$ 与输入维度无关 |

### 3.2 类型层面的变换 (AD on Types)

对于任意答案类型 $$E$$，变换 $$\mathcal{D}\!\vec{\,}_E(-)$$ 在类型层面定义为：

#### 规则 T1：实数类型

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(R) := R \times (R \multimap E)\;}
$$

**推导与解释**：这是整个反向 AD 变换的核心定义。对于类型为 $$R$$ 的值，其 AD 版本需要同时携带：
1. **原值 (primal)** : 第一个分量 $$R$$，即原计算的结果
2. **回传器 (backpropagator)** : 第二个分量 $$R \multimap E$$，一个线性函数，接受"来自下游的灵敏度"（一个实数）并产生"向上游传递的贡献"（类型 $$E$$）

**逐步推导**：设原程序计算一个实数值 $$v \in R$$。在反向 AD 中，这个值需要参与反向传播：
- 当反向传播到达该子表达式时，它接收一个灵敏度 $$a : R$$（表示"输出对该子表达式的值有多敏感"）
- 子表达式需要将这个灵敏度"转发"给它的输入，产生贡献给答案类型 $$E$$

因此，$$\mathcal{D}\!\vec{\,}_E(R)$$ 的居民是 $$\langle v, b \rangle$$，其中：
- $$v : R$$ 是原值
- $$b : R \multimap E$$ 是回传器

**与前向 AD 的对比**：在前向 AD 中，$$\mathcal{D}\!\vec{\,}(R) = R \times R$$——第二个分量是一个实数（切线值/导数）。在反向 AD 中，第二个分量是一个**函数**（回传器）。这是两种模式的根本区别：
- 前向 AD 在同一次计算中传播导数**值**
- 反向 AD 构建一个延迟计算 (delayed computation) 的回传器，在反向传播阶段才求值

#### 规则 T2：积类型

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(A \times B) := \mathcal{D}\!\vec{\,}_E(A) \times \mathcal{D}\!\vec{\,}_E(B)\;}
$$

**推导**：积类型的 AD 变换是逐分量的。如果原类型是 $$A \times B$$，其中 $$A$$ 和 $$B$$ 各自有 AD 版本，那么 $$A \times B$$ 的 AD 版本就是两个 AD 版本的积。这保持了同态结构。

展开来看：
$$
\mathcal{D}\!\vec{\,}_E(R \times R) = \mathcal{D}\!\vec{\,}_E(R) \times \mathcal{D}\!\vec{\,}_E(R) = (R \times (R \multimap E)) \times (R \times (R \multimap E))
$$

一个实数对的 AD 版本包含四个分量：两个原值和两个回传器。

#### 规则 T3：函数类型

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(A \to B) := \mathcal{D}\!\vec{\,}_E(A) \to \mathcal{D}\!\vec{\,}_E(B)\;}
$$

**推导**：函数的 AD 版本接受"带 AD 信息的输入"并产生"带 AD 信息的输出"。这个定义与前向 AD 保持完全相同的结构——AD 变换是函子性的 (functorial)，与类型构造器交换。

展开函数类型 $$\mathcal{D}\!\vec{\,}_E(R \to R)$$：
$$
\mathcal{D}\!\vec{\,}_E(R \to R) = \mathcal{D}\!\vec{\,}_E(R) \to \mathcal{D}\!\vec{\,}_E(R) = (R \times (R \multimap E)) \to (R \times (R \multimap E))
$$

AD 版本的实函数接受原值-回传器对，产生原值-回传器对。这与直觉一致：反向 AD 中的函数不仅计算输出的原值，还负责将输入的回传器组合为输出的回传器（通过链式法则）。

#### 同态性质总结

完整的类型层面变换定义：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_E(R) &= R \times (R \multimap E) \\
\mathcal{D}\!\vec{\,}_E(A \times B) &= \mathcal{D}\!\vec{\,}_E(A) \times \mathcal{D}\!\vec{\,}_E(B) \\
\mathcal{D}\!\vec{\,}_E(A \to B) &= \mathcal{D}\!\vec{\,}_E(A) \to \mathcal{D}\!\vec{\,}_E(B)
\end{aligned}
$$

这三条规则定义了一个类型层面的**函子 (functor)** : $$\mathcal{D}\!\vec{\,}_E(-)$$ 保持类型的代数结构（积和指数），仅在基类型 $$R$$ 上进行非平凡的作用——将基类型映射为其"对偶对" (primal-backpropagator pair)。

### 3.3 项层面的变换 (AD on Terms)

现在我们在项层面定义 AD 变换。对于每个类型为 $$A$$ 的项 $$M$$，我们定义一个类型为 $$\mathcal{D}\!\vec{\,}_E(A)$$ 的项 $$\mathcal{D}\!\vec{\,}_E(M)$$。

#### 规则 E1：变量

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(x : A) := x : \mathcal{D}\!\vec{\,}_E(A)\;}
$$

**解释**：变量的 AD 变换只改变其类型标注。变量在变换后的程序中引用一个带 AD 信息的值（例如，如果 $$x : R$$，变换后 $$x$$ 引用一个 $$\langle v, b \rangle$$ 对）。

#### 规则 E2：实常数

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(r) := \langle r, \lambda a.\,0 \rangle\;}
$$

**逐步推导**：

**步骤 1：分析常数的数学性质。** 常数 $$r$$ 关于任何输入的偏导数都是 $$0$$。因此，无论输出端的灵敏度是多少，常数对输入的贡献都是零。

**步骤 2：构造回传器。** 回传器需要接收一个灵敏度 $$a : R$$ 并返回一个答案类型 $$E$$ 的值。对于常数，这个返回值应该是 $$0$$（即答案类型 $$E$$ 的零元素）。因此回传器是常零函数 $$\lambda a.\,0$$。

**步骤 3：打包结果。** 原值是 $$r$$ 本身，回传器是 $$\lambda a.\,0$$，两者配对：$$\langle r, \lambda a.\,0 \rangle$$。

**推导验证**：设数学语义为 $$\llbracket r \rrbracket(\vec{x}) = r$$。则对于任意输入方向，$$\frac{\partial r}{\partial x_i} = 0$$。因此反向传播时，回传器应该对任何上游灵敏度都返回零——恰好是 $$\lambda a.\,0$$。

**零的后端类型**：注意这里的 $$0$$ 是答案类型 $$E$$ 的零元素。当 $$E = R^n$$ 时，$$0$$ 表示 $$n$$ 维零向量 $$(0, \ldots, 0)$$。

#### 规则 E3：配对

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(\langle M, N \rangle) := \langle \mathcal{D}\!\vec{\,}_E(M), \mathcal{D}\!\vec{\,}_E(N) \rangle\;}
$$

**推导**：与前向 AD 一样，配对操作在 AD 变换下保持结构——分别变换两个分量，然后配对。类型检查：

$$
\frac{\mathcal{D}\!\vec{\,}_E(M) : \mathcal{D}\!\vec{\,}_E(A) \quad \mathcal{D}\!\vec{\,}_E(N) : \mathcal{D}\!\vec{\,}_E(B)}{\langle \mathcal{D}\!\vec{\,}_E(M), \mathcal{D}\!\vec{\,}_E(N) \rangle : \mathcal{D}\!\vec{\,}_E(A) \times \mathcal{D}\!\vec{\,}_E(B) = \mathcal{D}\!\vec{\,}_E(A \times B)}
$$

#### 规则 E4：投影

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(\pi_i M) := \pi_i\,\mathcal{D}\!\vec{\,}_E(M)\;}
$$

**推导**：投影的 AD 变换就是对其参数 AD 变换的结果做投影。由于 $$\mathcal{D}\!\vec{\,}_E(M)$$ 已经是一个带有回传器的对（或对的嵌套），投影会提取正确的分量及其回传器。

#### 规则 E5：λ-抽象（递归函数定义）

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(\lambda f(x).\, M) := \lambda f(x).\, \mathcal{D}\!\vec{\,}_E(M)\;}
$$

**推导**：与前向 AD 一样，AD 变换穿过 λ-抽象，仅对函数体做变换。这是变换同态性的直接体现。

类型正确性的推导：

原 λ-抽象的推导：
$$
\frac{\Gamma, f : A \to B, x : A \vdash M : B}{\Gamma \vdash \lambda f(x).\, M : A \to B}
$$

AD 变换后的推导：
$$
\frac{\Gamma, f : \mathcal{D}\!\vec{\,}_E(A) \to \mathcal{D}\!\vec{\,}_E(B), x : \mathcal{D}\!\vec{\,}_E(A) \vdash \mathcal{D}\!\vec{\,}_E(M) : \mathcal{D}\!\vec{\,}_E(B)}{\Gamma \vdash \lambda f(x).\, \mathcal{D}\!\vec{\,}_E(M) : \mathcal{D}\!\vec{\,}_E(A) \to \mathcal{D}\!\vec{\,}_E(B)}
$$

这恰好是 $$\mathcal{D}\!\vec{\,}_E(A \to B)$$ 的居民。

#### 规则 E6：函数应用

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(M\,N) := \mathcal{D}\!\vec{\,}_E(M)\,\mathcal{D}\!\vec{\,}_E(N)\;}
$$

**推导**：函数应用的 AD 变换是同态的——分别变换函数和参数，然后做应用。这是变换最自然的规则。

类型检查：
- 假设 $$M : A \to B$$, $$N : A$$
- $$\mathcal{D}\!\vec{\,}_E(M) : \mathcal{D}\!\vec{\,}_E(A) \to \mathcal{D}\!\vec{\,}_E(B)$$
- $$\mathcal{D}\!\vec{\,}_E(N) : \mathcal{D}\!\vec{\,}_E(A)$$
- 因此 $$\mathcal{D}\!\vec{\,}_E(M)\,\mathcal{D}\!\vec{\,}_E(N) : \mathcal{D}\!\vec{\,}_E(B)$$ ✓

#### 规则 E7：条件分支

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(\mathbf{if}(P \leq 0; M, N)) := \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}_E(P) \leq 0; \mathcal{D}\!\vec{\,}_E(M), \mathcal{D}\!\vec{\,}_E(N))\;}
$$

**推导**：条件分支的 AD 变换保持分支结构不变。核心要点：
1. 条件 $$P$$ 的 AD 变换产生一个对，我们取其第一分量（原值）作为分支条件
2. 两个分支各自递归地做 AD 变换

这一规则与前向 AD 中条件分支的规则完全一致。条件本身不参与反向传播——控制流取决于原值，而非回传器。

#### 规则 E8：基本函数（核心规则）

这是整个反向 AD 变换中最核心、最复杂的规则。我们逐步推导：

$$
\boxed{\;\mathcal{D}\!\vec{\,}_E(f) := \lambda z.\, \left\langle f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle, \; \lambda a.\, \sum_{i=1}^{k} (\pi_2 z_i)(a \cdot \partial_i f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle) \right\rangle\;}
$$

**推导步骤**：

**第一步：理解输入结构。**

基本函数 $$f : R^k \to R$$ 的 AD 变换需要一个函数（λ-抽象），接受 $$k$$ 个"带 AD 信息的参数"。每个参数 $$z_i$$ 的类型为 $$\mathcal{D}\!\vec{\,}_E(R) = R \times (R \multimap E)$$，即一个原值-回传器对：
$$
z_i = \langle v_i, b_i \rangle, \quad v_i : R,\; b_i : R \multimap E
$$

其中 $$v_i = \pi_1 z_i$$ 是原值，$$b_i = \pi_2 z_i$$ 是回传器。

**第二步：计算原值（第一分量）。**

函数 $$f$$ 在原值上的结果：
$$
f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle = f(v_1, \ldots, v_k)
$$

这是 $$f$$ 在输入点上的原值结果——与常规函数调用无异。

**第三步：构造回传器（第二分量）——链式法则的逆向。**

现在我们需要构造一个回传器 $$R \multimap E$$。这个回传器接收"来自输出端的灵敏度" $$a : R$$，并产生"传递给输入端的贡献"（类型 $$E$$）。

根据**多元链式法则**（反向模式版）：
$$
\frac{\partial}{\partial v_i} \Big[ a \cdot f(v_1, \ldots, v_k) \Big] = a \cdot \frac{\partial f}{\partial v_i}(v_1, \ldots, v_k)
$$

这个值 $$a \cdot \partial_i f(v_1, \ldots, v_k)$$ 是需要传递给第 $$i$$ 个输入的灵敏度。

**第四步：将灵敏度传递给每个输入的回传器。**

第 $$i$$ 个输入的回传器 $$b_i = \pi_2 z_i : R \multimap E$$ 需要被调用，参数为第 $$i$$ 个输入的灵敏度：
$$
b_i(a \cdot \partial_i f\langle \pi_1 z \rangle) \in E
$$

将所有输入的贡献累加（通过 $$E$$ 上的加法）：
$$
\sum_{i=1}^{k} b_i(a \cdot \partial_i f\langle \pi_1 z \rangle)
$$

**第五步：打包为 λ-抽象。**

回传器是一个 λ-抽象，绑定灵敏度参数 $$a$$：
$$
\lambda a.\, \sum_{i=1}^{k} (\pi_2 z_i)(a \cdot \partial_i f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle)
$$

**第六步：打包原值和回传器。**

整个结果是一个对：
$$
\langle f\langle \pi_1 z \rangle, \; \lambda a.\, \sum_{i=1}^{k} (\pi_2 z_i)(a \cdot \partial_i f\langle \pi_1 z \rangle) \rangle
$$

外面再加一层 λ-抽象以绑定输入 $$z$$：
$$
\lambda z.\, \langle f\langle \pi_1 z \rangle, \; \lambda a.\, \sum_{i=1}^{k} (\pi_2 z_i)(a \cdot \partial_i f\langle \pi_1 z \rangle) \rangle
$$

**与前向 AD 基本函数规则的对比**：

前向 AD 的基本函数规则（回忆第7章）：
$$
\mathcal{D}\!\vec{\,}(f) = \lambda z.\, \left\langle f\langle \pi_1 z \rangle, \; \sum_{i=1}^{k} (\pi_2 z_i) \cdot \partial_i f\langle \pi_1 z \rangle \right\rangle
$$

反向 AD 的基本函数规则：
$$
\mathcal{D}\!\vec{\,}_E(f) = \lambda z.\, \left\langle f\langle \pi_1 z \rangle, \; \lambda a.\, \sum_{i=1}^{k} (\pi_2 z_i)(a \cdot \partial_i f\langle \pi_1 z \rangle) \right\rangle
$$

关键区别：
- **前向 AD** 的第二分量是一个实数——立即计算的导数线性组合
- **反向 AD** 的第二分量是一个 λ-抽象——延迟计算的回传器，它在绑定灵敏度 $$a$$ 后才求值

这正是两种模式本质差异的精确程序语言表达：前向模式"现在"计算导数，反向模式"以后"计算导数。

#### 具体示例：基本函数 $$\times$$ (乘法)

乘法 $$ \times : R^2 \to R$$ 的偏导数：
$$
\partial_1 \times (u, v) = v, \qquad \partial_2 \times (u, v) = u
$$

代入基本函数规则：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_E(\times) &= \lambda z.\, \Big\langle \times\langle \pi_1 z_1, \pi_1 z_2 \rangle, \\
&\qquad \lambda a.\, (\pi_2 z_1)(a \cdot \pi_1 z_2) + (\pi_2 z_2)(a \cdot \pi_1 z_1) \Big\rangle
\end{aligned}
$$

**解读**：
- 原值：$$\times(u, v) = u \cdot v$$
- 回传器：接收灵敏度 $$a$$，向第一个输入传递灵敏度 $$a \cdot v$$（通过 $$b_1$$），向第二个输入传递灵敏度 $$a \cdot u$$（通过 $$b_2$$），然后将两个回传器的结果相加

这精确对应了乘法的反向传播规则：如果我们有 $$y = u \cdot v$$，且下游灵敏度为 $$a = \frac{\partial L}{\partial y}$$，则：
$$
\frac{\partial L}{\partial u} = a \cdot v, \qquad \frac{\partial L}{\partial v} = a \cdot u
$$

这正是深度学习框架中 `MulBackward` 操作所执行的计算。

#### 具体示例：基本函数 $$\sin$$

正弦函数（一元，$$k=1$$）：
$$
\partial_1 \sin(x) = \cos(x)
$$

代入规则：
$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_E(\sin) &= \lambda z.\, \langle \sin\langle \pi_1 z_1 \rangle, \; \lambda a.\, (\pi_2 z_1)(a \cdot \cos\langle \pi_1 z_1 \rangle) \rangle
\end{aligned}
$$

对于输入 $$z_1 = \langle v, b \rangle$$，输出是：
- 原值：$$\sin(v)$$
- 回传器：$$\lambda a.\, b(a \cdot \cos(v))$$——将灵敏度 $$a$$ 乘以 $$\cos(v)$$ 后传递给输入的回传器

### 3.4 变换规则的完整总结表

| 项 $$M$$ | $$\mathcal{D}\!\vec{\,}_E(M)$$ |
|---|---|
| $$x : A$$ (变量) | $$x : \mathcal{D}\!\vec{\,}_E(A)$$ |
| $$r : R$$ (常数) | $$\langle r, \lambda a.\,0 \rangle$$ |
| $$\langle M, N \rangle$$ (配对) | $$\langle \mathcal{D}\!\vec{\,}_E(M), \mathcal{D}\!\vec{\,}_E(N) \rangle$$ |
| $$\pi_i M$$ (投影) | $$\pi_i\,\mathcal{D}\!\vec{\,}_E(M)$$ |
| $$\lambda f(x).\, M$$ (抽象) | $$\lambda f(x).\, \mathcal{D}\!\vec{\,}_E(M)$$ |
| $$M\,N$$ (应用) | $$\mathcal{D}\!\vec{\,}_E(M)\,\mathcal{D}\!\vec{\,}_E(N)$$ |
| $$\mathbf{if}(P \leq 0; M, N)$$ (条件) | $$\mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}_E(P) \leq 0; \mathcal{D}\!\vec{\,}_E(M), \mathcal{D}\!\vec{\,}_E(N))$$ |
| $$f : R^k \to R$$ (基本函数) | $$\lambda z.\, \langle f\langle \vec{\pi_1 z} \rangle, \lambda a.\, \sum_i (\pi_2 z_i)(a \cdot \partial_i f\langle \vec{\pi_1 z} \rangle) \rangle$$ |

---

## 四、模拟引理 (Simulation Lemma for Reverse Mode)

### 4.1 引理陈述

与前向 AD 一样，反向 AD 变换也需要满足模拟引理——程序执行与 AD 变换的交换性：

> **引理 (Simulation Lemma, Reverse Mode)** : 如果 $$M \to N$$（$$M$$ 一步归约到 $$N$$），则 $$\mathcal{D}\!\vec{\,}_E(M) \to^* \mathcal{D}\!\vec{\,}_E(N)$$（$$M$$ 的 AD 变换多步归约到 $$N$$ 的 AD 变换）。

用交换图表示：

$$
\begin{CD}
M @>{\text{归约}}>{\to}> N \\
@V{\mathcal{D}\!\vec{\,}_E(-)}VV @VV{\mathcal{D}\!\vec{\,}_E(-)}V \\
\mathcal{D}\!\vec{\,}_E(M) @>{\to^*}>> \mathcal{D}\!\vec{\,}_E(N)
\end{CD}
$$

### 4.2 证明概要

证明的结构与前向 AD（第7章）几乎完全平行，因为 $$\mathcal{D}\!\vec{\,}_E(-)$$ 在绝大部分语法构造上是同态的。我们快速过一遍各类情形，重点指出与前向 AD 的差异。

#### 情形 1：β-归约

原归约：
$$
M \equiv (\lambda f(x).\, M_0)\, N \to M_0[N/x][\lambda f(x).\, M_0 / f] \equiv N'
$$

AD 变换：
$$
\mathcal{D}\!\vec{\,}_E(M) \equiv (\lambda f(x).\, \mathcal{D}\!\vec{\,}_E(M_0))\,\mathcal{D}\!\vec{\,}_E(N)
$$

一步 β-归约即可得到 $$\mathcal{D}\!\vec{\,}_E(N')$$，因为 AD 变换与替换交换。

#### 情形 2：投影归约

原归约：
$$
M \equiv \pi_i\langle M_1, M_2 \rangle \to M_i \equiv N
$$

AD 变换后同样一步归约：
$$
\pi_i\langle \mathcal{D}\!\vec{\,}_E(M_1), \mathcal{D}\!\vec{\,}_E(M_2) \rangle \to \mathcal{D}\!\vec{\,}_E(M_i)
$$

#### 情形 3：条件分支归约

类似前向 AD，需要**两步**：先归约投影以提取原条件值，再应用条件归约。

#### 情形 4：基本函数应用归约

原归约：
$$
M \equiv f\langle r_1, \ldots, r_k \rangle \to \llbracket f \rrbracket(r_1, \ldots, r_k) \equiv N
$$

AD 变换：
$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_E(M) &\equiv \mathcal{D}\!\vec{\,}_E(f)\,\langle \mathcal{D}\!\vec{\,}_E(r_1), \ldots, \mathcal{D}\!\vec{\,}_E(r_k) \rangle \\
&= (\lambda z.\, \langle f\langle \vec{\pi_1 z} \rangle, \lambda a.\, \sum_i (\pi_2 z_i)(a \cdot \partial_i f\langle \vec{\pi_1 z} \rangle) \rangle)\,
\langle \langle r_1, \lambda a.0 \rangle, \ldots, \langle r_k, \lambda a.0 \rangle \rangle
\end{aligned}
$$

归约过程（多步）：
$$
\begin{aligned}
&\to \langle f\langle r_1, \ldots, r_k \rangle, \; \lambda a.\, \sum_i (\lambda b.0)(a \cdot \partial_i f\langle r_1, \ldots, r_k \rangle) \rangle \\
&\to \langle \llbracket f \rrbracket(r_1, \ldots, r_k), \; \lambda a.\,0 \rangle \quad (\text{每个回传器是常零函数，因此求和后仍是零})\\
&= \langle N, \lambda a.0 \rangle = \mathcal{D}\!\vec{\,}_E(N)
\end{aligned}
$$

关键观察：当所有输入都是常数时，每个回传器都是 $$\lambda b.0$$（常零函数）。无论灵敏度 $$a$$ 是多少，最终回传器的输出都是 $$0$$。这正是常数无导数的语义反映。

### 4.3 引理的意义

模拟引理保证了 AD 变换的**操作正确性 (operational correctness)** : 变换后的程序与原程序在计算行为上一致——
- 如果原程序 $$M$$ 归约到值 $$V$$，那么 $$\mathcal{D}\!\vec{\,}_E(M)$$ 归约到 $$\mathcal{D}\!\vec{\,}_E(V)$$
- AD 变换不会改变程序的控制流结构（条件和循环保持原样）
- 变换仅影响"如何计算"底层数值操作的方式（增加回传器的构造和组合）

---

## 五、梯度提取 (Gradient Extraction)

### 5.1 提取公式

现在到达本章最重要的实用结果——如何从 AD 变换后的程序中提取梯度。

给定程序 $$x_1 : R, \ldots, x_n : R \vdash M : R$$（即一个 $$n$$ 元实函数），我们定义其梯度计算程序为：

$$
\boxed{\;\text{grad}(M) := \left(\pi_2\; \mathcal{D}\!\vec{\,}_{R^n}(M)[\langle x_1, \iota_1\rangle / x_1]\cdots[\langle x_n, \iota_n\rangle / x_n]\right) \, 1\;}
$$

其中 $$\iota_i : R \multimap R^n$$ 是第 $$i$$ 个**注入 (injection)** : $$\iota_i(a) = (0, \ldots, 0, a, 0, \ldots, 0)$$，即只有第 $$i$$ 个位置为 $$a$$ 而其余位置为 $$0$$ 的 $$n$$ 维向量。

我们得到：
$$
x_1 : R, \ldots, x_n : R \vdash \text{grad}(M) : R^n
$$

### 5.2 公式的逐步推导

**步骤 1：选择答案类型。** 我们需要计算梯度 $$\nabla \llbracket M \rrbracket : R^n \to R^n$$。因此，回传器的目标类型应该能够容纳梯度向量，即选择 $$E = R^n$$。于是回传器的类型为 $$R \multimap R^n$$。

**步骤 2：播种回传器。** 对于每个输入变量 $$x_i$$，我们用一个"带初始回传器的对"来替换它：
$$
x_i \; \mapsto \; \langle x_i, \iota_i \rangle
$$

其中：
- 原值部分保持为 $$x_i$$（变量本身）
- 回传器部分为 $$\iota_i$$——将灵敏度注入到梯度向量的第 $$i$$ 个分量

这解释了 $$\iota_i$$ 的作用：当反向传播到达输入变量 $$x_i$$ 时，该变量接收到的灵敏度被"记录"到梯度向量的第 $$i$$ 个位置。

**步骤 3：应用 AD 变换并提取回传器。** $$\pi_2$$ 投影从 $$\mathcal{D}\!\vec{\,}_{R^n}(M)$$ 的结果中提取回传器分量（第二个分量）。根据 AD 变换的类型规则，$$\mathcal{D}\!\vec{\,}_{R^n}(M) : R \times (R \multimap R^n)$$，因此：
$$
\pi_2 \;\mathcal{D}\!\vec{\,}_{R^n}(M) : R \multimap R^n
$$

**步骤 4：施加单位灵敏度。** 将回传器应用于 $$1$$（输出端的单位灵敏度）：
$$
(\pi_2 \;\mathcal{D}\!\vec{\,}_{R^n}(M))\,1 : R^n
$$

**步骤 5：类型归整。** 最终得到类型为 $$R^n$$ 的程序。变量的最终类型为 $$R$$（而非 $$R \multimap R^n$$）是因为注入 $$\iota_i$$ 虽然类型为 $$R \multimap R^n$$，但整体表达式的结果类型最终归整为 $$R^n$$。

### 5.3 为什么一次计算就能得到整个梯度？

这是反向 AD 相对于前向 AD 的核心优势。让我们追踪梯度提取的执行过程：

**前向阶段 (forward pass)** : 当 $$\mathcal{D}\!\vec{\,}_{R^n}(M)$$ 执行时，原值分量（第一分量）按正常顺序计算——这等价于执行原程序 $$M$$。同时，回传器分量被构建为延迟计算 (delayed computation) 的结构——每个基本函数应用都会构造一个新的 λ-抽象。

**反向阶段 (backward pass)** : 当我们在结果上施加 $$\pi_2$$ 并应用于 $$1$$ 时，整个回传器链被"触发"：
1. 输出端的灵敏度 $$1 : R$$（标量）被发送到最外层基本函数的回传器
2. 该回传器根据链式法则计算每个输入的灵敏度，分发到下一层
3. 逐层传播直到到达输入变量
4. 注入 $$\iota_i$$ 将各自接收到的灵敏度"写入"到 $$R^n$$ 的相应位置
5. 最终结果是一个 $$n$$ 维向量——全部 $$n$$ 个偏导数

一次反向传播计算了全部 $$n$$ 个偏导数，而前向 AD 需要 $$n$$ 次前向传播。这解释了为什么反向 AD 的复杂度是 $$O(m)$$（$$m$$ 是原程序的操作数），与输入维度 $$n$$ 无关。

### 5.4 具体示例

考虑程序 $$M \equiv \lambda f(x).\, \times\!\langle x, \sin\langle x \rangle \rangle : R \to R$$，即 $$M(x) = x \cdot \sin(x)$$。我们来构造 $$\text{grad}(M)$$（注意这里 $$n=1$$，$$E = R$$）。

**步骤 1：$$\mathcal{D}\!\vec{\,}_R(M)$$。**

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_R(\lambda f(x).\, \times\!\langle x, \sin\langle x \rangle \rangle)
&= \lambda f(x).\, \mathcal{D}\!\vec{\,}_R(\times\!\langle x, \sin\langle x \rangle \rangle) \\
&= \lambda f(x).\, \mathcal{D}\!\vec{\,}_R(\times)\,\langle \mathcal{D}\!\vec{\,}_R(x), \mathcal{D}\!\vec{\,}_R(\sin)\,\mathcal{D}\!\vec{\,}_R(x) \rangle
\end{aligned}
$$

其中：
- $$\mathcal{D}\!\vec{\,}_R(x) = x : R \times (R \multimap R)$$
- $$\mathcal{D}\!\vec{\,}_R(\sin) = \lambda z.\, \langle \sin\langle \pi_1 z \rangle, \lambda a.\, (\pi_2 z)(a \cdot \cos\langle \pi_1 z \rangle) \rangle$$
- $$\mathcal{D}\!\vec{\,}_R(\times) = \lambda z.\, \langle \times\langle \pi_1 z_1, \pi_1 z_2 \rangle, \lambda a.\, (\pi_2 z_1)(a \cdot \pi_1 z_2) + (\pi_2 z_2)(a \cdot \pi_1 z_1) \rangle$$

**步骤 2：播种。** $$n=1$$ 时，$$\iota_1 : R \multimap R$$ 就是恒等函数 $$\lambda b.\,b$$（将灵敏度注入到一维空间就是自身）。替换 $$x \mapsto \langle x, \lambda b.\,b \rangle$$。

**步骤 3：提取梯度。** $$\text{grad}(M) = (\pi_2 \;\mathcal{D}\!\vec{\,}_R(M)[\langle x, \lambda b.b \rangle / x])\,1$$。

展开计算：
$$
\begin{aligned}
&\mathcal{D}\!\vec{\,}_R(M)[\langle x, \lambda b.b \rangle / x]\,1 \\
&= (\lambda f(x).\, \mathcal{D}\!\vec{\,}_R(\times)\,\langle x, \mathcal{D}\!\vec{\,}_R(\sin)\,x \rangle)[\langle x, \lambda b.b \rangle / x]\,1
\end{aligned}
$$

数值归约后，得到 $$\langle x \cdot \sin(x), \lambda a.\, (\lambda b.b)(a \cdot \sin(x)) + (\lambda b.b)(a \cdot x \cdot \cos(x)) \rangle$$。

施加 $$\pi_2$$ 然后应用于 $$1$$：
$$
(\lambda a.\, (a \cdot \sin(x)) + (a \cdot x \cdot \cos(x)))\,1 = \sin(x) + x \cdot \cos(x)
$$

这恰好是 $$M(x) = x \cdot \sin(x)$$ 的导数！一次反向传播计算出导数 $$\sin(x) + x \cdot \cos(x)$$，验证了 $$\text{grad}(M) = M'$$。

---

## 六、可靠性定理 (The Soundness Theorem)

### 6.1 可靠性定义

在微分域 $$d(M)$$ 的某个子集 $$S$$ 上，我们说 $$\mathcal{D}\!\vec{\,}_E$$ 是**可靠的 (sound)** ，如果：

$$
\boxed{\;\forall \vec{r} \in S, \;\; \llbracket \text{grad}(M) \rrbracket(\vec{r}) = \nabla \llbracket M \rrbracket(\vec{r})\;}
$$

也就是说，由 AD 变换计算出的梯度向量与数学上的梯度向量在 $$S$$ 上逐点相等。

### 6.2 可靠性定理

> **定理 (Soundness of Reverse Mode AD)** : 对于任意 PCF 程序 $$M$$，$$\mathcal{D}\!\vec{\,}_E$$ 在 $$d(M)$$ 的**稳定点 (stable points)** 上可靠。

这里的"稳定点"概念与前向 AD（第8-9章）中的定义相同：在稳定点处，程序的条件分支决策对输入的微小扰动保持稳定——即存在一个邻域，其中程序的所有分支决策与在该点处相同。

### 6.3 推论

> **推论 (Almost-Everywhere Soundness)** : 对于任意程序 $$M$$，集合
> $$
> \{\, \vec{r} \in d(M) \;\mid\; \llbracket \text{grad}(M) \rrbracket(\vec{r}) \neq \nabla \llbracket M \rrbracket(\vec{r}) \,\}
> $$
> 是一个**拟簇 (quasivariety)**。特别地，$$\mathcal{D}\!\vec{\,}_E$$ 在几乎整个 $$d(M)$$ 上可靠（不可靠点的集合具有勒贝格测度零）。

**"拟簇"的含义**：一个拟簇是有限个多项式方程的零点集的有限并。在几何上，这意味着不可靠点位于某种"代数曲面"上——它们是程序**分支边界和不可微点**的集合。由于超曲面在 $$R^n$$ 中具有勒贝格测度零，不可靠点的集合也具有勒贝格测度零。

### 6.4 与前向AD可靠性定理的关系

反向 AD 的可靠性定理与前向 AD 的可靠性定理具有完全相同的数学结构：

| 方面 | 前向 AD (第8-9章) | 反向 AD (本章) |
|---|---|---|
| 可靠性定义 | $$\llbracket \vec{D}(M) \rrbracket = \nabla \llbracket M \rrbracket$$ a.e. | $$\llbracket \text{grad}(M) \rrbracket = \nabla \llbracket M \rrbracket$$ a.e. |
| 可靠点 | 稳定点 | 稳定点 |
| 不可靠点集 | 拟簇 (测度零) | 拟簇 (测度零) |
| 证明方法 | 逻辑关系 | 可适配至反向模式 |

两种模式的可靠性证明都可以通过逻辑关系 (logical relations) 方法来完成，其核心都是：在程序执行路径稳定的点上，AD 变换计算的结果与链式法则给出的数学导数一致。

---

## 七、线性因式分解与效率 (Linear Factoring and Efficiency)

### 7.1 问题的根源：回传器复制

在没有线性因式分解规则的情况下，反向 AD 变换会产生严重低效的代码。考虑以下程序：

$$
M := (\lambda z.\, z \cdot \sin(z))\, N
$$

原程序先计算 $$N$$（其值绑定到 $$z$$），然后计算 $$z \cdot \sin(z)$$。注意这里 $$z$$ 被使用了**两次**——一次在乘法中，一次在正弦中。

**不需要因式分解的反向 AD 变换**：直接应用 AD 变换规则：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_E(M) &\equiv \mathcal{D}\!\vec{\,}_E((\lambda z.\, \times\!\langle z, \sin\langle z \rangle \rangle)\, N) \\
&= \mathcal{D}\!\vec{\,}_E(\lambda z.\, \times\!\langle z, \sin\langle z \rangle \rangle)\,\mathcal{D}\!\vec{\,}_E(N) \\
&= (\lambda z.\, \mathcal{D}\!\vec{\,}_E(\times\!\langle z, \sin\langle z \rangle \rangle))\,\mathcal{D}\!\vec{\,}_E(N)
\end{aligned}
$$

展开 $$\mathcal{D}\!\vec{\,}_E(\times\!\langle z, \sin\langle z \rangle \rangle)$$：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_E(\times) &\; \langle \mathcal{D}\!\vec{\,}_E(z), \mathcal{D}\!\vec{\,}_E(\sin\langle z \rangle) \rangle \\
&= \mathcal{D}\!\vec{\,}_E(\times) \; \langle z, (\lambda w.\, \langle \sin\langle \pi_1 w \rangle, \lambda a.\, (\pi_2 w)(a \cdot \cos\langle \pi_1 w \rangle) \rangle)\,z \rangle
\end{aligned}
$$

**关键观察**：$$z$$（类型为 $$R \times (R \multimap E)$$）在变换后的代码中出现了**两次**：
1. 一次作为 $$\mathcal{D}\!\vec{\,}_E(\times)$$ 的第一个输入
2. 一次作为 $$\mathcal{D}\!\vec{\,}_E(\sin)$$ 的输入

每次出现都携带了回传器分量。在反向传播时，如果将 $$N$$ 的回传器 (记作 $$\lambda b.B$$，其中 $$B$$ 是 $$N$$ 的回传器体) 代入这两个位置：

$$
\mathcal{D}\!\vec{\,}_E(M) \to^* (\lambda \langle z, z^* \rangle.\, \langle z \cdot \sin(z), \; \lambda a.\, z^*(a \cdot \sin(z)) + z^*(a \cdot z \cdot \cos(z)) \rangle)\,\langle r, \lambda b.B \rangle
$$

这里 $$z^* : R \multimap E$$ 是 $$z$$ 的回传器分量。注意回传器 $$\lambda b.B$$（即 $$N$$ 的回传器）出现了两次——一次在 $$z^*(a \cdot \sin(z))$$ 中，一次在 $$z^*(a \cdot z \cdot \cos(z))$$ 中。这意味着反向传播时，$$N$$ 的回传器体 $$B$$ 被**重复计算**了两次。

### 7.2 线性因式分解的拯救

线性因式分解规则：
$$
z^*\,M + z^*\,N \;\longrightarrow\; z^*\,(M+N)
$$

应用这条规则后：
$$
\lambda a.\, z^*(a \cdot \sin(z)) + z^*(a \cdot z \cdot \cos(z))
$$
归约为：
$$
\lambda a.\, z^*(a \cdot \sin(z) + a \cdot z \cdot \cos(z))
$$

现在回传器体 $$B$$ 只被计算**一次**（$$z^*$$ 只被调用一次，参数为两个灵敏度贡献的和），而不是两次。

### 7.3 更一般的爆炸问题

上述例子中回传器被复制了 2 次。在更复杂的程序中（例如深层嵌套的函数调用），回传器的复制可以呈**指数级增长**。考虑：

$$
M_n := (\lambda z.\, z \cdot (\lambda w.\, w \cdot (\cdots (z \cdot z)\cdots))\,N
$$

在一个有 $$n$$ 次引用的程序中，如果没有因式分解，回传器 $$\lambda b.B$$ 会被复制 $$2^n$$ 次。这被称为**反向 AD 的代码膨胀问题 (code explosion problem)**。

### 7.4 简单程序的效率保证

线性因式分解规则通过对程序的复杂度进行精确分析来保证效率：

**简单程序 (simple programs)** : 指不包含高阶函数的一阶程序。对于这类程序：

1. **2-函子性 (2-functoriality)** : AD 变换保持了程序的结构——程序的"骨架"（控制流、函数调用结构）在变换前后不变。这由模拟引理的形式化保证：每个基本操作被替换为对应的一组操作（原值计算 + 回传器构造），操作的映射是"函子性的"——变换后的程序与原程序的结构一一对应。

2. **线性因式分解保持线性复杂度** : 在简单程序中，每个变量的每次使用产生一个回传器调用。线性因式分解将同一变量的所有回传器调用合并为一次。因此，变换后程序的规模是 $$O(m)$$，其中 $$m$$ 是原程序的操作数。

**严格地说**：

- 对于**直线程序 (straight-line programs)** : 变换是一个保规模的同构——无分支、无循环时，每个变量恰好被定义一次，变换后规模与原程序相同（在因式分解后）
- 对于**简单程序 (simple programs)** : 变换后规模为 $$O(m)$$，由 2-函子性和因式分解共同保证

### 7.5 效率分析的交换图

Mazza 的幻灯片中给出了以下交换图来总结效率：

$$
\begin{array}{ccc}
\text{simple progs} & \xrightarrow{\;\mathcal{D}\!\vec{\,}\;} & \text{simple progs} \\
& O(m) \text{ (by 2-functoriality)} & \\[8pt]
m \text{ (原规模)} && \text{simple progs} \\
& \text{linear factoring} & \\[8pt]
\downarrow\;(-) && \uparrow \\
\text{straight-line progs} & \xrightarrow{\;\mathcal{D}\!\vec{\,}\;} & \text{straight-line progs} \sim \text{straight-line progs}
\end{array}
$$

**解读**：
- 简单程序通过线性因式分解被"正规化"为直线程序的形式
- 在这个正规化下，AD 变换是保规模的（变换后仍是直线程序，规模相同）
- 因此，简单程序的反向 AD 变换后的执行时间与原始程序在同一个数量级 $$O(m)$$

---

## 八、文献简史 (A Brief History of AD Research)

Mazza 在课程最后给出了一份"个人的、局部的"文献列表，勾勒了自动微分研究从 1964 年到 2023 年的发展脉络。我们在此翻译并添加中文注释以提供上下文。

### 1960年代-1980年代：奠基时期

- **1964 Wengert** : 反向模式 AD 的发明。Wengert 在 1964 年的一篇论文中首次描述了今天称为"反向模式自动微分"的方法，使用所谓的 **Wengert 列表 (Wengert list)** 来记录计算图并沿反向传播导数。这是反向传播算法的最早形式化描述，比 Rumelhart、Hinton 和 Williams (1986) 在神经网络背景下重新发现该算法早了 22 年。
  - 中文注释：Wengert 的工作在当时并未引起广泛注意，因为机器学习尚未兴起。直到深度学习繁荣后，自动微分的历史才被追溯至他的工作。

- **1976 Joss (博士论文)** : 前向模式 AD 作为（图灵完备的）直线程序上的程序变换。Joss 在其博士论文中第一次将前向 AD 形式化为一个**源到源的变换**，并证明了变换的正确性——即著名的 Joss 定理，保证变换在"几乎处处"的意义下可靠。这是本章及前几章可靠性理论的直接先驱。

- **1980 Speelpenning (博士论文)** : 直线程序上的反向传播 (backpropagation)。Speelpenning 在博士论文中独立地形式化了反向模式 AD，将其描述为直线程序上的变换。与 Wengert 不同，Speelpenning 的工作更偏向程序语言理论视角。

### 2008-2017：现代可微编程的诞生

- **2008 Pearlmutter 和 Siskind** : 反向传播是高阶的！可微编程的"前字母时代" (ante litteram)。这篇开创性论文做出了一个关键观察：反向传播本质上是一个**高阶函数**——给定一个程序（一阶函数），反向传播产生另一个程序（计算梯度的程序），而这个过程本身可以被高阶地表达。他们展示了如何在 λ-演算中形式化地定义可微性，为后来的可微编程研究奠定了基础。论文中使用了 λ-演算，这与本章中 Mazza 的方法有直接的精神传承。

- **2016 Abadi 等人** : TensorFlow 的发布。Google 发布了 TensorFlow，这是第一个被广泛采用的支持自动微分的深度学习框架。TensorFlow 使用静态计算图——先定义计算图，再在图上执行自动微分。这一设计反映了 Wengert 列表的思想。

- **2017 Paszke 等人** : PyTorch 的发布。Facebook 发布了 PyTorch，引入了**动态计算图 (define-by-run)** 的概念——计算图在每次前向传播时动态构建。PyTorch 中反向传播的实现本质上是将每次前向操作记录在一个"磁带 (tape)"上，然后在反向传播时重放。Tape-based 的反向 AD 对应于本章中回传器的延迟构造。

### 2018-2020：AD的范畴论和逻辑基础

- **2018 Elliott (ICFP)** : AD 是函子性的！Elliott 在 ICFP 2018 上发表了一篇影响深远的论文，论证了自动微分可以从**范畴论**的视角被理解为一个函子。前向 AD 是一个协变函子，反向 AD 是一个逆变函子——这为 AD 的类型层面变换提供了严格的数学基础。本章中 $$\mathcal{D}\!\vec{\,}_E(-)$$ 的同态定义就是函数性观点的具体体现。

- **2019 Wang, Zheng, Decker, Wu, Essertel, Rompf (ICFP)** : 反向传播作为类型化变换，完全一般化的高阶版本。这篇论文将反向 AD 形式化为 λ-演算上的类型化程序变换，支持高阶函数。与本章不同，Wang 等人处理的是一般的高阶语言，不需要线性类型的限制。

- **2020 Abadi 和 Plotkin (POPL)** : 一阶"内部"AD。Abadi 和 Plotkin 在 POPL 2020 发表了可微编程语言理论的重要论文，定义了一个带有内置微分操作的一阶语言。他们的方法是"内部的"——微分是语言的原语操作，而不是外部变换。这与本章的"外部变换"方法形成互补。

- **2020 Barthe, Crubille, Dal Lago, Gavazzo (ESOP)** : 通过逻辑关系证明正确性。这篇论文使用**逻辑关系 (logical relations)** 的方法来证明 AD 变换的正确性。逻辑关系是一种强大的程序等价性证明技术，在第9章中已被提及。

- **2020 Brunel, Mazza, Pagani (POPL)** : 带线性否定的反向模式 AD，简单类型 λ-演算。**这是本章内容的直接来源**。Brunel, Mazza 和 Pagani 在这篇 POPL 2020 论文中首次将反向模式 AD 形式化为简单类型 λ-演算中的变换，使用线性否定（线性蕴涵）来刻画回传器的类型结构。本章的核心变换 $$\mathcal{D}\!\vec{\,}_E(-)$$、线性因式分解规则、以及可靠性定理均来自这篇论文。

- **2020 Huot, Staton, Vakar (FoSSaCS)** : 使用微分几何的范畴论粘合法 (categorical gluing) 和弥散学 (diffeologies) 证明 AD 正确性。这篇论文采用了一个高度几何化的视角，使用弥散学（一种广义微分几何框架）来建立 AD 的可靠性。

- **2020 Mak, Ong (arXiv)** : 基于微分形式 (differential forms) 的反向模式 AD。这篇论文将反向 AD 与微分几何中的微分形式联系起来，提供了一个优雅的数学框架。

### 2021-2023：深化与实现

- **2021 Kerjean 和 Pedrot (未发表)** : AD 与 Dialectica 解释。将 Godel 的 Dialectica 解释（一种将经典算术翻译到直觉主义类型论的技术）与 AD 联系起来，暗示了 AD 与逻辑之间的深层对应。

- **2021 Mazza 和 Pagani (POPL)** : PCF 中 AD 的（不）可靠性。这篇论文是第8-9章的基础，详细刻画了前向 AD 在带条件分支的 PCF 中的可靠性——证明 AD 在稳定点上可靠，并且不可靠点构成拟簇。

- **2021 Sherman, Michel, Carbin (POPL)** : AD 的指称语义。为 AD 建立了一个形式化的指标语义，使得可以严格地讨论 AD 变换的正确性和完备性。

- **2021 Vakar (ESOP)** : 同态 AD。从范畴论视角系统地形式化了 AD 的"同态性"——AD 变换保持类型的代数结构和程序的组合结构。

- **2022 Krawiec, Jones, Krishnaswami, Ellis, Eisenberg, Fitzgibbon (POPL)** : Haskell 中的反向模式 AD。这篇论文展示了如何在 Haskell 的类型系统中实现反向模式 AD，利用线性类型（Haskell 的 `LinearTypes` 扩展）来保证回传器的线性使用。

- **2022 Vakar, Smeding (ToPLAS)** : 范畴论基础的 AD。在范畴论的框架下系统地建立了自动微分的数学基础，可能构成了"范畴论 AD 理论"的集大成之作。

- **2023 Alvarez-Picallo, Ghica, Sprunger, Zanasi (CSL)** : 弦图 (string diagrams) 中的反向模式 AD。使用范畴论的弦图（一种图形化的代数表示法）来表达反向模式 AD 的变换，为理解和实现 AD 提供了一个高度直观的图形界面。

- **2023 Lew, Huot, Mansinghka 等人 (未发表)** : 使用 $$\omega$$ PAP 函数对 Mazza 和 Pagani 的 POPL 2021 结果提供语义证明。为"稳定点上的可靠性"提供了一个基于特定函数类的优雅语义证明。

- **2023 Radul, Paszke, Frostig, Johnson, Maclaurin (POPL)** : JAX 的工作原理。详细阐述了 JAX 库的核心设计——使用 tracer 和 JVP/VJP (Jacobian-Vector Product / Vector-Jacobian Product) 来实现 AD。这篇论文将 AD 的理论研究与工业级实现联系起来。

- **2023 Smeding, Vakar (POPL)** : 对 Brunel, Mazza, Pagani 的 POPL 2020 论文的高效实现。将线性否定的理论框架转化为可实际运行的代码，证明了这种形式化方法不仅是理论上的优雅构造，而且可以高效地在实际系统中实现。

---

## 九、核心 Takeaway 与延伸阅读 (Takeaways)

### 核心 Takeaway

1. **线性类型是反向 AD 的天然类型系统**：回传器 $$R \multimap E$$ 是线性函数——它们对灵敏度参数的线性性恰好对应线性蕴涵的语义。线性逻辑中的资源敏感性与反向 AD 中"每个回传器恰好调用一次以收集梯度贡献"的需求完美吻合。

2. **$$\mathcal{D}\!\vec{\,}_E(R) = R \times (R \multimap E)$$ 是反向 AD 的核心类型定义**：原值和回传器的配对精确对应了反向模式 AD 的双阶段计算——前向计算原值，反向传播灵敏度。回传器是 λ-抽象而非直接数值，这反映了反向 AD 的延迟计算特性。

3. **线性因式分解规则 `x* M + x* N` $$\to$$ `x* (M+N)` 是效率的关键**：没有它，回传器的复制会导致指数级的代码膨胀。有它，简单程序的反向 AD 复杂度为 $$O(m)$$——与输入维度无关的线性复杂度。

4. **梯度提取公式 `grad(M)` 实现了一次反向传播即得完整梯度**：输入用注入基 $$\iota_i$$ 播种，输出端施加单位灵敏度 $$1$$，反向传播自动计算出所有偏导数。这是反向 AD 相对于前向 AD 的核心优势（$$O(m)$$ vs $$O(n \cdot m)$$）。

5. **反向 AD 的可靠性定理与前向 AD 具有相同结构**：两者都在稳定点上可靠，不可靠点构成拟簇（测度零）。这表明可靠性的本质在于"程序执行路径的稳定性"，与具体的 AD 模式无关。

6. **AD 研究从 1964 年到 2023 年形成了从工程实践到数学理论的完整谱系**：Wengert 的反向模式到 Smeding 和 Vakar 的范畴论实现，AD 逐渐从"计算梯度的技巧"发展为"具有严格数学基础和类型系统保证的编程语言理论"。

### 延伸阅读

1. **Brunel, Mazza, Pagani (2020). "Reverse Mode Automatic Differentiation in the Simply-Typed Lambda-Calculus."** POPL 2020. —— 本章内容的直接来源。建议在阅读本章后研读原文，以了解完整的类型系统和证明细节。

2. **Girard, J.-Y. (1987). "Linear Logic."** Theoretical Computer Science, 50(1), 1-102. —— 线性逻辑的奠基性论文。理解线性蕴涵和线性否定的数学源头。

3. **Elliott, C. (2018). "The Simple Essence of Automatic Differentiation."** ICFP 2018. —— 从范畴论视角理解 AD 的函子性。本文的范畴论视角与 Mazza 的程序语言理论视角互为补充。

4. **Huot, Staton, Vakar (2020). "Correctness of Automatic Differentiation via Diffeologies and Categorical Gluing."** FoSSaCS 2020. —— 微分几何视角的 AD 可靠性证明，提供了本章"稳定点"概念的几何直观。

5. **Krawiec et al. (2022). "Provably Correct, Asymptotically Efficient, Higher-Order Reverse-Mode Automatic Differentiation."** POPL 2022. —— 在 Haskell 中实现带线性类型的反向 AD，展示了如何将理论概念落地。

6. **Radul et al. (2023). "You Only Linearize Once: Tangents Transpose to Gradients."** POPL 2023. —— JAX 的工作原理，说明了工业界如何实现在本章中形式化的概念。

---

## 十、练习与思考 (Exercises)

### T/F 判断题

1. 线性蕴涵 $$R \multimap E$$ 的类型居民是从 $$R$$ 到 $$E$$ 的线性函数，必须满足 $$f(a_1 + a_2) = f(a_1) + f(a_2)$$。 ( )

2. 线性因式分解规则 `x* M + x* N` $$\to$$ `x* (M+N)` 的正确性依赖于 $$x^*$$ 是线性函数这一事实。 ( )

3. 反向 AD 变换 $$\mathcal{D}\!\vec{\,}_E(-)$$ 的基本函数规则中，回传器是一个立即求值的数值计算。 ( )

4. 梯度提取公式 $$\text{grad}(M)$$ 中的注入 $$\iota_i$$ 将灵敏度"写入"到梯度向量的第 $$i$$ 个分量。 ( )

5. 线性因式分解规则仅影响程序的类型正确性，不影响程序的运行效率。 ( )

### 计算与推导

1. **反向 AD 变换的手动执行**：对于以下程序，写出其 $$\mathcal{D}\!\vec{\,}_E(-)$$ 变换的完整展开：
   $$M \equiv \lambda f(x).\, +\!\langle \times\!\langle x, x \rangle, \sin\langle x \rangle \rangle$$
   即 $$M(x) = x^2 + \sin(x)$$。对于 $$E = R$$（一维梯度），写出变换后的完整表达式。

2. **回传器归约**：对第 1 题的结果，设 $$x = \langle 3, \lambda b.\,b \rangle$$（即播种恒等回传器），写出归约序列，验证最终回传器应用于 $$1$$ 后得到的结果是否等于数学导数 $$2x + \cos(x)$$ 在 $$x=3$$ 处的值。

3. **因式分解的效果**：考虑程序：
   $$M \equiv \lambda f(x).\, \times\!\langle \times\!\langle x, x \rangle, \times\!\langle x, x \rangle \rangle$$
   即 $$M(x) = (x^2) \cdot (x^2) = x^4$$。
   - (a) 写出 $$\mathcal{D}\!\vec{\,}_E(M)$$ 的变换结果（不应用因式分解）
   - (b) 识别出哪个回传器被多次引用
   - (c) 应用线性因式分解规则简化表达式

4. **梯度提取的完整推导**：对程序：
   $$M \equiv \lambda f(x).\, \lambda g(y).\, +\!\langle \times\!\langle x, y \rangle, y \rangle : R \to R \to R$$
   即 $$M(x, y) = xy + y$$。取 $$E = R^2$$（二维梯度，$$n=2$$），给出：
   - (a) $$\mathcal{D}\!\vec{\,}_{R^2}(M)$$ 的完整变换
   - (b) 播种替换：$$x \mapsto \langle x, \iota_1 \rangle$$, $$y \mapsto \langle y, \iota_2 \rangle$$
   - (c) 计算 $$\text{grad}(M)(x, y)$$ 并验证它等于 $$\nabla M = (\partial_x M, \partial_y M) = (y, x+1)$$

5. **稳定点分析**：考虑 ReLU 程序：
   $$M \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; 0, x)$$
   - (a) 写出 $$\mathcal{D}\!\vec{\,}_R(M)$$ 的变换
   - (b) 计算 $$\text{grad}(M)$$ 在 $$x=0$$ 处的值
   - (c) 判断 $$x=0$$ 是否是稳定点，以及该点上的梯度是否正确

6. **线性因式分解的安全性**：证明线性因式分解规则的语义正确性，即：如果 $$f : R \multimap E$$ 是一个线性函数（在模型中的指称是线性的），则对任意实数 $$a, b$$，有 $$\llbracket f(a) + f(b) \rrbracket = \llbracket f(a+b) \rrbracket$$。

7. **(挑战) 代码膨胀的定量分析**：对程序族：
   $$M_n \equiv \lambda f(x_1).\, \cdots \lambda f(x_n).\, +\!\langle x_1, +\langle x_2, \cdots +\langle x_{n-1}, x_n \rangle \cdots \rangle \rangle$$
   即 $$M_n(x_1, \ldots, x_n) = x_1 + x_2 + \cdots + x_n$$。
   - (a) 证明：不加因式分解时，$$\mathcal{D}\!\vec{\,}_E(M_n)$$ 的规模（以 AST 节点数计）是指数级的
   - (b) 证明：应用因式分解后，规模降为 $$O(n)$$

8. **(探索) 高阶函数的反向 AD**：本章的反向 AD 变换限定在简单程序（一阶函数）上。尝试将 $$\mathcal{D}\!\vec{\,}_E(-)$$ 推广到高阶函数：如果 $$M : (R \to R) \to R$$，变换后 $$M$$ 的类型应该是什么？回传器的结构该如何变化？参考 Brunel, Mazza, Pagani (2020) 论文的第 5 节。

---
<!-- chapter-nav -->
<div style="display:flex; justify-content:space-between; align-items:center; padding:1em 0;">
  <div><a href="ch11_回传器与梯度形式化.md">← 第11章 回传器与梯度形式化</a></div>
  <div><a href="index.md">↑ 目录</a></div>
  <div><a href="ch13_内部AD与开放挑战.md">第13章 内部AD与开放挑战 →</a></div>
</div>
