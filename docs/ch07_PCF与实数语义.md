# 第7章: PCF语言与实数语义 (PCF with Real Numbers and Denotational Semantics)

> 原课程: An Introduction to Differentiable Programming, FoPSS 2023
> 主讲: Damiano Mazza (CNRS, LIPN, Universite Sorbonne Paris Nord)

---

## 一、本章概要 (Overview)

在前三章中，我们建立了自动微分 (Automatic Differentiation, AD) 的数学基础：对偶数 (dual numbers) 给出了前向模式 AD 的代数解释，直线程序 (straight-line programs) 的 AD 变换保证了雅可比矩阵的精确计算，而任意控制流 (arbitrary control flow) 的 AD 变换进一步将这一结果推广到带条件分支和循环的程序。

然而，前面的讨论始终停留在一种**非形式化**的程序模型上——我们谈论"程序"、"变量"、"赋值"、"控制流"，却没有给出一个严格的数学定义。为了证明 AD 变换的**可靠性 (soundness)**，我们需要一个形式化的程序语言模型，其语法、语义和变换规则都可以精确地陈述并证明。

本章的目的正是建立这样一个形式化的基础。我们引入 **PCF (Programming Computable Functions)** 语言，并将其扩展以支持实数类型和基本实数运算。本章的核心内容包括：

1. **PCF 的形式语法**: 类型系统、项 (term) 的构造规则
2. **操作语义 (Operational Semantics)**: 归约规则 (reduction rules) 的形式定义
3. **指称语义 (Denotational Semantics)**: 程序的数学含义——偏函数 (partial function)
4. **微分域 (Domain of Differentiability)**: 指称语义可微的开子集
5. **PCF 中的前向 AD 变换**: 类型层面和项层面的同态翻译 (homomorphic translation)
6. **模拟引理 (Simulation Lemma)**: AD 变换与程序归约的交换性

本章的最终目标是形式化地陈述这样一个命题：**如果原程序 M 归约到 N，那么 M 的 AD 变换 D⃗(M) 也归约到 N 的 AD 变换 D⃗(N)**（可能需要多步）。这个命题是下一章证明 AD 可靠性定理的关键引理。

---

## 二、PCF语言的形式定义 (Formal Definition of PCF)

### 2.1 历史背景

PCF (Programming Computable Functions) 最初由 **Gordon Plotkin (1977)** 提出，作为 Scott 的 **LCF (Logic for Computable Functions)** 逻辑的一个可编程版本。PCF 本质上是**简单类型 λ-演算 (simply-typed λ-calculus)** 加上自然数类型、条件分支和不动点算子 (fixpoint operator)。其设计目标是提供一个最小化的、图灵完备的函数式编程语言，用于研究程序的指称语义 (denotational semantics) 和操作语义 (operational semantics) 之间的关系。

在我们的设定中，Mazza 对 PCF 做了关键修改：**用实数类型 R 替换自然数类型**，使得这门语言可以直接表达实值函数和可微计算。这个修改保留了 PCF 的表达能力，同时使其成为研究可微编程的理想载体。

### 2.2 类型 (Types)

PCF 的类型系统由以下 BNF 语法定义：

$$
\begin{aligned}
A, B \quad &::=\quad R && \text{(实数类型, real numbers)} \\
            &\;\;\vert \;\; A \times B && \text{(积类型, product type)} \\
            &\;\;\vert \;\; A \to B && \text{(函数类型, function type)}
\end{aligned}
$$

**逐条解释**：

1. **基类型 `R` (实数类型)**：这是 PCF 的唯一基类型 (ground type)。R 的居民 (inhabitant) 是所有实数。与经典 PCF 使用自然数类型 `nat` 不同，这里的 `R` 是不可数的 (uncountable)，这是一个根本性的语义差异——我们不能通过枚举来定义函数，必须依赖数学分析的工具。

2. **积类型 `A × B` (product type)**：如果 A 和 B 是类型，则 `A × B` 也是类型。它的居民是有序对 (ordered pair) `⟨a, b⟩`，其中 `a` 是 A 的居民，`b` 是 B 的居民。积类型允许我们将多个值打包成一个值。积类型的引入规则和消去规则分别对应配对 (pairing) 和投影 (projection)。

3. **函数类型 `A → B` (function type)**：如果 A 和 B 是类型，则 `A → B` 也是类型。它的居民是从 A 到 B 的函数。结合积类型，我们可以表达多元函数：例如 `R × R → R` 是二元实函数的类型，等价于 `R → (R → R)`（通过柯里化, currying）。

**类型的直觉**：在这个语法中，程序可以操作实数、实数对、实数函数、从实数函数到实数函数的函数，等等。这已经足以表达数学分析中几乎所有的构造。

### 2.3 项的语法 (Terms / Programs)

PCF 的项 (term) 由以下 BNF 语法定义：

$$
\begin{aligned}
M, N, P \quad &::=\quad x && \text{(变量, variable)} \\
               &\;\;\vert \;\; \lambda f(x).\, M && \text{(递归 λ-抽象, recursive λ-abstraction)} \\
               &\;\;\vert \;\; M\,N && \text{(函数应用, function application)} \\
               &\;\;\vert \;\; \langle M, N \rangle && \text{(配对, pairing)} \\
               &\;\;\vert \;\; \pi_i\,M && \text{(投影, projection, } i \in \{1,2\}\text{)} \\
               &\;\;\vert \;\; \mathbf{if}(P \leq 0; M, N) && \text{(条件分支, conditional)} \\
               &\;\;\vert \;\; r : R && \text{(实常数, real constant)} \\
               &\;\;\vert \;\; f : \mathbb{R}^k \to \mathbb{R} && \text{(基本函数, primitive function)}
\end{aligned}
$$

**逐条详细解释**：

**(1) 变量 `x`**: 变量是项的最基本构造块。每一个变量都有一个类型，这由类型上下文 (typing context) $$\Gamma$$ 记录。我们写作 $$\Gamma \vdash x : A$$ 表示在上下文 $$\Gamma$$ 中，变量 $$x$$ 具有类型 $$A$$。上下文是一个有限映射 $$\Gamma = \{x_1 : A_1, \ldots, x_n : A_n\}$$。

**(2) 递归 λ-抽象 `λf(x). M`**: 这是 PCF 最具特色的构造。`λf(x). M` 定义一个函数，其中：
- `f` 是**函数自身的名字**（用于递归调用）
- `x` 是**形式参数** (formal parameter)
- `M` 是**函数体** (body)

这个记法统一了两种概念：
- 如果 `f` 不在 `M` 中出现，则 `λf(x). M` 就是普通的 λ-抽象 `λx. M`
- 如果 `f` 在 `M` 中出现，则 `λf(x). M` 定义一个递归函数

经典 PCF 使用不动点算子 `fix` 来定义递归。Mazza 的记法将 λ-抽象与递归合并，使得语言更加紧凑。类型规则为：

$$
\frac{\Gamma, f : A \to B, x : A \vdash M : B}{\Gamma \vdash \lambda f(x).\, M : A \to B}
$$

注意在前提中，函数体 `M` 的类型推导需要 `f` 本身具有类型 `A → B`。这恰好表达了递归：在定义函数 `f` 时，我们假设 `f` 已经存在（具有正确的类型），并用这个假设来类型检查函数体。

**(3) 函数应用 `M N`**: 将函数 `M` 应用于参数 `N`。标准类型规则：

$$
\frac{\Gamma \vdash M : A \to B \quad \Gamma \vdash N : A}{\Gamma \vdash M\,N : B}
$$

**(4) 配对 `⟨M, N⟩`**: 构造积类型的值。如果 `M : A` 且 `N : B`，则 `⟨M, N⟩ : A × B`。

**(5) 投影 `π_i M`**: 从积类型中提取分量。`π₁⟨M, N⟩` 给出 `M`，`π₂⟨M, N⟩` 给出 `N`。

**(6) 条件分支 `if(P ≤ 0; M, N)`**: 这是 PCF 中唯一的控制流构造。语义为：
- 计算条件 `P`（其类型必须是 `R`）
- 如果 $$P \leq 0$$（实数比较），则执行 `M`
- 否则（$$P > 0$$），则执行 `N`

注意条件的记法 `P ≤ 0` 是固定的：条件表达式必须是一个实值程序 `P`，然后与 `0` 进行比较。这看起来受限，但通过适当地转换条件，我们可以表达任意实数比较。例如 `if(r₁ ≤ r₂; M, N)` 可以通过 `if(r₁ − r₂ ≤ 0; M, N)` 来表达。

**(7) 实常数 `r : R`**: 任意实数都是 PCF 的项。这里有无限多个常数，这是实数类型与有限类型的关键区别。

**(8) 基本函数 `f : R^k → R`**: 基本函数是 PCF 的"原子计算"。它们是预先定义好的、在实数上的可微函数（如 $$\sin$$, $$\cos$$, $$\exp$$, $$+$$, $$\times$$ 等）。`f⟨r₁, …, r_k⟩` 表示将基本函数 `f` 应用于 `k` 个实数参数。注意我们使用尖括号 `⟨…⟩` 表示基本函数的参数列表，以区别于一般函数应用 `M N`。

### 2.4 完整类型系统

对于后续讨论的完整性，我们给出 PCF 的完整类型推导规则：

$$
\begin{gathered}
\text{(Var)} \quad \frac{}{\Gamma, x : A \vdash x : A} \\[8pt]
\text{(Const)} \quad \frac{}{\Gamma \vdash r : R} \quad (r \in \mathbb{R}) \\[8pt]
\text{(Prim)} \quad \frac{}{\Gamma \vdash f : \underbrace{R \times \cdots \times R}_{k} \to R} \quad (f : \mathbb{R}^k \to \mathbb{R}) \\[8pt]
\text{(Abs)} \quad \frac{\Gamma, f : A \to B, x : A \vdash M : B}{\Gamma \vdash \lambda f(x).\, M : A \to B} \\[8pt]
\text{(App)} \quad \frac{\Gamma \vdash M : A \to B \quad \Gamma \vdash N : A}{\Gamma \vdash M\,N : B} \\[8pt]
\text{(Pair)} \quad \frac{\Gamma \vdash M : A \quad \Gamma \vdash N : B}{\Gamma \vdash \langle M, N \rangle : A \times B} \\[8pt]
\text{(Proj)} \quad \frac{\Gamma \vdash M : A_1 \times A_2}{\Gamma \vdash \pi_i M : A_i} \quad (i \in \{1, 2\}) \\[8pt]
\text{(If)} \quad \frac{\Gamma \vdash P : R \quad \Gamma \vdash M : A \quad \Gamma \vdash N : A}{\Gamma \vdash \mathbf{if}(P \leq 0; M, N) : A}
\end{gathered}
$$

### 2.5 具体程序示例

在继续操作语义之前，我们通过几个具体程序来建立对 PCF 的直觉。

**例 1：恒等函数**

$$
\mathbf{id} \equiv \lambda f(x).\, x : R \to R
$$

此处 `f` 在函数体中没有出现，所以这只是一个普通的（非递归的）恒等函数。

**例 2：常函数**

$$
\mathbf{const}_r \equiv \lambda f(x).\, r : R \to R
$$

对于任意输入 $$x$$，返回常数值 $$r$$。

**例 3：实数加法（使用基本函数 `+`）**

$$
\mathbf{add} \equiv \lambda f(x).\, \lambda g(y).\, +\!\langle x, y \rangle : R \to R \to R
$$

这里 `+ : R² → R` 是一个基本函数。`+⟨x, y⟩` 将加法应用于 `x` 和 `y`。外部两层 λ-抽象将二元函数柯里化为两个一元函数。

**例 4：阶乘函数**

$$
\mathbf{fact} \equiv \lambda f(n).\, \mathbf{if}(n \leq 0; 1, \times\!\langle n, f\;(-\!\langle n, 1\rangle)\rangle) : R \to R
$$

这个例子展示了递归的用法：
- `f(n)` 表示递归调用
- 条件 `n ≤ 0` 控制基本情形（返回 `1`）
- `×⟨n, f(-⟨n, 1⟩)⟩` 表示 $$n \times f(n-1)$$

**例 5：从 Rⁿ 到 R 的程序**

考虑如下程序，它计算两个实数中较大者的平方：

$$
\mathbf{maxsq} \equiv \lambda f(x).\, \lambda g(y).\, \mathbf{if}(\,-\!\langle x, y\rangle \leq 0; \times\!\langle y, y \rangle, \times\!\langle x, x \rangle) : R \to R \to R
$$

如果 $$x - y \leq 0$$（即 $$x \leq y$$），则返回 $$y^2$$；否则返回 $$x^2$$。

---

## 三、操作语义 (Operational Semantics)

操作语义描述程序如何**计算**——即如何通过一系列归约步骤从一个项变为另一个项，直到不能再归约为止（达到范式, normal form）。

### 3.1 归约规则 (Reduction Rules)

PCF 的操作语义由以下归约规则定义。我们使用 `→` 表示一步归约：

#### 规则 1：β-归约 (β-reduction)

$$
(\lambda f(x).\, M)\, N \quad \longrightarrow \quad M[N/x][\lambda f(x).\, M / f]
$$

这是 PCF 最核心的计算规则。它包含**两个同时进行的替换**：

1. **参数替换** `[N/x]`：将函数体中所有自由出现的参数 `x` 替换为实际参数 `N`
2. **递归替换** `[λf(x). M / f]`：将函数体中所有自由出现的函数名 `f` 替换为整个 λ-抽象自身

第二个替换是实现递归的关键。考虑阶乘的例子：

$$
\begin{aligned}
(\lambda f(n).\, &\mathbf{if}(n \leq 0; 1, \times\!\langle n, f\;(-\!\langle n, 1\rangle)\rangle))\;3 \\
&\longrightarrow \mathbf{if}(3 \leq 0; 1, \times\!\langle 3, (\lambda f(n).\, \ldots)\;(-\!\langle 3, 1\rangle)\rangle)
\end{aligned}
$$

在归约后，`f` 被替换为整个 λ-抽象，使得后续的递归调用仍然能够再次展开。这正是经典 λ-演算中不动点组合子的作用，但在这里以更直接的方式内建于语言的 β-归约规则中。

**替换的形式定义**：替换 `M[N/x]` 是避免变量捕获 (capture-avoiding) 的替换。对于递归替换 `M[λf(x). M₀ / f]`，我们将 `f` 在 `M` 中的每次函数调用 `f Q`（即 `f` 作为函数头部出现）替换为 `(λf(x). M₀) Q`，使递归可以再次展开。

#### 规则 2：投影归约 (Projection Reduction)

$$
\pi_i\,\langle M_1, M_2 \rangle \quad \longrightarrow \quad M_i \qquad (i \in \{1, 2\})
$$

这条规则与积类型的直觉完全一致：从一对值中提取第 `i` 个分量。例如：

$$
\pi_1\,\langle 3, 5 \rangle \longrightarrow 3, \qquad \pi_2\,\langle 3, 5 \rangle \longrightarrow 5
$$

#### 规则 3：条件分支归约 (Conditional Reduction)

$$
\mathbf{if}(r \leq 0; M, N) \quad \longrightarrow \quad
\begin{cases}
M, & \text{当 } r \leq 0 \text{ (} r \text{ 是一个实数)} \\[4pt]
N, & \text{当 } r > 0
\end{cases}
$$

注意条件归约要求 `P` 已经归约到一个实常数 `r`（即条件处于范式）。如果 `P` 尚未归约到常数，我们必须首先归约 `P`。

条件分支在语义上创建了一个分叉：程序根据实数的符号选择两条执行路径之一。这对应于神经网络中 ReLU 等激活函数的计算行为——当输入为负时输出为 0，当输入为正时输出等于输入。事实上：

$$
\mathbf{relu} \equiv \lambda f(x).\, \mathbf{if}(-\!\langle x, 0\rangle \leq 0; 0, x)
$$

这里 `-⟨x, 0⟩ ≤ 0` 等价于 `-x ≤ 0` 即 `x ≥ 0`。当 $$x \geq 0$$ 时返回 $$x$$，否则返回 $$0$$。但这恰好是反过来的——实际上真正的 ReLU 写作：

$$
\mathbf{relu} \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; 0, x)
$$

当 `x ≤ 0` 时走 `M` 分支（返回 `0`），当 `x > 0` 时走 `N` 分支（返回 `x`），这就是标准的 ReLU。

#### 规则 4：基本函数应用归约 (Primitive Application Reduction)

$$
f\langle r_1, \ldots, r_k \rangle \quad \longrightarrow \quad \llbracket f \rrbracket(r_1, \ldots, r_k)
$$

这里 `⟦f⟧ : R^k → R` 是基本函数 `f` 在实数上的数学语义——即 `f` 作为数学函数对实参的实际计算结果。例如：

$$
+\!\langle 2, 3 \rangle \longrightarrow 5, \qquad \times\!\langle 4, 0.5 \rangle \longrightarrow 2, \qquad \sin\langle \pi/2 \rangle \longrightarrow 1
$$

这条规则将程序语言中的符号计算连接到实数世界中实际可执行的数学运算。

### 3.2 归约的合拍规则 (Congruence Rules / Compatible Closure)

上述四条规则定义了"顶层"归约。为了使归约可以在项的任意子位置发生，我们需要合拍规则 (congruence rules)，它们指定了归约如何在复合项中传播：

$$
\begin{gathered}
\frac{M \longrightarrow M'}{M\,N \longrightarrow M'\,N} \qquad
\frac{N \longrightarrow N'}{M\,N \longrightarrow M\,N'} \\[8pt]
\frac{M \longrightarrow M'}{\lambda f(x).\, M \longrightarrow \lambda f(x).\, M'} \\[8pt]
\frac{M \longrightarrow M'}{\langle M, N \rangle \longrightarrow \langle M', N \rangle} \qquad
\frac{N \longrightarrow N'}{\langle M, N \rangle \longrightarrow \langle M, N' \rangle} \\[8pt]
\frac{M \longrightarrow M'}{\pi_i\,M \longrightarrow \pi_i\,M'} \\[8pt]
\frac{P \longrightarrow P'}{\mathbf{if}(P \leq 0; M, N) \longrightarrow \mathbf{if}(P' \leq 0; M, N)}
\end{gathered}
$$

这些规则确立了 PCF 的求值策略：**按值调用 (call-by-value)** 还是 **按名调用 (call-by-name)** ？注意 β-归约规则允许 `N` 不是值（范式）时就进行归约，且合拍规则允许在函数体内归约——这暗示了一种非确定性 (non-deterministic) 的归约系统，其中多个归约路径可能同时可用。在指称语义中，我们将看到只要程序终止，所有归约路径最终收敛到相同的结果（Church-Rosser 性质）。

### 3.3 归约序列示例

考虑以下程序（计算 $$(3 + 4) \times 2$$）：

$$
\times\!\langle +\!\langle 3, 4 \rangle, 2 \rangle
$$

归约序列：

$$
\begin{aligned}
\times\!\langle +\!\langle 3, 4 \rangle, 2 \rangle
&\longrightarrow \times\!\langle 7, 2 \rangle && \text{(基本函数归约: } +\langle 3, 4 \rangle \to 7\text{)} \\
&\longrightarrow 14 && \text{(基本函数归约: } \times\langle 7, 2 \rangle \to 14\text{)}
\end{aligned}
$$

**递归示例**：计算 `fact 3`：

$$
\begin{aligned}
&\mathbf{fact}\;3 \\
&\equiv (\lambda f(n).\, \mathbf{if}(n \leq 0; 1, \times\!\langle n, f\;(-\!\langle n, 1\rangle)\rangle))\;3 \\
&\longrightarrow \mathbf{if}(3 \leq 0; 1, \times\!\langle 3, \mathbf{fact}\;(-\!\langle 3, 1\rangle)\rangle) \\
&\longrightarrow \mathbf{if}(3 \leq 0; 1, \times\!\langle 3, \mathbf{fact}\;2\rangle) \\
&\longrightarrow \times\!\langle 3, \mathbf{fact}\;2 \rangle \quad (\text{因为 } 3 > 0) \\
&\longrightarrow \times\!\langle 3, \times\!\langle 2, \mathbf{fact}\;1 \rangle \rangle \\
&\longrightarrow \times\!\langle 3, \times\!\langle 2, \times\!\langle 1, \mathbf{fact}\;0 \rangle \rangle \rangle \\
&\longrightarrow \times\!\langle 3, \times\!\langle 2, \times\!\langle 1, 1 \rangle \rangle \rangle \\
&\longrightarrow^* 6
\end{aligned}
$$

### 3.4 多步归约与范式

我们使用以下记法：

- $$M \to N$$：一步归约
- $$M \to^* N$$：零步或多步归约（自反传递闭包, reflexive-transitive closure）
- $$M \to^+ N$$：一步或多步归约（传递闭包）
- $$M \not\to$$：$$M$$ 是范式 (normal form)，无法再进行归约

PCF 的范式包括：实常数 `r`、配对 `⟨V₁, V₂⟩`（其中 V₁, V₂ 是范式）、以及 λ-抽象 `λf(x). M`。注意在 λ-抽象中，我们不要求函数体 `M` 是范式——这体现了弱求值 (weak evaluation) 的策略，即不在函数体内部归约。

---

## 四、指称语义与微分域 (Denotational Semantics and the Domain of Differentiability)

操作语义告诉我们程序**如何**计算。指称语义告诉我们程序**计算了什么**——即程序的数学含义。

### 4.1 从项到偏函数

对于一个类型为 `R` 且在上下文 $$x_1 : R, \ldots, x_n : R$$ 中的 PC F 程序：

$$
x_1 : R, \ldots, x_n : R \vdash M : R
$$

我们赋予它一个**指称 (denotation)**：

$$
\llbracket M \rrbracket : \mathbb{R}^n \rightharpoonup \mathbb{R}
$$

其中符号 $$\rightharpoonup$$ 表示**偏函数 (partial function)**。这意味着对某些输入 $$(r_1, \ldots, r_n) \in \mathbb{R}^n$$，$$\llbracket M \rrbracket(r_1, \ldots, r_n)$$ 可能**没有定义 (undefined)**。

**为什么是偏函数？** 有两个根本原因：

1. **不终止 (Non-termination)**：递归程序可能不终止。例如：

   $$
   \Omega \equiv (\lambda f(x).\, f\,x)\,(\lambda f(x).\, f\,x)
   $$

   这个程序陷入无限归约，永远不会产生结果。其指称在**任何**输入上都没有定义。如果我们将指称定义为全函数，就必须为不发散的程序指定一个"返回值"，但没有自然的候选。

2. **不可微性 (Non-differentiability)**：即使程序终止，其结果也可能在某些点不可微。例如：

   $$
   M \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; -x, x)
   $$

   这是绝对值函数 $$\lvert x\rvert$$。$$\llbracket M \rrbracket(x) = \lvert x\rvert$$ 在 $$x = 0$$ 处不可微。当我们希望讨论程序的**导数**时，我们需要知道哪些点上的导数是良定义的——偏函数语义允许我们将不可微的点排除在定义域之外。

### 4.2 指称语义的归纳定义

指称函数 $$\llbracket \cdot \rrbracket$$ 通过项的语法归纳定义。对于在上下文 $$\Gamma = \{x_1 : R, \ldots, x_n : R\}$$ 中的程序，我们定义：

$$
\begin{aligned}
\llbracket x_i \rrbracket(\vec{r}) &= r_i && \text{(投影到第 i 个参数)} \\
\llbracket c \rrbracket(\vec{r}) &= c && \text{(常函数)} \\
\llbracket \langle M, N \rangle \rrbracket(\vec{r}) &= (\llbracket M \rrbracket(\vec{r}), \llbracket N \rrbracket(\vec{r})) && \text{(配对)} \\
\llbracket \pi_i M \rrbracket(\vec{r}) &= p_i && \text{其中 } \llbracket M \rrbracket(\vec{r}) = (p_1, p_2) \\
\llbracket \mathbf{if}(P \leq 0; M, N) \rrbracket(\vec{r}) &=
\begin{cases}
\llbracket M \rrbracket(\vec{r}), & \llbracket P \rrbracket(\vec{r}) \leq 0 \\
\llbracket N \rrbracket(\vec{r}), & \llbracket P \rrbracket(\vec{r}) > 0
\end{cases} \\
\llbracket f\langle M_1, \ldots, M_k \rangle \rrbracket(\vec{r}) &= \llbracket f \rrbracket(\llbracket M_1 \rrbracket(\vec{r}), \ldots, \llbracket M_k \rrbracket(\vec{r}))
\end{aligned}
$$

对于函数类型，指称语义涉及 Scott 域论 (domain theory)，这里我们仅给出核心思想：一个类型为 `A → B` 的项的指称是从 `A` 的指称到 `B` 的指称的**连续函数**（在域论序的意义下，以保证不动点的存在）。

### 4.3 微分域 d(M) (The Domain of Differentiability)

对于程序 $$x_1 : R, \ldots, x_n : R \vdash M : R$$，我们定义：

$$
d(M) \subseteq \mathbb{R}^n
$$

为 **$$\llbracket M \rrbracket$$ 在其上可微的（最大）开子集**。

**形式化定义**：

$$
d(M) = \text{int}\left(\left\{\vec{r} \in \mathbb{R}^n \;\middle\vert \; \llbracket M \rrbracket \text{ 在 } \vec{r} \text{ 的某邻域内有定义且可微}\right\}\right)
$$

其中 $$\text{int}$$ 表示取内部的运算。我们要求微分域是**开集 (open set)**，这保证了在可微点附近总存在一个邻域也都是可微的——这是分析学中对可微性讨论的自然要求。

**关键性质**：$$d(M)$$ 的具体形式取决于程序的语法结构：

- 对于不包含条件分支的直线程序，$$d(M) = \mathbb{R}^n$$（处处可微，假设基本函数处处可微）
- 对于包含条件分支的程序，$$d(M)$$ 通常是一个开稠密集 (open dense set)——排除掉条件边界（如 ReLU 在 `x = 0` 处的不可微点）
- 对于可能不终止的程序，$$d(M)$$ 还需排除不终止的输入

**示例**：

1. 恒等函数 $$M \equiv \lambda f(x).\, x$$：$$\llbracket M \rrbracket(x) = x$$，$$d(M) = \mathbb{R}$$
2. ReLU $$M \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; 0, x)$$：$$\llbracket M \rrbracket(x) = \max(0, x)$$，$$d(M) = \mathbb{R} \setminus \{0\}$$
3. 平方函数 $$M \equiv \lambda f(x).\, \times\!\langle x, x \rangle$$：$$\llbracket M \rrbracket(x) = x^2$$，$$d(M) = \mathbb{R}$$

---

## 五、PCF中的前向AD变换 (Forward AD Transformation in PCF)

现在我们来到本章的核心：在 PCF 中形式化地定义前向模式 AD 变换。这个变换记为 $$\mathcal{D}\!\vec{\,}(-)$$（原论文中使用箭头上标 $$\vec{-}$$ 记法），它是一种**源到源的程序变换 (source-to-source transformation)**——将一个 PCF 程序变换为另一个 PCF 程序，后者在计算原程序值的同时也计算其导数。

### 5.1 AD 变换的类型层面规则 (AD on Types)

首先，我们在**类型层面**定义 AD 变换。对于每个 PCF 类型 $$A$$，我们定义一个对应的类型 $$\mathcal{D}\!\vec{\,}(A)$$，它同时携带值和导数信息：

#### 规则 T1：实数类型

$$
\boxed{\;\mathcal{D}\!\vec{\,}(R) := R \times R\;}
$$

**推导与解释**：对于一个实数值，其 AD 版本需要同时携带**原值 (primal)** 和**切线值 (tangent)**，即一个实数对 $$(v, \dot{v})$$，其中 $$v$$ 是原计算结果，$$\dot{v}$$ 是其关于某个输入变量的导数。这正是对偶数 (dual numbers) 的类型层面对应：$$R \times R$$ 的第一个分量是原值，第二个分量是导数。

**为什么是 $$R \times R$$ 而不是对偶数代数？** 因为 PCF 已经具有积类型，我们不需要引入新的类型构造器。$$R \times R$$ 已经足以表达"值加上导数"的概念。事实上，对于直线程序，我们可以通过基本函数的 AD 规则来模拟对偶数的代数运算。

#### 规则 T2：积类型

$$
\boxed{\;\mathcal{D}\!\vec{\,}(A \times B) := \mathcal{D}\!\vec{\,}(A) \times \mathcal{D}\!\vec{\,}(B)\;}
$$

**推导与解释**：如果原类型是 $$A \times B$$，那么其 AD 版本应该是"$$A$$ 的 AD 版本"与"$$B$$ 的 AD 版本"的积。这个定义是**逐分量**的：原值的每个分量都有自己对应的导数值。

展开来看：
$$
\mathcal{D}\!\vec{\,}(A \times B) = \mathcal{D}\!\vec{\,}(A) \times \mathcal{D}\!\vec{\,}(B)
$$

对于 $$A = B = R$$ 的特例：
$$
\mathcal{D}\!\vec{\,}(R \times R) = (R \times R) \times (R \times R)
$$

这表示一个实数对的 AD 版本包含四个实数：$$(v_1, \dot{v}_1, v_2, \dot{v}_2)$$，即两个分量的原值和导数值。

#### 规则 T3：函数类型

$$
\boxed{\;\mathcal{D}\!\vec{\,}(A \to B) := \mathcal{D}\!\vec{\,}(A) \to \mathcal{D}\!\vec{\,}(B)\;}
$$

**推导与解释**：这是最关键的类型规则。如果一个函数 $$f : A \to B$$ 接受类型 $$A$$ 的输入并产生类型 $$B$$ 的输出，那么其 AD 版本应该接受"$$A$$ 加上导数信息"的输入并产生"$$B$$ 加上导数信息"的输出。

这个定义体现了 AD 变换的**同态性 (homomorphic structure)**：AD 变换与类型构造器交换——对复合类型的 AD 变换等于对各部分分别做 AD 变换后再组合。用范畴论的语言，$$\mathcal{D}\!\vec{\,}(-)$$ 是类型范畴上的一个**函子 (functor)**。

展开函数类型：
$$
\mathcal{D}\!\vec{\,}(R \to R) = (R \times R) \to (R \times R)
$$

AD 版本的实函数接受"原输入和关于某变量的导数值"的对，计算出"原输出和导输出"的对。这恰好是前向模式 AD 的接口：给定输入和输入扰动，产生输出和输出扰动。

**同态结构的总结**：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(R) &= R \times R \\
\mathcal{D}\!\vec{\,}(A \times B) &= \mathcal{D}\!\vec{\,}(A) \times \mathcal{D}\!\vec{\,}(B) \\
\mathcal{D}\!\vec{\,}(A \to B) &= \mathcal{D}\!\vec{\,}(A) \to \mathcal{D}\!\vec{\,}(B)
\end{aligned}
$$

这表明 AD 变换是一个**类型层面的函子**：它保持类型的代数结构。每一行都是"结构保持"的：基类型映射到其对偶类型，复合类型逐分量映射。

### 5.2 AD 变换的项层面规则 (AD on Terms)

现在我们在**项层面**定义 AD 变换。对于每个类型为 $$A$$ 的项 $$M$$，我们定义一个类型为 $$\mathcal{D}\!\vec{\,}(A)$$ 的项 $$\mathcal{D}\!\vec{\,}(M)$$，使得 $$\mathcal{D}\!\vec{\,}(M)$$ 在计算 $$M$$ 的值的同时也计算 $$M$$ 的导数。

#### 规则 E1：变量

$$
\boxed{\;\mathcal{D}\!\vec{\,}(x : A) := x : \mathcal{D}\!\vec{\,}(A)\;}
$$

**解释**：变量的 AD 变换只是改变其类型标注——从 `A` 变为 $$\mathcal{D}\!\vec{\,}(A)$$。这是合理的：如果我们给程序输入一个带导数的值，那么变量就简单地引用那个值。这对应前向 AD 中的"扰动传播"：输入扰动在程序中流动，变量只是传递它们。

#### 规则 E2：实常数

$$
\boxed{\;\mathcal{D}\!\vec{\,}(r) := \langle r, 0 \rangle\;}
$$

**推导**：实常数 $$r$$ 的导数是 $$0$$（常数函数对其任何参数的偏导数都是 $$0$$）。因此 $$\mathcal{D}\!\vec{\,}(r)$$ 是一个对，原值为 $$r$$，导数值为 $$0$$。

**推导验证**：设 $$\llbracket r \rrbracket(\vec{x}) = r$$（常函数）。则对于任意输入方向：
$$
\frac{\partial \llbracket r \rrbracket}{\partial x_i}(\vec{x}) = 0
$$
因此 $$\mathcal{D}\!\vec{\,}(r)$$ 的导数值分量确实是 $$0$$。

#### 规则 E3：配对

$$
\boxed{\;\mathcal{D}\!\vec{\,}(\langle M, N \rangle) := \langle \mathcal{D}\!\vec{\,}(M), \mathcal{D}\!\vec{\,}(N) \rangle\;}
$$

**推导**：这是逐分量的变换。如果 `M` 和 `N` 各自已经携带了值和导数信息，那么它们的配对自然地携带了两者的值和导数信息。

类型检查：
$$
\frac{\mathcal{D}\!\vec{\,}(M) : \mathcal{D}\!\vec{\,}(A) \quad \mathcal{D}\!\vec{\,}(N) : \mathcal{D}\!\vec{\,}(B)}{\langle \mathcal{D}\!\vec{\,}(M), \mathcal{D}\!\vec{\,}(N) \rangle : \mathcal{D}\!\vec{\,}(A) \times \mathcal{D}\!\vec{\,}(B) = \mathcal{D}\!\vec{\,}(A \times B)}
$$

#### 规则 E4：投影

$$
\boxed{\;\mathcal{D}\!\vec{\,}(\pi_i M) := \pi_i\,\mathcal{D}\!\vec{\,}(M)\;}
$$

**推导**：对投影的 AD 变换就是对其参数的 AD 变换的结果做投影。AD 变换与投影交换。这也是自然的：如果我们有一个带导数的对，提取第 $$i$$ 个分量时也同时提取了对应的导数信息。

#### 规则 E5：λ-抽象（递归函数定义）

$$
\boxed{\;\mathcal{D}\!\vec{\,}(\lambda f(x).\, M) := \lambda f(x).\, \mathcal{D}\!\vec{\,}(M)\;}
$$

**推导**：这是 AD 变换中最重要的规则之一。对 λ-抽象的 AD 变换就是保持结构不变，只对函数体做 AD 变换。具体来说：

1. 参数 `x` 的类型从 $$A$$ 变为 $$\mathcal{D}\!\vec{\,}(A)$$（隐式地，由于 $$\mathcal{D}\!\vec{\,}(M)$$ 中的类型标注）
2. 递归函数名 `f` 的类型从 $$A \to B$$ 变为 $$\mathcal{D}\!\vec{\,}(A) \to \mathcal{D}\!\vec{\,}(B)$$
3. 函数体 `M` 被变换为 $$\mathcal{D}\!\vec{\,}(M)$$

**类型正确性**：

原 λ-抽象的推导：
$$
\frac{\Gamma, f : A \to B, x : A \vdash M : B}{\Gamma \vdash \lambda f(x).\, M : A \to B}
$$

AD 变换后的推导：
$$
\frac{\Gamma, f : \mathcal{D}\!\vec{\,}(A) \to \mathcal{D}\!\vec{\,}(B), x : \mathcal{D}\!\vec{\,}(A) \vdash \mathcal{D}\!\vec{\,}(M) : \mathcal{D}\!\vec{\,}(B)}{\Gamma \vdash \lambda f(x).\, \mathcal{D}\!\vec{\,}(M) : \mathcal{D}\!\vec{\,}(A) \to \mathcal{D}\!\vec{\,}(B)}
$$

这恰好是 $$\mathcal{D}\!\vec{\,}(A \to B)$$ 的居民。

#### 规则 E6：函数应用

$$
\boxed{\;\mathcal{D}\!\vec{\,}(M\,N) := \mathcal{D}\!\vec{\,}(M)\,\mathcal{D}\!\vec{\,}(N)\;}
$$

**推导**：函数应用的 AD 变换是最简单的——分别变换函数和参数，然后做应用。这体现了 AD 变换对应用的**同态性**：变换分布在应用的两侧。

**类型检查**：
- 假设 $$M : A \to B$$, $$N : A$$
- 则 $$\mathcal{D}\!\vec{\,}(M) : \mathcal{D}\!\vec{\,}(A \to B) = \mathcal{D}\!\vec{\,}(A) \to \mathcal{D}\!\vec{\,}(B)$$
- 且 $$\mathcal{D}\!\vec{\,}(N) : \mathcal{D}\!\vec{\,}(A)$$
- 因此 $$\mathcal{D}\!\vec{\,}(M)\,\mathcal{D}\!\vec{\,}(N) : \mathcal{D}\!\vec{\,}(B) = \mathcal{D}\!\vec{\,}(B)$$ ✓

#### 规则 E7：条件分支

$$
\boxed{\;\mathcal{D}\!\vec{\,}(\mathbf{if}(P \leq 0; M, N)) := \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(P) \leq 0; \mathcal{D}\!\vec{\,}(M), \mathcal{D}\!\vec{\,}(N))\;}
$$

**推导**：这是 AD 变换中最微妙的规则。条件分支的 AD 版本需要特别注意：

1. **条件部分**：$$\mathcal{D}\!\vec{\,}(P)$$ 是一个对 $$(P_v, P_d)$$，其中 $$P_v$$ 是原条件值，$$P_d$$ 是条件表达式的导数。但分支条件应该基于**原值** $$P_v$$ 来决定——毕竟控制流只取决于实际的计算值，而非导数。因此我们用 $$\pi_1\,\mathcal{D}\!\vec{\,}(P)$$ 提取第一个分量（原条件值）。

2. **分支部分**：两个分支 $$\mathcal{D}\!\vec{\,}(M)$$ 和 $$\mathcal{D}\!\vec{\,}(N)$$ 分别被变换。

3. **关键观察**：条件分支的导数**不包含**分支条件本身的导数贡献。这是合理的——分支结构在数学函数的层面产生一个分段定义，在可微点上（即不在分支边界上），导数是逐分支计算的。

**一个微妙之处**：这个规则意味着 AD 变换后的程序使用与原程序相同的分支结构。这保证了变换的**复杂度保持 (complexity preservation)**——变换后的程序不会因为处理导数而增加额外的控制流分支。

#### 规则 E8：基本函数

$$
\boxed{\;\mathcal{D}\!\vec{\,}(f) := \lambda z.\, \left\langle f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle, \;\sum_{i=1}^{k} (\pi_2 z_i) \cdot \partial_i f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle \right\rangle\;}
$$

**推导**：这是 AD 变换中最核心、最复杂的规则。它实现了**链式法则 (chain rule)**。我们逐步推导：

**第一步：理解输入结构**

$$f$$ 是一个基本函数 $$f : \mathbb{R}^k \to \mathbb{R}$$。其 AD 变换后的类型为：
$$
\mathcal{D}\!\vec{\,}(f) : \mathcal{D}\!\vec{\,}(R^k \to R) = \mathcal{D}\!\vec{\,}(R^k) \to \mathcal{D}\!\vec{\,}(R)
$$

由于 $$\mathcal{D}\!\vec{\,}(R^k) = (R \times R)^k$$（$$k$$ 个实数对的积），输入 $$z$$ 是一个 $$k$$ 元组，每个分量是一个对 $$(v_i, \dot{v}_i)$$。

**第二步：计算原值（第一分量）**

原值就是基本函数在原输入上的值：
$$
f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle = f(v_1, \ldots, v_k)
$$

这对应于对偶数计算中的"原值通道"。

**第三步：计算导数（第二分量）——链式法则**

根据多远函数的链式法则，$$f(v_1, \ldots, v_k)$$ 关于某个外部变量的全导数为：

$$
\frac{d}{dt} f(v_1(t), \ldots, v_k(t)) = \sum_{i=1}^{k} \frac{\partial f}{\partial v_i}(v_1, \ldots, v_k) \cdot \frac{d v_i}{d t}
$$

在我们的记法中：
- $$\partial_i f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle = \frac{\partial f}{\partial v_i}(v_1, \ldots, v_k)$$（偏导数）
- $$\pi_2 z_i = \dot{v}_i = \frac{d v_i}{d t}$$（输入扰动）

因此第二分量为：
$$
\sum_{i=1}^{k} (\pi_2 z_i) \cdot \partial_i f\langle \pi_1 z_1, \ldots, \pi_1 z_k \rangle
$$

**第四步：打包结果**

原值和导数值被配对成 $$\langle \text{原值}, \text{导数值} \rangle$$，类型为 $$R \times R = \mathcal{D}\!\vec{\,}(R)$$。

**具体示例**：考虑基本函数 $$\times : R^2 \to R$$（乘法）：

- $$\partial_1 \times (a, b) = b$$（对第一个参数的偏导数是第二个参数）
- $$\partial_2 \times (a, b) = a$$（对第二个参数的偏导数是第一个参数）

因此：
$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(\times) &= \lambda z.\, \langle \times\langle \pi_1 z_1, \pi_1 z_2 \rangle, \; (\pi_2 z_1) \cdot \partial_1 \times \langle \pi_1 z_1, \pi_1 z_2 \rangle + (\pi_2 z_2) \cdot \partial_2 \times \langle \pi_1 z_1, \pi_1 z_2 \rangle \rangle \\
&= \lambda z.\, \langle \times\langle \pi_1 z_1, \pi_1 z_2 \rangle, \; (\pi_2 z_1) \cdot (\pi_1 z_2) + (\pi_2 z_2) \cdot (\pi_1 z_1) \rangle
\end{aligned}
$$

这精确对应了乘法法则：$$d(uv) = \dot{u} \cdot v + u \cdot \dot{v}$$。

**基本函数的类型检查**：

对于 $$f : \underbrace{R \times \cdots \times R}_{k} \to R$$，我们有：
- 输入 $$z$$ 的类型为 $$(R \times R)^k$$（$$k$$ 个实数对的嵌套积）
- $$\mathcal{D}\!\vec{\,}(f)$$ 接受 $$z$$ 并返回 $$\langle \text{原值}, \text{导数值} \rangle : R \times R$$

### 5.3 AD 变换的完整规则总结表

| 项 $$M$$ | $$\mathcal{D}\!\vec{\,}(M)$$ |
|---|---|
| $$x : A$$ (变量) | $$x : \mathcal{D}\!\vec{\,}(A)$$ |
| $$r : R$$ (常数) | $$\langle r, 0 \rangle$$ |
| $$\langle M, N \rangle$$ (配对) | $$\langle \mathcal{D}\!\vec{\,}(M), \mathcal{D}\!\vec{\,}(N) \rangle$$ |
| $$\pi_i M$$ (投影) | $$\pi_i\,\mathcal{D}\!\vec{\,}(M)$$ |
| $$\lambda f(x).\, M$$ (抽象) | $$\lambda f(x).\, \mathcal{D}\!\vec{\,}(M)$$ |
| $$M\,N$$ (应用) | $$\mathcal{D}\!\vec{\,}(M)\,\mathcal{D}\!\vec{\,}(N)$$ |
| $$\mathbf{if}(P \leq 0; M, N)$$ (条件) | $$\mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(P) \leq 0; \mathcal{D}\!\vec{\,}(M), \mathcal{D}\!\vec{\,}(N))$$ |
| $$f$$ (基本函数) | $$\lambda z.\, \langle f\langle \vec{\pi_1 z} \rangle, \sum_i (\pi_2 z_i) \cdot \partial_i f\langle \vec{\pi_1 z} \rangle \rangle$$ |

### 5.4 AD 变换示例

**例：变换 ReLU 函数**

原程序：
$$
M \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; 0, x)
$$

应用 AD 变换：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(M) &\equiv \mathcal{D}\!\vec{\,}(\lambda f(x).\, \mathbf{if}(x \leq 0; 0, x)) \\
&= \lambda f(x).\, \mathcal{D}\!\vec{\,}(\mathbf{if}(x \leq 0; 0, x)) && \text{(规则 E5)} \\
&= \lambda f(x).\, \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(x) \leq 0; \mathcal{D}\!\vec{\,}(0), \mathcal{D}\!\vec{\,}(x)) && \text{(规则 E7)} \\
&= \lambda f(x).\, \mathbf{if}(\pi_1 x \leq 0; \langle 0, 0 \rangle, x) && \text{(规则 E1, E2)}
\end{aligned}
$$

注意 $$\mathcal{D}\!\vec{\,}(x)$$ 就是 $$x$$（变量规则，只是类型变了），而 $$x$$ 的类型现在是 $$R \times R$$。因此：

- $$\pi_1 x$$ 是原输入值（决定是否进入 ReLU 的正半轴）
- 在 `0` 分支中返回 $$\langle 0, 0 \rangle$$（原值为 0，导数为 0）
- 在 `x` 分支中返回 $$x = \langle v, \dot{v} \rangle$$（原值和导数值都传递出去）

变换后的程序正确地实现了 ReLU 的前向 AD：当输入 $$> 0$$ 时导数为 1，当输入 $$\leq 0$$ 时导数为 0。

---

## 六、模拟引理 (Simulation Lemma)

### 6.1 引理陈述

我们来到本章最重要的理论结果——**模拟引理 (Simulation Lemma)**：

> **引理 (Simulation Lemma)**：如果 $$M \to N$$（$$M$$ 一步归约到 $$N$$），则 $$\mathcal{D}\!\vec{\,}(M) \to^* \mathcal{D}\!\vec{\,}(N)$$（$$M$$ 的 AD 变换多步归约到 $$N$$ 的 AD 变换）。

用交换图表示：

$$
\begin{CD}
M @>{\text{归约}}>{\to}> N \\
@V{\mathcal{D}\!\vec{\,}(-)}VV @VV{\mathcal{D}\!\vec{\,}(-)}V \\
\mathcal{D}\!\vec{\,}(M) @>{\to^*}>> \mathcal{D}\!\vec{\,}(N)
\end{CD}
$$

**直观含义**：程序的执行和 AD 变换"几乎交换"——先做 AD 变换再执行程序得到的结果，与先执行程序再做 AD 变换得到的结果是一致的（在归约的等价意义下）。这是 AD 可靠性理论的基石。

注意这里是 $$\to^*$$（多步归约）而非 $$\to$$（一步归约）。AD 变换后的程序可能需要多步才能模拟原程序的一步。这是自然的——AD 变换引入了额外的配对、投影和基本函数调用，这些需要额外的归约步骤来"消除"。

### 6.2 证明 (Proof)

我们通过对归约规则分类讨论来证明这个引理。对于每种可能的归约 $$M \to N$$，我们需要展示 $$\mathcal{D}\!\vec{\,}(M) \to^* \mathcal{D}\!\vec{\,}(N)$$。

#### 情形 1：β-归约

原归约：
$$
M \equiv (\lambda f(x).\, M_0)\, N \to M_0[N/x][\lambda f(x).\, M_0 / f] \equiv N'
$$

对 $$M$$ 做 AD 变换：
$$
\mathcal{D}\!\vec{\,}(M) \equiv \mathcal{D}\!\vec{\,}(\lambda f(x).\, M_0)\,\mathcal{D}\!\vec{\,}(N) = (\lambda f(x).\, \mathcal{D}\!\vec{\,}(M_0))\,\mathcal{D}\!\vec{\,}(N)
$$

应用 β-归约：
$$
\mathcal{D}\!\vec{\,}(M) \to \mathcal{D}\!\vec{\,}(M_0)[\mathcal{D}\!\vec{\,}(N)/x][\lambda f(x).\, \mathcal{D}\!\vec{\,}(M_0) / f]
$$

现在我们需要展示这恰好等于 $$\mathcal{D}\!\vec{\,}(N')$$，即：
$$
\mathcal{D}\!\vec{\,}(M_0[N/x][\lambda f(x).\, M_0 / f])
$$

关键观察：$$\mathcal{D}\!\vec{\,}(-)$$ 作为语法变换，与替换交换（因为变换是语法导向的、同态的）：
$$
\mathcal{D}\!\vec{\,}(M_0[\text{替换}]) = \mathcal{D}\!\vec{\,}(M_0)[\text{AD变换后的替换}]
$$

具体来说：
$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(M_0[N/x][\lambda f(x).\, M_0 / f]) &=
\mathcal{D}\!\vec{\,}(M_0)[\mathcal{D}\!\vec{\,}(N)/x][\mathcal{D}\!\vec{\,}(\lambda f(x).\, M_0) / f] \\
&= \mathcal{D}\!\vec{\,}(M_0)[\mathcal{D}\!\vec{\,}(N)/x][\lambda f(x).\, \mathcal{D}\!\vec{\,}(M_0) / f]
\end{aligned}
$$

这恰好是 $$\mathcal{D}\!\vec{\,}(M)$$ 的 β-归约结果。因此在这一情形中，$$\mathcal{D}\!\vec{\,}(M) \to \mathcal{D}\!\vec{\,}(N)$$ 只需要**一步**（而非多步）。

#### 情形 2：投影归约

原归约：
$$
M \equiv \pi_i\langle M_1, M_2 \rangle \to M_i \equiv N
$$

AD 变换：
$$
\mathcal{D}\!\vec{\,}(M) \equiv \pi_i\,\mathcal{D}\!\vec{\,}(\langle M_1, M_2 \rangle) = \pi_i\langle \mathcal{D}\!\vec{\,}(M_1), \mathcal{D}\!\vec{\,}(M_2) \rangle
$$

应用投影归约：
$$
\pi_i\langle \mathcal{D}\!\vec{\,}(M_1), \mathcal{D}\!\vec{\,}(M_2) \rangle \to \mathcal{D}\!\vec{\,}(M_i) = \mathcal{D}\!\vec{\,}(N)
$$

又是一步。AD 变换与投影的交换是直接的。

#### 情形 3：条件分支归约

子情形 3a：$$r \leq 0$$，归约为 $$M$$（第一分支）

原归约：
$$
M \equiv \mathbf{if}(r \leq 0; M_1, M_2) \to M_1 \equiv N
$$

AD 变换：
$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(M) &\equiv \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(r) \leq 0; \mathcal{D}\!\vec{\,}(M_1), \mathcal{D}\!\vec{\,}(M_2)) \\
&= \mathbf{if}(\pi_1\langle r, 0 \rangle \leq 0; \mathcal{D}\!\vec{\,}(M_1), \mathcal{D}\!\vec{\,}(M_2)) \\
&\to \mathbf{if}(r \leq 0; \mathcal{D}\!\vec{\,}(M_1), \mathcal{D}\!\vec{\,}(M_2)) && \text{(投影归约)} \\
&\to \mathcal{D}\!\vec{\,}(M_1) = \mathcal{D}\!\vec{\,}(N) && \text{(条件归约, 因为 } r \leq 0 \text{)}
\end{aligned}
$$

这里需要**两步**：第一步是投影归约（提取原条件值），第二步才是条件分枝。$$\to^*$$ 恰好容纳了这种情况。

子情形 3b：$$r > 0$$，归约为 $$M_2$$（第二分支）

同理，通过两步归约可以得到 $$\mathcal{D}\!\vec{\,}(M_2)$$。

#### 情形 4：基本函数应用归约

原归约：
$$
M \equiv f\langle r_1, \ldots, r_k \rangle \to \llbracket f \rrbracket(r_1, \ldots, r_k) \equiv N
$$

AD 变换：
$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(M) &\equiv \mathcal{D}\!\vec{\,}(f)\,\langle \mathcal{D}\!\vec{\,}(r_1), \ldots, \mathcal{D}\!\vec{\,}(r_k) \rangle \\
&= (\lambda z.\, \langle f\langle \vec{\pi_1 z} \rangle, \sum_i (\pi_2 z_i) \cdot \partial_i f\langle \vec{\pi_1 z} \rangle \rangle)\,\langle \langle r_1, 0 \rangle, \ldots, \langle r_k, 0 \rangle \rangle
\end{aligned}
$$

应用 β-归约和投影归约（多步）：
$$
\begin{aligned}
&\to \langle f\langle r_1, \ldots, r_k \rangle, \sum_i 0 \cdot \partial_i f\langle r_1, \ldots, r_k \rangle \rangle \\
&\to \langle \llbracket f \rrbracket(r_1, \ldots, r_k), 0 \rangle && \text{(基本函数归约)} \\
&= \langle N, 0 \rangle = \mathcal{D}\!\vec{\,}(N) && \text{(常数的 AD 变换)}
\end{aligned}
$$

关键点：当所有输入都是常数（导数为 0）时，基本函数应用的导数也为 0。这与常函数的导数性质一致。

#### 情形 5：合拍规则 (Congruence Rules)

合拍规则的情形通过归纳来处理。例如：

**子情形 5a：函数位置归约**

假设 $$M \equiv M_1\,M_2$$ 且 $$M_1 \to M_1'$$（在函数位置归约）。则：
$$
\mathcal{D}\!\vec{\,}(M) \equiv \mathcal{D}\!\vec{\,}(M_1)\,\mathcal{D}\!\vec{\,}(M_2)
$$

根据归纳假设，$$\mathcal{D}\!\vec{\,}(M_1) \to^* \mathcal{D}\!\vec{\,}(M_1')$$。通过合拍规则（函数应用位置的归约），我们有：
$$
\mathcal{D}\!\vec{\,}(M_1)\,\mathcal{D}\!\vec{\,}(M_2) \to^* \mathcal{D}\!\vec{\,}(M_1')\,\mathcal{D}\!\vec{\,}(M_2) = \mathcal{D}\!\vec{\,}(M_1'\,M_2) = \mathcal{D}\!\vec{\,}(N)
$$

**子情形 5b：参数位置归约**

假设 $$M \equiv M_1\,M_2$$ 且 $$M_2 \to M_2'$$。类似地，通过归纳假设和合拍规则：
$$
\mathcal{D}\!\vec{\,}(M_1)\,\mathcal{D}\!\vec{\,}(M_2) \to^* \mathcal{D}\!\vec{\,}(M_1)\,\mathcal{D}\!\vec{\,}(M_2') = \mathcal{D}\!\vec{\,}(N)
$$

**子情形 5c：条件表达式归约**

假设 $$M \equiv \mathbf{if}(P \leq 0; M_1, M_2)$$ 且 $$P \to P'$$。则：
$$
\mathcal{D}\!\vec{\,}(M) \equiv \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(P) \leq 0; \mathcal{D}\!\vec{\,}(M_1), \mathcal{D}\!\vec{\,}(M_2))
$$

根据归纳假设，$$\mathcal{D}\!\vec{\,}(P) \to^* \mathcal{D}\!\vec{\,}(P')$$。通过合拍规则（投影位置和条件位置）：
$$
\pi_1\,\mathcal{D}\!\vec{\,}(P) \to^* \pi_1\,\mathcal{D}\!\vec{\,}(P')
$$

进而：
$$
\mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(P) \leq 0; \ldots) \to^* \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(P') \leq 0; \ldots) = \mathcal{D}\!\vec{\,}(N)
$$

其他合拍规则（配对、投影、λ-抽象内部的归约）的处理是完全类似的。

### 6.3 证明总结

通过对归约规则的结构归纳 (structural induction on the reduction derivation)，我们覆盖了所有可能的情形。关键观察如下：

1. **AD 变换的同态性**保证了对大多数构造（变量、配对、投影、抽象、应用），变换与归约严格交换（一步对一步）。

2. **需要多步的情形**仅出现在：
   - **条件分支**：需要额外的投影归约来提取原条件值（共 2 步）
   - **基本函数应用**：需要展开 AD 变换引入的 λ-抽象和投影（共 3-4 步）
   - **合拍规则**：由归纳假设产生多步归约

3. 在所有情形中，归约步数的增加是**常数数量级**的——不会出现指数爆炸。这保证了 AD 变换的**复杂度保持**：如果原程序在 `t` 步内终止，AD 变换后的程序在 $$O(t)$$ 步内终止。

---

## 七、核心 Takeaway 与延伸阅读 (Takeaways)

### 核心 Takeaway

1. **PCF 是可微编程的最小形式化载体**：实数类型、积类型和函数类型足以表达神经网络和可微计算的核心结构。递归 λ-抽象统一了函数定义和不动点。

2. **指称语义使用偏函数**：这是处理不终止和不可微性的自然选择。微分域 $$d(M)$$ 精确定义了语义函数可微的开子集。

3. **AD 变换是类型层面的函子**：$$\mathcal{D}\!\vec{\,}(-)$$ 保持类型的代数结构——基类型映射到其对偶，积类型和函数类型逐分量映射。这种范畴论视角为 AD 的形式化提供了优雅的框架。

4. **AD 变换在项层面是同态翻译**：变换与几乎所有语法构造交换，唯一的"代价"是条件分支和基本函数应用需要额外的归约步骤。

5. **模拟引理是 AD 可靠性的基石**：程序执行和 AD 变换几乎交换——这保证了 AD 变换后的程序确实计算了原程序的导数。下一章将基于这个引理建立完整的可靠性定理。

### 延伸阅读

1. **Plotkin, G. D. (1977). "LCF Considered as a Programming Language."** Theoretical Computer Science, 5(3), 223-255. —— PCF 的原始论文。

2. **Scott, D. S. (1993). "A Type-Theoretical Alternative to ISWIM, CUCH, OWHY."** Theoretical Computer Science, 121(1-2), 411-440. —— 指称语义和域论的经典文献。

3. **Abadi, M., and Plotkin, G. D. (2020). "A Simple Differentiable Programming Language."** Proceedings of the ACM on Programming Languages, 4(POPL), 1-28. —— 将 PCF 扩展到可微编程的直接先驱。

4. **Huot, M., Staton, S., and Vakar, M. (2020). "Correctness of Automatic Differentiation via Diffeologies and Categorical Gluing."** Proceedings of FSCD 2020. —— 用范畴论方法证明 AD 正确性，与模拟引理的精神一脉相承。

---

## 八、练习与思考 (Exercises)

1. **PCF 程序编写**：用 PCF 语法写出以下程序的项：
   - (a) softplus 函数 $$\text{softplus}(x) = \log(1 + e^x)$$
   - (b) 两个实数的平方和 $$x^2 + y^2$$
   - (c) 带递归的斐波那契式计算（用实数近似）

2. **归约序列**：写出以下程序的完整归约序列：
   - (a) $$(\lambda f(x).\, \times\!\langle x, x \rangle)\,5$$
   - (b) $$\mathbf{if}((-\!\langle 3, 5 \rangle) \leq 0; 1, 0)$$

3. **AD 变换**：对以下程序手动执行 $$\mathcal{D}\!\vec{\,}(-)$$ 变换，并写出变换后的归约序列：
   - (a) $$M \equiv \lambda f(x).\, \times\!\langle x, x \rangle$$（平方函数）
   - (b) $$N \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; 0, 1)$$（阶跃函数）

4. **微分域分析**：确定以下程序的微分域 $$d(M)$$：
   - (a) $$M \equiv \lambda f(x).\, \lvert x\rvert$$（绝对值函数，用条件分支实现）
   - (b) $$M \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; 0, x^2)$$

5. **模拟引理验证**：对于练习 3(a) 中的平方函数，验证模拟引理的 β-归约情形——构造一个具体的参数 $$r$$，展示 $$\mathcal{D}\!\vec{\,}(M\,r) \to^* \mathcal{D}\!\vec{\,}(r \times r)$$。

6. **（挑战）合拍规则的完整证明**：将 6.2 节中未完成的合拍规则情形（配对内部的归约、投影内部的归约、λ-抽象内部的归约）形式化地补全。

7. **（探索）AD 变换的复杂度分析**：证明存在常数 $$c$$，使得对任意程序 $$M$$，若 $$M \to^t N$$ 则 $$\mathcal{D}\!\vec{\,}(M) \to^{\leq c \cdot t} \mathcal{D}\!\vec{\,}(N)$$。常数 $$c$$ 应该是多少？

---
<!-- chapter-nav -->
<div style="display:flex; justify-content:space-between; align-items:center; padding:1em 0;">
  <div><a href="ch06_任意控制流的前向AD.md">← 第6章 任意控制流的前向AD</a></div>
  <div><a href="index.md">↑ 目录</a></div>
  <div><a href="ch08_前向AD的可靠性与不可靠性.md">第8章 前向AD的可靠性与不可靠性 →</a></div>
</div>
