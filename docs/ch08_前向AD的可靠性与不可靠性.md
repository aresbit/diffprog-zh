# 第8章: 前向AD的可靠性与不可靠性 (Soundness and Unsoundness of Forward AD)

> 原课程: An Introduction to Differentiable Programming, FoPSS 2023
> 主讲: Damiano Mazza (CNRS, LIPN, Universite Sorbonne Paris Nord)

---

## 一、本章概要 (Overview)

前两章建立了 PCF 的形式语法、操作语义、指称语义，以及前向 AD 变换 $$\mathcal{D}\!\vec{\,}(-)$$ 的完整定义。我们还证明了**模拟引理 (Simulation Lemma)**——AD 变换与程序归约"几乎交换"。这一切为本章的核心问题做好了准备：

> **前向 AD 变换是否可靠 (sound)？即，变换后的程序 $$\mathcal{D}\!\vec{\,}_i(M)$$ 的指称语义是否等于原程序 $$M$$ 对第 $$i$$ 个参数的偏导数 $$\partial_i \llbracket M \rrbracket$$？**

这个问题的答案比我们期望的更微妙。本章将建立以下事实：

1. **对于简单程序 (simple programs)——不含 `if` 和不含递归定义的程序——前向 AD 是可靠的。** 这是好消息：在"温和"的程序片段上，AD 变换精确地计算数学导数。

2. **对于包含条件分支的一般程序，前向 AD 可能不可靠。** 通过一个精心构造的反例 `sillyId`，我们将展示 AD 变换在条件分支的边界处给出**错误的导数**——即使数学函数在该点可微。

3. **这个反例并非人为造作。** `ReLU(x) - ReLU(-x)` 恒等于 `x`，是一个处处可微的恒等函数。但前向 AD 在 `x = 0` 处对它的求导结果**不是 1**——而这个模式在真实的神经网络中完全可以出现。

4. **补救方案：稳定点理论。** 下一章将引入"稳定点 (stable points)"和"逼近关系 (approximation relation)"的概念，证明 AD 在稳定点上仍然是可靠的——而"几乎所有"的点都是稳定点。

本章的结构是"建立可靠性 → 发现反例 → 分析根因 → 引出补救"的经典论证弧线。

---

## 二、基本假设与原语函数的可靠性 (Basic Assumption: Soundness at Primitives)

### 2.1 假设陈述

所有可靠性论证的起点是一个关于**基本函数 (primitive functions)** 的假设。令 $$f : \mathbb{R}^k \to \mathbb{R}$$ 是任意一个基本函数（如 $$\sin$$, $$\cos$$, $$+$$, $$\times$$ 等）。我们假设：

$$
\boxed{\;\llbracket \partial_i f \rrbracket = \partial_i \llbracket f \rrbracket \quad \text{在 } d(f) \text{ 上}\;}
$$

**逐条拆解这个假设的含义**：

**(1) 左侧 $$\llbracket \partial_i f \rrbracket$$**: 符号 $$\partial_i f$$ 是基本函数的**语法层面的偏导数**。在定义基本函数集时，我们不仅定义每个 $$f$$ 本身，还定义它的偏导数函数 $$\partial_i f : \mathbb{R}^k \to \mathbb{R}$$（也作为基本函数）。例如，如果 $$f = \times$$（乘法，$$k = 2$$），则：

$$
\partial_1 \times (x, y) = y, \qquad \partial_2 \times (x, y) = x
$$

这些偏导数函数也是基本函数，因此也有自己的指称语义。$$\llbracket \partial_i f \rrbracket$$ 就是施加在这些偏导数函数上的指称语义映射。

**(2) 右侧 $$\partial_i \llbracket f \rrbracket$$**: $$\llbracket f \rrbracket : \mathbb{R}^k \to \mathbb{R}$$ 是基本函数 $$f$$ 的数学语义——一个具体的、实数上的函数。$$\partial_i \llbracket f \rrbracket$$ 是在**数学分析意义下**，$$\llbracket f \rrbracket$$ 对第 $$i$$ 个参数的偏导数。

**(3) "在 $$d(f)$$ 上"**: $$d(f) \subseteq \mathbb{R}^k$$ 是 $$\llbracket f \rrbracket$$ 在其上可微的（最大）开子集——即基本函数 $$f$$ 的微分域。等式仅在这个子集上被要求成立。

**这个假设为什么合理？** 因为在定义基本函数集时，我们就是按照"偏导数函数的指称等于原函数的数学偏导数"来选择的。这是一致性条件 (coherence condition)：我们预先选定的语法偏导数必须与数学偏导数一致。如果这个条件不成立，整个 AD 的大厦就失去了根基——无论变换规则多么精巧，最终计算出的"导数"都不是真正的数学导数。

### 2.2 基本假设的展开形式

将假设展开为更具体的形式：

$$
\forall \vec{r} = (r_1, \ldots, r_k) \in d(f), \quad \forall i \in \{1, \ldots, k\}:
$$

$$
\llbracket \partial_i f \rrbracket(r_1, \ldots, r_k) = \frac{\partial}{\partial x_i}\Big\vert _{\vec{x} = \vec{r}} \llbracket f \rrbracket(x_1, \ldots, x_k)
$$

**全称量词的解释**：
- $$\forall \vec{r} \in d(f)$$: 对 $$f$$ 的定义域中所有可微的输入点
- $$\forall i \in \{1, \ldots, k\}$$: 对每个参数位置

这等价于说：**对于基本函数，语法层面的偏导数和语义层面的偏导数在可微点上完全一致。**

### 2.3 逐例验证

**例 1：加法 `+ : R² → R`**

- $$\llbracket + \rrbracket(x, y) = x + y$$
- $$d(+) = \mathbb{R}^2$$（加法处处可微）
- $$\partial_1 \llbracket + \rrbracket(x, y) = 1$$（数学偏导数）
- $$\partial_2 \llbracket + \rrbracket(x, y) = 1$$
- 语法偏导数：$$\partial_1 + (x, y)$$
- 指称：$$\llbracket \partial_1 + \rrbracket(x, y)$$
- 按定义 $$\partial_1 +$$ 就是常函数 $$(x, y) \mapsto 1$$，所以 $$\llbracket \partial_1 + \rrbracket(x, y) = 1 = \partial_1 \llbracket + \rrbracket(x, y)$$。✓

**例 2：乘法 `× : R² → R`**

- $$\llbracket \times \rrbracket(x, y) = x \cdot y$$
- $$d(\times) = \mathbb{R}^2$$
- $$\partial_1 \llbracket \times \rrbracket(x, y) = y$$, $$\partial_2 \llbracket \times \rrbracket(x, y) = x$$
- 语法偏导数：$$\partial_1 \times$$ 定义为投影到第二个参数，$$\partial_2 \times$$ 定义为投影到第一个参数
- $$\llbracket \partial_1 \times \rrbracket(x, y) = y = \partial_1 \llbracket \times \rrbracket(x, y)$$。✓

**例 3：三角函数 `sin : R → R`**

- $$\llbracket \sin \rrbracket(x) = \sin(x)$$
- $$d(\sin) = \mathbb{R}$$
- $$\partial_1 \llbracket \sin \rrbracket(x) = \cos(x)$$
- 语法偏导数：$$\partial_1 \sin$$ 必须是基本函数，定义为 `cos`
- $$\llbracket \partial_1 \sin \rrbracket(x) = \cos(x) = \partial_1 \llbracket \sin \rrbracket(x)$$。✓

---

## 三、单变量导数的形式化定义 (Formal Definition of Directional Derivative)

### 3.1 上下文设定

考虑一个以 $$n$$ 个实数变量为输入的程序：

$$
x_1 : R, \; x_2 : R, \; \ldots, \; x_n : R \quad \vdash \quad M : R
$$

程序 $$M$$ 在上下文 $$\Gamma = \{x_1 : R, \ldots, x_n : R\}$$ 中具有类型 $$R$$。其指称语义为：

$$
\llbracket M \rrbracket : \mathbb{R}^n \rightharpoonup \mathbb{R}
$$

是一个从 $$\mathbb{R}^n$$ 到 $$\mathbb{R}$$ 的偏函数。

### 3.2 One-Hot 种子初始化

前向 AD 的目标是计算 $$\llbracket M \rrbracket$$ 关于第 $$i$$ 个变量 $$x_i$$ 的偏导数。前向 AD 使用 one-hot 编码来指定求导方向。对每个输入变量，我们将其初始值替换为一个有序对 $$\langle \text{值}, \text{切线} \rangle$$：

- 第 $$i$$ 个变量（我们对其求导的变量）：种子为 $$\langle x_i, 1 \rangle$$——切线值为 1，表示"扰动这个变量"
- 其他变量（我们不对其求导的变量）：种子为 $$\langle x_j, 0 \rangle$$——切线值为 0，表示"不扰动这些变量"

这等价于选择标准基向量 $$e_i = (0, \ldots, 0, 1, 0, \ldots, 0)$$ 作为切向量方向。

**为什么这是对的？** 因为偏导数 $$\partial_i f(\vec{x})$$ 的定义是：

$$
\partial_i f(\vec{x}) = \lim_{h \to 0} \frac{f(\vec{x} + h \cdot e_i) - f(\vec{x})}{h}
$$

即函数在方向 $$e_i$$ 上的方向导数。前向 AD 通过传播切向量 $$e_i$$ 来计算这个方向导数。

### 3.3 $$\mathcal{D}\!\vec{\,}_i(M)$$ 的形式化定义

我们定义算子 $$\mathcal{D}\!\vec{\,}_i(M)$$，它表示"对程序 $$M$$ 的第 $$i$$ 个输入变量做前向 AD"：

$$
\boxed{\;\mathcal{D}\!\vec{\,}_i(M) \;:=\; \pi_2\,\mathcal{D}\!\vec{\,}(M)\big[\,\langle x_1, 0 \rangle / x_1\,\big]\,\big[\,\langle x_2, 0 \rangle / x_2\,\big]\,\cdots\,\big[\,\langle x_i, 1 \rangle / x_i\,\big]\,\cdots\,\big[\,\langle x_n, 0 \rangle / x_n\,\big]\;}
$$

**逐层拆解**：

**(1) 核心变换 $$\mathcal{D}\!\vec{\,}(M)$$**: 首先对整个程序 $$M$$ 做第 7 章定义的 AD 变换。结果是一个类型为 $$\mathcal{D}\!\vec{\,}(R) = R \times R$$ 的程序——它返回一个对 $$\langle \text{原值}, \text{导数值} \rangle$$。

**(2) 变量替换 $$[\langle x_j, v \rangle / x_j]$$**: 将自由变量 $$x_j$$（原类型为 $$R$$）替换为有序对 $$\langle x_j, v \rangle$$（类型为 $$R \times R = \mathcal{D}\!\vec{\,}(R)$$）。注意这里的 $$x_j$$ 在替换后仍然是一个自由变量（现在类型变成了 $$R \times R$$），它代表"输入的原值和初始切线"的对。

**(3) One-hot 切线配置**: 替换序列 $$[\langle x_1, 0 \rangle / x_1] \cdots [\langle x_i, 1 \rangle / x_i] \cdots [\langle x_n, 0 \rangle / x_n]$$ 实现了 one-hot 编码：
- $$x_i$$ 的初始切线为 1（我们要计算对这个变量的偏导数）
- 所有其他 $$x_j$$ 的初始切线为 0

**(4) 投影 $$\pi_2$$**: $$\mathcal{D}\!\vec{\,}_i(M)$$ 最终提取第二分量——切线/导数分量。这正好是我们在前向 AD 传播的最终签名：给定输入值，输出导数。

**(5) 类型检查**: $$\mathcal{D}\!\vec{\,}_i(M)$$ 的类型仍然是 $$R$$（实数）。因为在替换后，$$\mathcal{D}\!\vec{\,}(M)$$ 的类型为 $$R \times R$$，$$\pi_2$$ 从中提取 $$R$$。整个程序读取 $$n$$ 个实数并输出一个实数（偏导数值）。

### 3.4 具体示例：对二元程序求 $$\partial_1$$

考虑程序 $$M \equiv \times\langle x_1, x_2 \rangle$$（即 $$x_1 \cdot x_2$$），我们计算 $$\mathcal{D}\!\vec{\,}_1(M)$$：

**步骤 1：AD 变换**

$$
\mathcal{D}\!\vec{\,}(\times\langle x_1, x_2 \rangle) = \mathcal{D}\!\vec{\,}(\times)\,\langle \mathcal{D}\!\vec{\,}(x_1), \mathcal{D}\!\vec{\,}(x_2) \rangle = \mathcal{D}\!\vec{\,}(\times)\,\langle x_1, x_2 \rangle
$$

展开 $$\mathcal{D}\!\vec{\,}(\times)$$（回顾第 7 章规则 E8）：

$$
\mathcal{D}\!\vec{\,}(\times) \equiv \lambda z.\, \langle \times\langle \pi_1 z_1, \pi_1 z_2 \rangle, \; (\pi_2 z_1) \cdot (\pi_1 z_2) + (\pi_2 z_2) \cdot (\pi_1 z_1) \rangle
$$

应用到 $$\langle x_1, x_2 \rangle$$ 得：

$$
\langle \times\langle \pi_1 x_1, \pi_1 x_2 \rangle, \; (\pi_2 x_1) \cdot (\pi_1 x_2) + (\pi_2 x_2) \cdot (\pi_1 x_1) \rangle
$$

**步骤 2：One-hot 替换**

替换 $$x_1 \mapsto \langle x_1, 1 \rangle$$（要对 $$\partial_1$$ 求导），$$x_2 \mapsto \langle x_2, 0 \rangle$$：

$$
\begin{aligned}
&\langle \times\langle \pi_1\langle x_1, 1 \rangle, \pi_1\langle x_2, 0 \rangle \rangle, \; (\pi_2\langle x_1, 1 \rangle) \cdot (\pi_1\langle x_2, 0 \rangle) + (\pi_2\langle x_2, 0 \rangle) \cdot (\pi_1\langle x_1, 1 \rangle) \rangle \\
\to\;&\langle \times\langle x_1, x_2 \rangle, \; 1 \cdot x_2 + 0 \cdot x_1 \rangle \\
\to\;&\langle x_1 \cdot x_2, \; x_2 \rangle
\end{aligned}
$$

**步骤 3：投影**

$$
\mathcal{D}\!\vec{\,}_1(M) = \pi_2\langle x_1 \cdot x_2, \; x_2 \rangle = x_2
$$

结果：$$\mathcal{D}\!\vec{\,}_1(\times\langle x_1, x_2 \rangle) = x_2$$。其指称 $$\llbracket \mathcal{D}\!\vec{\,}_1(M) \rrbracket(x_1, x_2) = x_2$$，恰好等于 $$\partial_1(x_1 \cdot x_2) = x_2$$。✓

**对 $$\partial_2$$ 同理**：

$$
\mathcal{D}\!\vec{\,}_2(M) = x_1 = \partial_2(x_1 \cdot x_2)
$$

---

## 四、可靠性的形式化定义 (Formal Definition of Soundness)

### 4.1 定义陈述

我们定义前向 AD 变换 $$\mathcal{D}\!\vec{\,}$$ 在一个子集 $$S \subseteq d(M)$$ 上是**可靠的 (sound)**：

> **定义 (Soundness)**：$$\mathcal{D}\!\vec{\,}$$ 在 $$S \subseteq d(M)$$ 上是可靠的，当且仅当对每个 $$i \in \{1, \ldots, n\}$$，
>
> $$
> \boxed{\;\llbracket \mathcal{D}\!\vec{\,}_i(M) \rrbracket \;=\; \partial_i \llbracket M \rrbracket \quad \text{在 } S \text{ 上}\;}
> $$

**分解这个定义**：

**(1) $$\partial_i \llbracket M \rrbracket$$**: 数学函数 $$\llbracket M \rrbracket : \mathbb{R}^n \rightharpoonup \mathbb{R}$$ 对第 $$i$$ 个参数的分析意义上的偏导数。这是在理想数学世界中的"正确答案"。

**(2) $$\llbracket \mathcal{D}\!\vec{\,}_i(M) \rrbracket$$**: 对程序 $$M$$ 做 AD 变换，然后用 one-hot 编码提取第 $$i$$ 个偏导数，再取指称语义。这是 AD 工具实际计算出的"答案"。

**(3) "在 $$S$$ 上"**: 等式仅在子集 $$S \subseteq \mathbb{R}^n$$ 上被要求成立。$$S$$ 必须是 $$d(M)$$（$$M$$ 的可微域）的子集——在不可是微的点上谈论导数的正确性没有意义。

**(4) 对每个 $$i \in \{1, \ldots, n\}$$**: 可靠性是对**所有**偏导数方向而言的。不过，由于 AD 变换是逐方向对称的，通常证明对一个 $$i$$ 成立就足以推广到所有 $$i$$。

### 4.2 理想目标与现实限制

**理想目标**：$$\mathcal{D}\!\vec{\,}$$ 在**整个** $$d(M)$$ 上是可靠的，即对每个程序 $$M$$ 和每个 $$i$$：

$$
\forall \vec{r} \in d(M): \quad \llbracket \mathcal{D}\!\vec{\,}_i(M) \rrbracket(\vec{r}) = \partial_i \llbracket M \rrbracket(\vec{r})
$$

这意味着 AD 变换对**任意**程序在**所有**可微点上都给出正确的导数。

**现实**：这个理想目标**不成立**。存在程序（甚至非常简单的、可微的程序），其 AD 变换在某些可微点上给出错误的导数。本章的核心任务就是：

1. 证明可靠性在**受限的程序类**（简单程序）上成立
2. 构造一个反例，展示可靠性在**一般程序**上失败
3. 分析失败的根源
4. 引出补救方案（稳定点理论，见第 9 章）

---

## 五、简单程序 (Simple Programs)

### 5.1 定义

**定义 (Simple Program)**：PCF 程序 $$M$$ 是**简单的 (simple)**，当且仅当它不包含：
1. **条件分支** `if(P ≤ 0; M₁, M₂)`
2. **递归定义**——即 $$\lambda f(x).\, M$$ 中 $$f$$ 不在 $$M$$ 中自由出现（换言之，只使用非递归的 $$\lambda$$-抽象）

等价地说，简单程序是仅使用**基本函数、配对、投影和（非递归的）函数应用**构造出来的程序。

### 5.2 为什么简单程序"足够"？

一个简单程序可能包含函数抽象和应用，从而具有相当丰富的结构。但关键性质是：

> **每个简单程序都可以通过归约化为范式 (normal form)**——一个不包含任何 β-可归约式的项。由于没有递归和条件分支，归约过程总是终止的（强正规化, strong normalization），且范式是**直线程序** (straight-line program) 的一种语法表示。

让我们精确地论证这一点：

**引理 (Strong Normalization for Simple Programs)**：每个简单程序有唯一的范式。

**证明概要**：
- 简单程序的 β-归约展开函数定义，但由于没有递归，每个函数名仅被展开有限次。
- 没有条件分支意味着执行路径是唯一的（没有分叉，因而也没有需要"评估条件"的延迟）。
- 基本函数的应用总是归约到实常数（在具体输入下）。
- 因此，归约过程是强终止的——Church-Rosser 性质保证范式唯一。

**范式与直线程序的对应**：一个简单程序归约到范式后，其结构是：$$f\langle c_1, \ldots, c_k \rangle$$（基本函数应用到实常数）或 $$\langle V_1, V_2 \rangle$$（范式对的嵌套）或 $$\lambda f(x).\, V$$（函数抽象，但函数体已经是范式）。这样的范式等同于一个无分支、无循环的直线程序——一系列原语操作的顺序复合，其中每条操作直接对应于一个基本函数应用。

**为什么这是"足够"的？** 因为如果我们能证明 AD 变换在**直线程序**上是可靠的（第 5 章已经证明了这一点），并且模拟引理（第 7 章）保证了：

$$
M \to^* V \;\Longrightarrow\; \mathcal{D}\!\vec{\,}(M) \to^* \mathcal{D}\!\vec{\,}(V)
$$

那么 $$\mathcal{D}\!\vec{\,}(M)$$ 和 $$\mathcal{D}\!\vec{\,}(V)$$ 有相同的指称语义（归约保持指称）。由于 $$M$$ 和 $$V$$ 也有相同的指称，$$\mathcal{D}\!\vec{\,}(M)$$ 的可靠性就归约到了 $$\mathcal{D}\!\vec{\,}(V)$$ 在直线程序上的可靠性。

### 5.3 可靠性定理

> **定理 (Soundness for Simple Programs)**：对每个简单程序 $$t$$，$$\mathcal{D}\!\vec{\,}$$ 在 $$d(t)$$ 上是可靠的。即：
>
> $$
> \forall \vec{r} \in d(t),\; \forall i: \quad \llbracket \mathcal{D}\!\vec{\,}_i(t) \rrbracket(\vec{r}) = \partial_i \llbracket t \rrbracket(\vec{r})
> $$

**证明路径一：直接归约法 (Direct Reduction)**

1. 将简单程序 $$t$$ 归约到范式 $$V$$：$$t \to^* V$$
2. 范式 $$V$$ 对应一个直线程序
3. 对直线程序，第 5 章的 Joss 定理保证了 AD 变换**处处**正确（在直线程序中，所有基本函数可微且没有分支边界，因此 $$d(V) = \mathbb{R}^n$$ 且 AD 处处正确）
4. 根据模拟引理，$$\mathcal{D}\!\vec{\,}(t) \to^* \mathcal{D}\!\vec{\,}(V)$$，两者有相同指称
5. 根据归约的合流性，$$t$$ 和 $$V$$ 有相同指称
6. 因此：

$$
\llbracket \mathcal{D}\!\vec{\,}_i(t) \rrbracket = \llbracket \mathcal{D}\!\vec{\,}_i(V) \rrbracket = \partial_i \llbracket V \rrbracket = \partial_i \llbracket t \rrbracket
$$

**交换图直观表示**：

$$
\begin{CD}
\text{简单程序 } t @>{\text{归约到范式}}>{}> \text{直线程序 } V \\
@V{\mathcal{D}\!\vec{\,}(-)}VV @VV{\mathcal{D}\!\vec{\,}(-)}V \\
\mathcal{D}\!\vec{\,}(t) @>{\to^*}>> \mathcal{D}\!\vec{\,}(V) \\
@VV{\llbracket\cdot\rrbracket}V @VV{\llbracket\cdot\rrbracket}V \\
\llbracket\mathcal{D}\!\vec{\,}(t)\rrbracket @>{=}>> \llbracket\mathcal{D}\!\vec{\,}(V)\rrbracket = \partial\llbracket V\rrbracket = \partial\llbracket t\rrbracket
\end{CD}
$$

这条证明路径的优点在于其直接性——将问题归约到我们已经理解的直线程序情形。但它依赖于强正规化性质（这对于简单程序成立，但对一般程序不成立）。

**证明路径二：逻辑关系法 (Logical Relations)**

逻辑关系 (logical relation) 是一种编程语言理论中的标准技巧。我们定义一个关系 $$R_A$$ 在每个类型 $$A$$ 上，使得：

- 对于基类型 $$R$$：$$R_R(v, \dot{v}, f)$$ 当且仅当 $$\dot{v} = f'(v)$$（切线值等于数学导数）
- 对于函数类型 $$A \to B$$：两个函数相关当且仅当它们将相关的输入映射到相关的输出

然后我们证明：

1. **基本引理 (Fundamental Lemma)**：每个简单程序在逻辑关系中与自己的 AD 变换相关
2. 逻辑关系蕴含可靠性（对基类型的程序，相关的条件恰好就是导数正确性）

逻辑关系法的优势在于它不依赖于归约——它直接对程序语法进行归纳，因此可以推广处理某些非终止程序（通过 Scott 域论中的"可容许关系"技术）。

**两者等价性**：对于简单程序，这两种证明方法给出了相同的结果。直接归约法更直观，逻辑关系法更通用。Mazza 在课程中提到了这两种途径，暗示学生可以根据自己的偏好选择理解路径。

### 5.4 简单程序可靠性定理的意义

简单程序可靠性定理告诉我们：**在没有条件分支和递归的情况下，前向 AD 是完美可靠的**——在**所有**可微点上都给出正确的导数。这使得我们可以放心地对计算图、前馈网络的正向传播等"无分支"计算使用 AD。

但问题在于：**神经网络中处处都有条件分支**——ReLU 就是一个 `if`，max-pooling 是一个 \(n\)-元比较的复合，即使是简单的 `clip` 操作也涉及分支。这些分支使得程序不再是"简单的"，从而打开了不可靠性的大门。

---

## 六、不可靠性：`sillyId` 反例 (Unsoundness: The Counterexample)

### 6.1 构造反例程序

考虑以下 PCF 程序：

$$
\boxed{\;
\mathbf{sillyId} \;\equiv\; \lambda f(x).\, \mathbf{if}\big(x \leq 0;\; \mathbf{if}(-x \leq 0;\; 0,\; x),\; x\big)
\;}
$$

**语法解析**：

```
sillyId(x):
    if x <= 0:
        if -x <= 0:
            return 0    // 分支 A
        else:
            return x    // 分支 B
    else:
        return x        // 分支 C
```

让我们仔细分析这个程序的语义。

### 6.2 `sillyId` 的数学语义

逐分支追踪：

**Case 1: $$x \leq 0$$ 且 $$-x \leq 0$$（即 $$x \geq 0$$）**

这种情况要求同时满足 $$x \leq 0$$ 和 $$x \geq 0$$，即 $$x = 0$$。

当 $$x = 0$$ 时：进入外层 then 分支（$$x \leq 0$$ 为真），然后进入内层 then 分支（$$-x = 0 \leq 0$$ 为真），返回 $$0$$。

**Case 2: $$x \leq 0$$ 且 $$-x > 0$$（即 $$x < 0$$）**

当 $$x < 0$$ 时：$$x \leq 0$$ 为真，$$-x > 0$$（即 $$-x \leq 0$$ 为假），进入内层 else 分支，返回 $$x$$。

**Case 3: $$x > 0$$**

当 $$x > 0$$ 时：$$x \leq 0$$ 为假，直接进入外层 else 分支，返回 $$x$$。

**总结**：

$$
\llbracket \mathbf{sillyId} \rrbracket(x) = \begin{cases}
0, & x = 0 \\
x, & x \neq 0
\end{cases}
$$

对于所有实数 $$x \in \mathbb{R}$$，$$\llbracket \mathbf{sillyId} \rrbracket(x) = x$$。因为当 $$x = 0$$ 时返回 $$0$$（恰好等于 $$x$$），当 $$x \neq 0$$ 时返回 $$x$$（就是 $$x$$ 本身）。因此：

$$
\boxed{\;\llbracket \mathbf{sillyId} \rrbracket = \mathbf{id} \;}
$$

即 `sillyId` 的数学语义正是实数上的恒等函数。恒等函数是**处处可微的**，且 $$\partial_1 \llbracket \mathbf{sillyId} \rrbracket(x) = 1$$ 对所有 $$x$$（包括 $$x = 0$$）成立。$$d(\mathbf{sillyId}) = \mathbb{R}$$。

### 6.3 AD 变换：逐步追踪

现在我们对 `sillyId` 施加前向 AD 变换 $$\mathcal{D}\!\vec{\,}_1$$（对唯一的输入 $$x$$ 求导）。

**步骤 1：应用 $$\mathcal{D}\!\vec{\,}$$ 变换**

回顾第 7 章的变换规则：

- 规则 E5（抽象）：$$\mathcal{D}\!\vec{\,}(\lambda f(x).\, M) = \lambda f(x).\, \mathcal{D}\!\vec{\,}(M)$$
- 规则 E7（条件）：$$\mathcal{D}\!\vec{\,}(\mathbf{if}(P \leq 0; M, N)) = \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(P) \leq 0; \mathcal{D}\!\vec{\,}(M), \mathcal{D}\!\vec{\,}(N))$$
- 规则 E2（常数）：$$\mathcal{D}\!\vec{\,}(0) = \langle 0, 0 \rangle$$
- 规则 E1（变量）：$$\mathcal{D}\!\vec{\,}(x) = x$$（类型变为 $$R \times R$$）

逐层展开：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(\mathbf{sillyId}) &\equiv \mathcal{D}\!\vec{\,}\big(\lambda f(x).\, \mathbf{if}(x \leq 0; \mathbf{if}(-x \leq 0; 0, x), x)\big) \\[4pt]
&= \lambda f(x).\, \mathcal{D}\!\vec{\,}\big(\mathbf{if}(x \leq 0; \mathbf{if}(-x \leq 0; 0, x), x)\big) && \text{(规则 E5)} \\[4pt]
&= \lambda f(x).\, \mathbf{if}\big(\pi_1\,\mathcal{D}\!\vec{\,}(x) \leq 0;\; \mathcal{D}\!\vec{\,}(\mathbf{if}(-x \leq 0; 0, x)),\; \mathcal{D}\!\vec{\,}(x)\big) && \text{(规则 E7, 外层 if)} \\[4pt]
&= \lambda f(x).\, \mathbf{if}\big(\pi_1\,x \leq 0;\; \mathcal{D}\!\vec{\,}(\mathbf{if}(-x \leq 0; 0, x)),\; x\big) && \text{(规则 E1: } \mathcal{D}\!\vec{\,}(x) = x\text{)}
\end{aligned}
$$

现在变换内层的 `if`：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(\mathbf{if}(-x \leq 0; 0, x)) &= \mathbf{if}\big(\pi_1\,\mathcal{D}\!\vec{\,}(-x) \leq 0;\; \mathcal{D}\!\vec{\,}(0),\; \mathcal{D}\!\vec{\,}(x)\big) && \text{(规则 E7)} \\[4pt]
&= \mathbf{if}\big(\pi_1\,\mathcal{D}\!\vec{\,}(-)\,\mathcal{D}\!\vec{\,}(x) \leq 0;\; \langle 0, 0 \rangle,\; x\big) && \text{(规则 E2, E1)}
\end{aligned}
$$

变换基本函数 `-`（一元取负）：

$$
\mathcal{D}\!\vec{\,}(-) = \lambda z.\, \langle -\langle\pi_1 z_1\rangle, \; (\pi_2 z_1) \cdot (-1) \rangle
$$

因为 $$\partial_1(-)(a) = -1$$（取负函数的导数恒为 $$-1$$）。

应用到 $$\mathcal{D}\!\vec{\,}(x) = x$$（类型为 $$R \times R$$，其第一个分量是 $$\pi_1 x$$，第二个分量是 $$\pi_2 x$$）：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(-)\,\mathcal{D}\!\vec{\,}(x) &= (\lambda z.\, \langle -\langle\pi_1 z_1\rangle, \; (\pi_2 z_1) \cdot (-1) \rangle)\,x \\[4pt]
&\to \langle -\langle\pi_1 x\rangle, \; (\pi_2 x) \cdot (-1) \rangle \\[4pt]
&= \langle -\pi_1 x, \; -\pi_2 x \rangle
\end{aligned}
$$

因此内层条件表达式变为：

$$
\pi_1\langle -\pi_1 x, \; -\pi_2 x \rangle \leq 0 \;\equiv\; (-\pi_1 x) \leq 0
$$

**组装完整的 $$\mathcal{D}\!\vec{\,}(\mathbf{sillyId})$$**：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}(\mathbf{sillyId}) &\equiv \lambda f(x).\, \mathbf{if}\big(\pi_1 x \leq 0; \\[4pt]
&\qquad \mathbf{if}\big(\pi_1\langle -\pi_1 x, -\pi_2 x \rangle \leq 0;\; \langle 0, 0 \rangle,\; x\big), \\[4pt]
&\qquad x\big) \\[8pt]
&\to \lambda f(x).\, \mathbf{if}\big(\pi_1 x \leq 0; \\[4pt]
&\qquad \mathbf{if}\big((-\pi_1 x) \leq 0;\; \langle 0, 0 \rangle,\; x\big), \\[4pt]
&\qquad x\big)
\end{aligned}
$$

**步骤 2：One-hot 替换并投影**

现在计算 $$\mathcal{D}\!\vec{\,}_1(\mathbf{sillyId})$$：

$$
\mathcal{D}\!\vec{\,}_1(\mathbf{sillyId}) = \pi_2\,\mathcal{D}\!\vec{\,}(\mathbf{sillyId})[\langle x, 1 \rangle / x]
$$

将 $$\mathcal{D}\!\vec{\,}(\mathbf{sillyId})$$ 应用于参数 $$\langle x, 1 \rangle$$（类型为 $$R \times R$$——第一个分量是原值 $$x$$，第二个分量是初始切线 $$1$$）：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_1(\mathbf{sillyId}) &\equiv \pi_2\Big(\mathcal{D}\!\vec{\,}(\mathbf{sillyId})\,\langle x, 1 \rangle\Big) \\[4pt]
&= \pi_2\Big( \mathbf{if}\big(\pi_1\langle x, 1 \rangle \leq 0; \\[4pt]
&\qquad \mathbf{if}\big((-\pi_1\langle x, 1 \rangle) \leq 0;\; \langle 0, 0 \rangle,\; \langle x, 1 \rangle\big), \\[4pt]
&\qquad \langle x, 1 \rangle\big) \Big)
\end{aligned}
$$

归约投影和取负：

- $$\pi_1\langle x, 1 \rangle = x$$
- $$-\pi_1\langle x, 1 \rangle = -x$$

得到：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_1(\mathbf{sillyId}) &= \pi_2\Big( \mathbf{if}\big(x \leq 0; \\[4pt]
&\qquad \mathbf{if}\big((-x) \leq 0;\; \langle 0, 0 \rangle,\; \langle x, 1 \rangle\big), \\[4pt]
&\qquad \langle x, 1 \rangle\big) \Big)
\end{aligned}
$$

**步骤 3：提取 $$\pi_2$$（第二分量/导数）**

现在我们有一个三元的分支结构。$$\pi_2$$ 在外层，它作用于条件表达式的**结果**。我们需要逐情形追踪：

**情形 A**（$$x \leq 0$$ 且 $$-x \leq 0$$，即 $$x = 0$$）：

条件的结果是 $$\langle 0, 0 \rangle$$。$$\pi_2\langle 0, 0 \rangle = 0$$。

**情形 B**（$$x \leq 0$$ 且 $$-x > 0$$，即 $$x < 0$$）：

条件的结果是 $$\langle x, 1 \rangle$$。$$\pi_2\langle x, 1 \rangle = 1$$。

**情形 C**（$$x > 0$$）：

条件的结果是 $$\langle x, 1 \rangle$$。$$\pi_2\langle x, 1 \rangle = 1$$。

**等价程序**：

在 $$\pi_2$$ 被"推入"各分支后（利用 $$\pi_2\langle \ldots \rangle$$ 的归约规则），$$\mathcal{D}\!\vec{\,}_1(\mathbf{sillyId})$$ 等价于：

$$
\boxed{\;
\mathcal{D}\!\vec{\,}_1(\mathbf{sillyId}) \;\sim\; \mathbf{if}\big(x \leq 0;\; \mathbf{if}(-x \leq 0;\; 0,\; 1),\; 1\big)
\;}
$$

**完整推导链条**：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_1(\mathbf{sillyId})
&\equiv \pi_2\Big( \mathbf{if}\big(x \leq 0;\; \mathbf{if}(-x \leq 0;\; \langle 0, 0 \rangle,\; \langle x, 1 \rangle),\; \langle x, 1 \rangle\big) \Big) \\[4pt]
&\to^* \mathbf{if}\big(x \leq 0;\; \pi_2(\mathbf{if}(-x \leq 0;\; \langle 0, 0 \rangle,\; \langle x, 1 \rangle)),\; \pi_2\langle x, 1 \rangle\big) \\[4pt]
&\to \mathbf{if}\big(x \leq 0;\; \pi_2(\mathbf{if}(-x \leq 0;\; \langle 0, 0 \rangle,\; \langle x, 1 \rangle)),\; 1\big) \\[4pt]
&\to^* \mathbf{if}\big(x \leq 0;\; \mathbf{if}(-x \leq 0;\; \pi_2\langle 0, 0 \rangle,\; \pi_2\langle x, 1 \rangle),\; 1\big) \\[4pt]
&\to \mathbf{if}\big(x \leq 0;\; \mathbf{if}(-x \leq 0;\; 0,\; 1),\; 1\big)
\end{aligned}
$$

### 6.4 可靠性的失败

现在比较两边的指称：

**左侧 — AD 计算的"导数"**：

$$
\llbracket \mathcal{D}\!\vec{\,}_1(\mathbf{sillyId}) \rrbracket(x) = \begin{cases}
0, & x = 0 \\
1, & x \neq 0
\end{cases}
$$

**右侧 — 数学偏导数**：

$$
\partial_1 \llbracket \mathbf{sillyId} \rrbracket(x) = \partial_1 (\mathbf{id})(x) = 1, \quad \forall x \in \mathbb{R}
$$

在 $$x = 0$$ 处：

$$
\boxed{\;\llbracket \mathcal{D}\!\vec{\,}_1(\mathbf{sillyId}) \rrbracket(0) = 0 \;\neq\; 1 = \partial_1 \llbracket \mathbf{sillyId} \rrbracket(0)\;}
$$

**AD 给出了错误的答案！** 在 $$x = 0$$ 处——一个 $$\llbracket \mathbf{sillyId} \rrbracket$$ 完全可微的点——AD 计算出的"导数"是 $$0$$，而真正的数学导数是 $$1$$。

### 6.5 为什么会失败？深层原因分析

这个失败的原因深深植根于 AD 变换处理条件分支的方式。让我们做一次根本性的诊断。

**记忆要点**：回顾 AD 变换对条件分支的规则（规则 E7）：

$$
\mathcal{D}\!\vec{\,}(\mathbf{if}(P \leq 0; M, N)) = \mathbf{if}(\pi_1\,\mathcal{D}\!\vec{\,}(P) \leq 0; \mathcal{D}\!\vec{\,}(M), \mathcal{D}\!\vec{\,}(N))
$$

关键观察：**两个分支 $$\mathcal{D}\!\vec{\,}(M)$$ 和 $$\mathcal{D}\!\vec{\,}(N)$$ 中的切线计算是独立进行的。** 每个分支内部，AD 变换传播的切线值可能完全不同。在 `sillyId` 中：

- **外层 else 分支**（$$x > 0$$）：`return x`。AD 变换保持切线为 $$1$$。导数 = $$1$$。✓
- **外层 then 分支 + 内层 else 分支**（$$x < 0$$）：同样 `return x`。切线保持为 $$1$$。导数 = $$1$$。✓
- **外层 then 分支 + 内层 then 分支**（$$x = 0$$）：`return 0`。$$0$$ 作为常数，AD 变换给出 $$\langle 0, 0 \rangle$$。切线 = $$0$$。导数 = $$0$$。✗

问题在于：**当 $$x = 0$$ 时，程序沿" $$0$$ 分支 "执行，该分支内部将导数计算为 $$0$$。但程序整体对应的数学函数 $$f(x) = x$$ 的导数是 $$1$$。两个分支内部的 AD 变换都基于该分支内部的**局部分析**——它们不能"看到"其他分支的行为。**

更一般地，AD 变换的"局部正确性"（在每个分支内部正确）并不蕴含"全局正确性"（对所有输入正确），因为：

1. 在分支边界处，程序可能走上一个"导数行为与众不同"的分支
2. 然而该程序对应的数学函数在边界处却可能有完全不同的解析行为
3. AD 变换没有"纵观全局"的能力——它只能在各分支内局部地传播切线

这本质上是 AD 作为**语法变换**的限制：它操作的是程序的**语法表示**，而非其**数学语义**。两个语法不同但语义等价的程序，其 AD 变换可能给出不同的结果。

---

## 七、深入分析：切线传播的两条路径不通信 (Tangent Paths Do Not Communicate)

### 7.1 问题的拓扑本质

考虑 `sillyId` 的输入空间（$$\mathbb{R}$$）被切分为三个区域：

| 区域 | 条件 | 执行的分支 | 分支内部的局部导数 |
|------|------|-----------|-------------------|
| $$(-\infty, 0)$$ | $$x < 0$$ | 外层 then, 内层 else (返回 $$x$$) | $$1$$ |
| $$\{0\}$$ | $$x = 0$$ | 外层 then, 内层 then (返回 $$0$$) | $$0$$ |
| $$(0, \infty)$$ | $$x > 0$$ | 外层 else (返回 $$x$$) | $$1$$ |

数学函数 $$f(x) = x$$ 在 $$x = 0$$ 处的导数是 $$1$$——它是**全局可微的**，且导数是常函数 $$f'(x) = 1$$。但在 AD 的计算路径上，当输入恰好是 $$0$$ 时，程序走入了一个分支，该分支内部的**局部**函数是 $$g(x) = 0$$，其导数是 $$0$$。

**核心矛盾**：$$x = 0$$ 是一个**零测集**（单点集，勒贝格测度为零），但在这个点上，程序的行为（在语法层面）选择了返回 $$0$$ 的分支。虽然返回的值 $$0$$ 恰好等于正确的输出值 $$x\vert _{x=0} = 0$$（输出值碰巧正确），但切线传播却暴露了语法结构的"真相"——AD 追踪的是这个**特定执行路径**上的链式法则，而不是数学函数的解析导数。

### 7.2 切线传播的"短路"问题

我们可以将切线传播视为一个**信息流**问题。初始切线 $$1$$ 从输入传播到输出。传播路径由实际执行的控制流决定：

- 在 $$x < 0$$ 和 $$x > 0$$ 时：切线 $$1$$ 沿着 `x` 的数据流路径，经过投影 $$\pi_2\langle x, 1\rangle = 1$$，最终输出 $$1$$。
- 在 $$x = 0$$ 时：切线 $$1$$ 进入了"死胡同"——执行路径经过 `0` 这个常数，切线被重置为 $$0$$（因为常数的导数为 $$0$$）。

**问题不是 $$0$$ 分支返回了错误的值（它返回 $$0$$，恰好等于 $$x\vert _{x=0}$$），而是切线传播路径被"不当截断"。** 数学上，在 $$x = 0$$ 邻域内，函数 $$f(x) = x$$ 的导数是 $$1$$，但这个信息无法通过常数 $$0$$ 的分支传播回来。

### 7.3 形式化诊断

令 $$M_1 \equiv 0$$（内层 then 分支），$$M_2 \equiv x$$（内层 else 分支），$$M_3 \equiv x$$（外层 else 分支）。则：

$$
\mathbf{sillyId}(x) = \begin{cases}
M_1, & x = 0 \\
M_2, & x < 0 \\
M_3, & x > 0
\end{cases}
$$

在 $$x = 0$$ 的任意邻域内（无论多小），都存在 $$x < 0$$ 和 $$x > 0$$ 的点，而这些点上的程序走的是 $$M_2$$ 或 $$M_3$$ 分支。这两个分支的**局部导数**都是 $$1$$。因此，数学导数由两侧的局部导数共同决定：

$$
f'(0) = \lim_{h \to 0} \frac{f(0+h) - f(0)}{h} = \lim_{h \to 0} \frac{h - 0}{h} = 1
$$

但 AD 在 $$x = 0$$ 处只看到了 $$M_1$$ 分支——它给出导数 $$0$$。**AD 无法"看到"邻域中其他分支的行为**，因为它是一个**逐点计算**的算法——对于每个给定的输入，它沿着一条确定的执行路径计算。

这揭示了 AD 的一个根本性限制：

> **前向 AD 的可靠性依赖于：在可微点处的邻域中，执行路径是稳定的（不随输入的微小扰动而改变）。** 当可微点恰好位于分支边界上时，任意小的扰动都会改变执行路径，此时 AD 的逐点计算策略与数学导数的局部线性逼近定义之间产生了不匹配。

---

## 八、实际影响：神经网络中的不可靠性 (Practical Impact: Unsoundness in Neural Networks)

### 8.1 `ReLU(x) - ReLU(-x)` = `id` 的构造

上述反例并非人为造作。考虑标准 ReLU 函数：

$$
\mathrm{ReLU}(x) = \max(0, x) = \begin{cases}
0, & x \leq 0 \\
x, & x > 0
\end{cases}
$$

用 PCF 表示：

$$
\mathbf{relu} \equiv \lambda f(x).\, \mathbf{if}(x \leq 0; 0, x)
$$

考虑以下程序：

$$
M \equiv \lambda f(x).\, -\langle \mathbf{relu}\,x, \mathbf{relu}\,(-x) \rangle
$$

即 $$M(x) = \mathrm{ReLU}(x) - \mathrm{ReLU}(-x)$$。

**这个函数的数学语义是什么？**

分情况讨论：

**Case 1: $$x \geq 0$$**

- $$\mathrm{ReLU}(x) = x$$（因为 $$x \geq 0$$，走 else 分支）
- $$\mathrm{ReLU}(-x) = 0$$（因为 $$-x \leq 0$$，走 then 分支）
- $$M(x) = x - 0 = x$$

**Case 2: $$x < 0$$**

- $$\mathrm{ReLU}(x) = 0$$（因为 $$x < 0$$，走 then 分支）
- $$\mathrm{ReLU}(-x) = -x$$（因为 $$-x > 0$$，走 else 分支）
- $$M(x) = 0 - (-x) = x$$

**结论**：对所有 $$x \in \mathbb{R}$$，$$M(x) = x$$。即：

$$
\boxed{\;\llbracket \mathrm{ReLU}(x) - \mathrm{ReLU}(-x) \rrbracket = \mathbf{id}\;}
$$

恒等函数处处可微，且 $$\partial_1 \llbracket M \rrbracket(x) = 1$$。

### 8.2 AD 在 `x = 0` 处的行为

现在对 $$M$$ 做前向 AD，追踪 $$x = 0$$ 处的行为：

**$$\mathrm{ReLU}(x)$$ 的 AD 变换**（回顾第 7 章例）：

$$
\mathcal{D}\!\vec{\,}_1(\mathbf{relu})(x) \sim \begin{cases}
0, & x \leq 0 \\
1, & x > 0
\end{cases}
$$

**$$\mathrm{ReLU}(-x)$$ 的 AD 变换**：

先对 $$-x$$ 做 AD：
$$
\mathcal{D}\!\vec{\,}(-)\,\mathcal{D}\!\vec{\,}(x) = \langle -x, -1 \rangle
$$

所以 $$\mathcal{D}\!\vec{\,}_1(\mathbf{relu}(-x))$$ 由 ReLU 的条件基于 $$-x$$：

$$
\mathcal{D}\!\vec{\,}_1(\mathbf{relu}(-x))(x) \sim \begin{cases}
0, & -x \leq 0 \;(x \geq 0) \\
-1, & -x > 0 \;(x < 0)
\end{cases}
$$

因为当 $$-x > 0$$（即 $$x < 0$$）时，进入 else 分支，切线 $$-1$$ 被传播。

**$$M(x) = \mathrm{ReLU}(x) - \mathrm{ReLU}(-x)$$ 的 AD 变换**（用减法为基本函数，$$\partial_1(-)(a,b) = 1$$, $$\partial_2(-)(a,b) = -1$$）：

$$
\begin{aligned}
\mathcal{D}\!\vec{\,}_1(M)(x) &\sim \mathcal{D}\!\vec{\,}_1(\mathbf{relu})(x) - \mathcal{D}\!\vec{\,}_1(\mathbf{relu}(-x))(x) \\[4pt]
&\sim \begin{cases}
0 - 0 = 0, & x = 0 \quad (\text{两个 ReLU 都在 then 分支}) \\
1 - 0 = 1, & x > 0 \\
0 - (-1) = 1, & x < 0
\end{cases}
\end{aligned}
$$

**在 $$x = 0$$ 处**：两个 ReLU 都进入 then 分支（返回常数 $$0$$），各自的导数都是 $$0$$，因此差的导数是 $$0 - 0 = 0$$。

但数学上，$$\partial_1(x)(0) = 1$$。**AD 再次给出了错误的答案。**

### 8.3 为什么这在实践中很重要

**`ReLU(x) - ReLU(-x)` 这种模式在真实的神经网络中完全可以出现**，尽管可能不是以这种直白的形式。例如：

1. **残差连接中的恒等映射**：残差网络 (ResNets) 的核心是 $$x + F(x)$$ 形式的跳跃连接。当 $$F(x)$$ 由多个 ReLU 层组成时，在某些参数配置下，$$F(x)$$ 可以退化为恒等函数的不同表示，其中就包括了类似 `ReLU(x) - ReLU(-x)` 的构造。

2. **对极操作**：考虑一个神经元的两个互补输入 $$x$$ 和 $$-x$$，分别经过 ReLU 激活后相减。这是一个自然出现的计算模式。

3. **梯度检查 (Gradient Checking)** 中的假阳性：在使用有限差分验证 AD 实现时，如果梯度检查碰巧命中了这样的边界点（概率为零，但在确定性测试中可能出现），就会出现令人困惑的不匹配。

4. **自定义激活函数**：当研究人员设计新的激活函数时，可能无意中引入了类似 `sillyId` 的模式——函数在数学上可微且简单，但其程序表示却是通过条件分支实现的，导致 AD 在某些点出错。

### 8.4 失败点集具有零测度

尽管上述反例令人担忧，但有一个重要的缓解因素：

> **AD 失败的点集具有勒贝格测度为零 (Lebesgue measure zero)。**

在 `sillyId` 中，失败点仅有一个（$$x = 0$$）。在 `ReLU(x) - ReLU(-x)` 中，失败点也仅有一个（$$x = 0$$）。更一般地，对于任意具有 $$k$$ 个条件分支的程序，失败点至多出现在有限个超平面（每个条件定义了一个超平面 $$P(\vec{x}) = 0$$）的交集上。这些集合的维数严格小于 $$n$$（输入空间的维数），因此勒贝格测度为零。

在实践中，这意味着：
- **随机梯度下降几乎不会碰到这些点**：从连续分布中采样的参数，恰好落在一个零测集上的概率为零。
- **有限精度算术可能扩大失败集**：由于浮点运算的舍入误差，实际上可能在一个小邻域内碰到"分支边界"的近似点，但梯度下降通常在子梯度方向上仍然有效。

然而，这并不意味着问题可以忽略。在以下场景中，它可能造成严重后果：
- **确定性测试和验证**中，测试用例可能正好选在边界点上
- **形式化验证**中，需要证明 AD 变换对**所有**输入的正确性，此时零测集上的失败仍然是失败
- **安全关键系统**中，即使是零概率的故障也需要被理解和处理

---

## 九、向稳定点理论过渡 (Towards Stable Points)

### 9.1 失败的根源总结

`sil lyId` 反例揭示了前向 AD 不可靠性的根本原因：

> **在分支边界处，程序执行的那条特定路径可能"短路"了切线传播，使得 AD 计算的导数与数学导数不同。尽管数学函数是整体的、可微的，AD 只能看到执行路径的"局部视角"。**

具体来说，需要同时满足三个条件才会导致失败：
1. 输入点位于分支边界上（$$P(\vec{x}) = 0$$）
2. 该点上程序执行的路径在边界两侧有不同的局部导数
3. 执行的路径上的局部导数与数学导数不匹配

### 9.2 为什么"简单程序"免疫于这个问题？

简单程序不含条件分支，因此程序的执行路径不受输入影响——对所有输入，执行的语法结构是相同的（模具体的值）。在这种情况下：
- 程序等价于一个直线程序
- 直线程序中，AD 计算的就是数学链式法则
- 处处正确

条件分支的引入打破了这种免疫性，因为它允许程序在不同的输入下走不同的路径，从而可能使某条路径上的局部切线传播"误入歧途"。

### 9.3 稳定点：下一章的预告

Mazza 的解决方案是引入**稳定点 (stable points)** 的概念。直觉如下：

> 一个输入点 $$\vec{r}$$ 是程序 $$M$$ 的**稳定点**，当且仅当存在一个开邻域，在该邻域内，程序的**所有**分支决策保持不变——即执行路径是局部恒定的。

在稳定点上：
1. 存在一个开邻域，其中程序的行为等同于一个直线程序
2. 在该邻域内，AD 变换正确（因为直线程序上 AD 处处正确）
3. 因此 $$\llbracket \mathcal{D}\!\vec{\,}_i(M) \rrbracket = \partial_i \llbracket M \rrbracket$$ 在稳定点上成立

**非稳定点**正好是那些位于分支边界上的点——输入的任何微小扰动都可能改变分支决策。在 `sillyId` 中，$$x = 0$$ 是一个非稳定点。

关键结论是：**稳定点构成一个开稠密集 (open dense set)**，其补集（非稳定点）的勒贝格测度为零。因此，AD 在"几乎所有"可微点上是可靠的——这与 Joss 定理的精神一致。

第 9 章将借助**逼近关系 (approximation relation)** 和**迹 (traces)** 的工具，形式化地建立稳定点理论，并证明 AD 在所有稳定点上的可靠性定理。

---

## 十、核心 Takeaway 与延伸阅读 (Takeaways)

### 核心 Takeaway

1. **基本假设是地基**：对每个基本函数 $$f$$，其语法偏导数 $$\partial_i f$$ 的指称必须等于其数学偏导数 $$\partial_i \llbracket f \rrbracket$$。没有这个假设，整个 AD 大厦将建立在沙子上。

2. **简单程序上 AD 完全可靠**：不含 `if` 和递归的程序等价于可完全归约到直线程序的程序。直线程序上的 AD 证明确保了处处正确的导数。

3. **一般程序上 AD 可能不可靠**：`sillyId` 反例展示了一个恒等函数的 AD 变换在 $$x = 0$$ 处给出导数 $$0$$，而真正的导数是 $$1$$。根本原因在于切线传播沿特定执行路径进行，但该路径上的局部行为与全局数学行为不一致。

4. **`ReLU(x) - ReLU(-x)` 是真实存在的隐患**：这个恒等式在参数化网络中完全可以自然出现。AD 在 $$x = 0$$ 处对该表达式的求导结果是错误。

5. **失败点的测度为零**：在几乎所有实际可微的输入点上，AD 仍然是正确的。但在需要确定性保证的场景（形式化验证、安全关键系统）中，不可靠性是一个需要正视的问题。

6. **稳定点是解决方案**：下一章将形式化"稳定点"的概念——在其邻域内执行路径不变的输入点——并证明 AD 在稳定点上可靠。由于稳定点构成开稠密集，这给出了"几乎处处可靠"的精确刻画。

### 延伸阅读

1. **Mazza, D., Pagani, M., and Tasson, C. (2023).** "An Introduction to Differentiable Programming." FoPSS 2023 Lecture Notes. —— 本章所基于的原始课程材料。

2. **Abadi, M., and Plotkin, G. D. (2020).** "A Simple Differentiable Programming Language." *Proceedings of the ACM on Programming Languages*, 4(POPL), Article 38. —— 提出了一种带可微语义的简单编程语言，包含了对 AD 正确性和不可靠性的深入讨论。

3. **Lee, W., Yu, H., Rival, X., and Yang, H. (2020).** "On Correctness of Automatic Differentiation for Non-Differentiable Functions." *NeurIPS 2020*. —— 形式化地分析了 AD 在不可微函数上的行为，包括本章讨论的边界问题。

4. **Huot, M., Staton, S., and Vakar, M. (2020).** "Correctness of Automatic Differentiation via Diffeologies and Categorical Gluing." *FSCD 2020*. —— 使用范畴论和微分几何方法（diffeologies）来证明 AD 的正确性，提供了一个比本章更高的抽象视角。

5. **Joss, J. (1976).** "On the Correctness of Forward Mode AD." —— 本章所引用的 Joss 定理的原始论文，建立了 AD 变换"几乎处处正确"的经典结果。

---

## 十一、练习与思考 (Exercises)

### T/F 判断题

1. 简单程序可靠性定理断言：对于所有不含 `if` 和递归的 PCF 程序，前向 AD 变换在所有可微点上给出正确的导数。 （ ）

2. `sillyId` 是一个不可微的程序，因此 AD 在 $$x = 0$$ 处的失败是预期的——不可微点上谈不上"正确"的导数。 （ ）

3. 如果 $$x = 0$$ 时两个分支的导数 $$h_1'(0)$$ 和 $$h_2'(0)$$ 相等，则 AD 在 $$x = 0$$ 处的计算结果必然正确。 （ ）

4. AD 在 `ReLU(x) - ReLU(-x)` 上的失败证明了 ReLU 是一个"有缺陷的"激活函数。 （ ）

5. AD 失败的点集具有勒贝格测度为零，因此在实际训练中可以完全忽略这个问题。 （ ）

### 计算与推导

1. **手动追踪 `sillyId`**：对以下输入值，手动执行 `sillyId` 的完整归约序列，并验证 AD 变换给出的导数：
   - (a) $$x = -3$$
   - (b) $$x = 0$$
   - (c) $$x = 5$$
   对每个情况，比较 AD 给出的导数与数学导数 $$\partial_1(x)(x) = 1$$。

2. **构造你自己的反例**：设计一个 PCF 程序 $$M$$，使得 $$\llbracket M \rrbracket = x^2$$（处处可微），但 $$\mathcal{D}\!\vec{\,}_1(M)$$ 在 $$x = 0$$ 处给出错误导数。提示：使用嵌套条件分支，使得在 $$x = 0$$ 处走入返回常数 $$0$$ 的分支，但在其他点返回 $$x^2$$。

3. **数学验证 `ReLU(x) - ReLU(-x)`**：
   - (a) 证明对所有 $$x \in \mathbb{R}$$，$$\mathrm{ReLU}(x) - \mathrm{ReLU}(-x) = x$$。
   - (b) 计算 $$\mathrm{ReLU}(x) - \mathrm{ReLU}(-x)$$ 在 $$x = 0$$ 处的数学导数。
   - (c) 仿照 8.2 节的推导，手动追踪前向 AD 在 $$x = 0$$ 处的计算，验证得到的是 $$0$$ 而非 $$1$$。

4. **导数不匹配的分支分析**：对于程序
   ```
   f(x) = if(x <= 0; x², x)
   ```
   - (a) $$f$$ 在哪些点上不可微？为什么？
   - (b) 在 $$x = 0$$ 处，AD 会给出什么结果？
   - (c) 这个结果与数学情况是否一致？（提示：$$f$$ 在 $$x = 0$$ 处可微吗？）

5. **验证失败集的零测性**：考虑具有 $$k$$ 个条件分支的程序。证明不可靠点集包含在至多 $$k$$ 个超平面的并集中（因此勒贝格测度为零）。给出严格的论证。

6. **（挑战）分支边界的奇点阶数**：假设每个条件比较是线性的（$$P \equiv a_1 x_1 + \cdots + a_n x_n + b$$）。证明每个分支边界是 $$\mathbb{R}^n$$ 中的一个超平面（codimension-1 子流形）。两个分支边界通常相交于一个 codimension-2 子集。推广：$$k$$ 个分支边界的"一般"交集是 codimension-$$k$$ 的。

7. **（探索）逻辑关系证明**：尝试对"AD 在简单程序上可靠"做一个基于逻辑关系的证明。具体步骤：
   - 为每个类型 $$A$$ 定义一个关系 $$R_A \subseteq \llbracket A \rrbracket \times \llbracket \mathcal{D}\!\vec{\,}(A) \rrbracket$$
   - 对基类型 $$R$$：$$(a, (b, \dot{b})) \in R_R$$ 当且仅当 $$a = b$$ 且 $$\dot{b} = \partial_i a$$（对某个固定的 $$i$$）
   - 对函数类型 $$A \to B$$：使用标准的逻辑关系条件
   - 证明基本引理：如果 $$\Gamma \vdash M : A$$，则 $$(\llbracket M \rrbracket, \llbracket \mathcal{D}\!\vec{\,}(M) \rrbracket) \in R_A$$
   - 推导可靠性

---
<!-- chapter-nav -->
<div style="display:flex; justify-content:space-between; align-items:center; padding:1em 0;">
  <div><a href="ch07_PCF与实数语义.md">&#8592; 第7章 PCF与实数语义</a></div>
  <div><a href="index.md">&#8593; 目录</a></div>
  <div><a href="ch09_稳定点与拟簇理论.md">第9章 稳定点与拟簇理论 &#8594;</a></div>
</div>
