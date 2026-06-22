# 第13章: 内部AD与开放挑战 (Internal AD and Open Challenges)

> 原课程: An Introduction to Differentiable Programming, FoPSS 2023
> 主讲: Damiano Mazza (CNRS, LIPN, Universite Sorbonne Paris Nord)

---

## 一、本章概要 (Overview)

本课程的前十二章系统性地建立了可微编程 (Differentiable Programming) 的理论大厦: 从导数和梯度的数学基础开始, 经过对偶数与前向模式 AD、任意控制流的 AD 变换、PCF 语言的形式语义, 再到 AD 的可靠性与不可靠性定理、拟簇 (quasivariety) 的代数刻画, 最后抵达反向模式 AD 及其线性否定 (linear negation) 语义。

然而, 这并不是故事的终点。本章作为全书的最后一章, 将目光投向可微编程理论的前沿——那些**尚未完全解决的问题**和**正在活跃发展的研究方向**。本章围绕 Mazza 在 FoPSS 2023 课程末尾提出的四个核心挑战与问题展开:

1. **内部 AD 的挑战 (The Challenge of Internal AD)** : 能否将微分作为编程语言的**原生构造 (primitive)** , 而非程序变换 (transformation)? 这个问题触及了可微编程的最深层——它要求目标语言与源语言合一, 而 if-then-else 的存在使得内部 AD 破坏了**指称语义的指称透明性 (referential transparency)**。

2. **组合性的价值问题 (The Benefit of Compositionality)** : 从 $$\mathbb{R}^n \to \mathbb{R}$$ 到其对偶空间有两种路径: 高阶的组合性反向传播 (compositional backprop) 和一阶的迹反向传播 (backprop on traces)。是否存在着前者显著优于后者的神经网络架构? 当前的实现 (PyTorch, JAX, TensorFlow) 并未给出答案。

3. **几乎处处正确性的局限 (Limitations of Almost-Everywhere Correctness)** : AD 失效的输入集合具有勒贝格测度零——但这并不令人安心, 因为**可表示的实数** (representable reals) 也只有测度零(事实上是有限的!)。在 PCF$$_{+, \times}$$ 中, 失效集可以表示为可数个代数超曲面 (algebraic hypersurfaces) 的并: $$\text{Fail} \subseteq \bigcup_{i<\omega} P_i^{-1}(0)$$, 其中 $$P_i$$ 是多项式。能否**自动推断** Fail 的上界? 这是一个开放问题。

4. **微分 λ-演算中的 AD (AD in the Differential λ-Calculus)** : 微分 λ-演算 (Ehrhard 与 Regnier) 提供了导数的一种深度语义: 类型 = 拓扑 R-向量空间, 程序 = 光滑函数, 导数 = 类型为 $$A \to (A \multimap B)$$ 的光滑函数。但在这种语义中,"实数"类型具有**不可数基** (uncountable basis), 导致高层类型上的微分行为与直观大相径庭。直到最近, Ehrhard 的**相干微分 (coherent differentiation)** 才填补了"微分 PCF"这一空白。

本章的数学深度高于前面各章, 因为这些问题本身处于可微编程理论与范畴逻辑、实代数几何、证明论的交汇地带。阅读本章时, 请着重理解每个开放问题的**精确陈述**和**为什么它困难**, 而非追求对所有技术细节的完全掌握。

---

## 二、内部AD的挑战 (The Challenge of Internal AD)

### 2.1 外部AD vs. 内部AD: 一个根本性的概念区分

在此之前的所有章节中, 我们将自动微分 (AD) 视为一种**程序变换 (program transformation)** ——更具体地说, 一种**源到源变换 (source-to-source transformation)**。给定一个程序 $$M$$, AD 变换 $$\overrightarrow{\mathcal{D}}_\Gamma$$ 产生一个新的程序 $$\overrightarrow{\mathcal{D}}_\Gamma M$$, 该程序同时计算原函数的值和导数。

这种"外部"视角的 AD 有以下特征:
- AD 变换是一个**元操作 (meta-operation)** , 定义在程序的**语法**之上
- 变换规则由程序的**句法结构** (syntactic structure) 决定
- 变换是**同态的 (homomorphic)** : 它对类型和项结构的每个构造子都有对应的规则
- 源语言和目标语言可以是**不同的** (例如, 源语言是 PCF, 目标语言是 PCF 加上对偶数操作)

**内部 AD (Internal AD)** 则提出了一种根本不同的视角。借鉴 Pearlmutter 与 Siskind (2008)、Abadi 与 Plotkin (2020) 以及微分 λ-演算的思想, 内部 AD 将微分视为编程语言的一个**原生构造 (native construct)** ——就像函数应用 `M N` 或 λ-抽象 `λx.M` 一样, 微分算子 $$\overrightarrow{\mathcal{D}}_\Gamma M$$ 是语法的一部分:

$$
M, N \quad ::= \quad x \;\;\vert \;\; \lambda x.\,M \;\;\vert \;\; M\,N \;\;\vert \;\; \cdots \;\;\vert \;\; \overrightarrow{\mathcal{D}}_\Gamma M
$$

### 2.2 内部AD的类型规则

内部 AD 的核心是一条**单一的类型规则** (single typing rule), 而非一组分散的变换规则:

$$
\frac{x_1 : C_1, \ldots, x_n : C_n \vdash M : A}
     {x_1 : \overrightarrow{\mathcal{D}}_\Gamma(C_1), \ldots, x_n : \overrightarrow{\mathcal{D}}_\Gamma(C_n) \vdash \overrightarrow{\mathcal{D}}_\Gamma M : \overrightarrow{\mathcal{D}}_\Gamma(A)}
$$

这条规则的含义如下:
- **前提 (premise)** : 在原类型上下文 $$\Gamma = \{x_1: C_1, \ldots, x_n: C_n\}$$ 中, 程序 $$M$$ 具有类型 $$A$$
- **结论 (conclusion)** : 在对偶化的类型上下文 $$\overrightarrow{\mathcal{D}}_\Gamma(\Gamma)$$ 中, $$\overrightarrow{\mathcal{D}}_\Gamma M$$ 具有对偶化的类型 $$\overrightarrow{\mathcal{D}}_\Gamma(A)$$
- $$\overrightarrow{\mathcal{D}}_\Gamma$$ 作用在类型上的定义为:

$$
\begin{aligned}
\overrightarrow{\mathcal{D}}_\Gamma(R) &= R \times R && \text{(实数类型的对偶: 原值 × 导数值)} \\
\overrightarrow{\mathcal{D}}_\Gamma(A \times B) &= \overrightarrow{\mathcal{D}}_\Gamma(A) \times \overrightarrow{\mathcal{D}}_\Gamma(B) && \text{(积类型的递归对偶)} \\
\overrightarrow{\mathcal{D}}_\Gamma(A \to B) &= \overrightarrow{\mathcal{D}}_\Gamma(A) \to \overrightarrow{\mathcal{D}}_\Gamma(B) && \text{(函数类型的结构保持)}
\end{aligned}
$$

**关键洞察**: 在外部 AD 中, 我们对类型也有一个变换 $$\overrightarrow{\mathcal{D}}_\Gamma(-)$$, 但它发生在**元层面**——它是我们定义的, 而不是程序可以引用的。在内部 AD 中, $$\overrightarrow{\mathcal{D}}_\Gamma$$ 必须在**对象语言内部**被定义——也就是说, 存在一个类型层面的操作使得 `D(A)` 是程序可以直接书写和操作的类型。

### 2.3 朴素方案: 将变换规则转为归约规则

一个自然的想法是: 既然外部 AD 的变换规则已经完备, 我们能否直接将它们"抄"成语言的归约规则 (rewriting rules)?

例如, 对于常数和变量:

$$
\begin{aligned}
\overrightarrow{\mathcal{D}}_\Gamma(r) &\longrightarrow \langle r, 0 \rangle && \text{(常数的导数为零)} \\
\overrightarrow{\mathcal{D}}_\Gamma(x_i) &\longrightarrow \langle x_i, \mathbf{e}_i \rangle && \text{(变量映射到标准基向量)}
\end{aligned}
$$

对于基本函数的应用 (假设 $$f: \mathbb{R}^k \to \mathbb{R}$$):

$$
\overrightarrow{\mathcal{D}}_\Gamma(f\langle M_1, \ldots, M_k\rangle) \longrightarrow
\left\langle f\langle \pi_1 \overrightarrow{\mathcal{D}}_\Gamma M_1, \ldots, \pi_1 \overrightarrow{\mathcal{D}}_\Gamma M_k\rangle,
\; \sum_{j=1}^{k} \partial_j f(\pi_1 \overrightarrow{\mathcal{D}}_\Gamma M_1, \ldots) \cdot \pi_2 \overrightarrow{\mathcal{D}}_\Gamma M_j \right\rangle
$$

对于 λ-抽象:

$$
\overrightarrow{\mathcal{D}}_\Gamma(\lambda f(x).\, M) \longrightarrow
\lambda f\!\left(\langle x, x^*\rangle\right).\,
\overrightarrow{\mathcal{D}}_{\Gamma, f: A \to B, x: A}(M)
$$

对于条件分支:

$$
\overrightarrow{\mathcal{D}}_\Gamma(\mathbf{if}(P \leq 0; M, N)) \longrightarrow
\mathbf{if}(\pi_1\overrightarrow{\mathcal{D}}_\Gamma P \leq 0; \overrightarrow{\mathcal{D}}_\Gamma M, \overrightarrow{\mathcal{D}}_\Gamma N)
$$

### 2.4 致命问题: 目标语言必须等于源语言

上述朴素方案面临一个根本性的困难。在外部 AD 中, 变换后的程序 $$\overrightarrow{\mathcal{D}}_\Gamma M$$ 使用了一种**扩展的语言**: 它包含了对偶类型 (如 $$R \times R$$)、配对和投影操作、以及 $$\partial_j f$$ 等偏导数符号。这些都不是原始源语言的构造。

在内部 AD 中, 我们必须将 $$\overrightarrow{\mathcal{D}}_\Gamma M$$ 的目标语言设为**与源语言相同的语言**。具体来说:
- $$\overrightarrow{\mathcal{D}}_\Gamma$$ 的归约结果必须是一个**闭项 (closed term)** , 且属于源语言
- 这意味着偏导数 $$\partial_j f$$ 必须以某种方式在源语言中可表达
- 对于基本函数 $$f$$, 如果其偏导数 $$\partial_j f$$ 不是基本函数, 则无法表达

即使我们假设所有基本函数的偏导数也是基本函数 (这是一个合理的假设, 因为 $$\sin, \cos, \exp, +, \times$$ 的偏导数都可以表示为已有基本函数的组合), 更深层的问题在于:

> **内部 AD 要求 $$\overrightarrow{\mathcal{D}}_\Gamma$$ 的语义仅依赖于程序 $$M$$ 的指称 (denotation), 而非其语法形式。这是因为在内部 AD 中, $$\overrightarrow{\mathcal{D}}_\Gamma$$ 是一个语言原语——它的语义必须由指称语义给出, 而指称语义是组合性的 (compositional)。**

### 2.5 内部AD的不可靠性: if-then-else 的致命一击

Mazza 和 Pagani (POPL 2021) 证明了一个深刻的结果: **在 PCF (带 if-then-else 和实数) 中, 不存在一个组合性的、内部定义的 AD 算子, 使得它对于所有程序都既可靠 (sound) 又满足指称透明性 (referential transparency)。**

让我们详细展开这个论证。

**第一步: 两个指称相等的程序**

考虑以下两个 PCF 程序:

$$
\begin{aligned}
M_1 &\equiv \lambda x.\,x && \text{(恒等函数)} \\
M_2 &\equiv \lambda x.\,\mathbf{ReLU}(x) - \mathbf{ReLU}(-x) && \text{(ReLU的巧妙组合)}
\end{aligned}
$$

其中 ReLU 定义为:

$$
\mathbf{ReLU}(z) \equiv \mathbf{if}(z \leq 0; 0, z)
$$

**第二步: 证明 $$M_1$$ 和 $$M_2$$ 表示相同的函数**

我们需要证明对所有实数 $$x$$, $$\llbracket M_1 \rrbracket(x) = \llbracket M_2 \rrbracket(x)$$。

分两种情况:

**(情况 1)** $$x \geq 0$$:
$$
\begin{aligned}
\mathbf{ReLU}(x) &= \mathbf{if}(x \leq 0; 0, x) = x \quad (\text{因为 } x > 0 \text{ 或 } x = 0 \text{ 时第一个分支触发}) \\
\mathbf{ReLU}(-x) &= \mathbf{if}(-x \leq 0; 0, -x) = 0 \quad (\text{因为 } -x \leq 0 \text{ 成立}) \\
\therefore \mathbf{ReLU}(x) - \mathbf{ReLU}(-x) &= x - 0 = x
\end{aligned}
$$

这里需要注意: 当 $$x = 0$$ 时, $$\mathbf{ReLU}(0)$$ 中的条件 $$0 \leq 0$$ 成立, 因此进入第一个分支返回 $$0$$。但按照 ReLU 的标准数学定义, $$\max(0, 0) = 0$$, 与恒等函数 $$x$$ (当 $$x=0$$ 时也是 $$0$$) 一致。

**(情况 2)** $$x < 0$$:
$$
\begin{aligned}
\mathbf{ReLU}(x) &= \mathbf{if}(x \leq 0; 0, x) = 0 \quad (\text{因为 } x < 0 \text{ 成立}) \\
\mathbf{ReLU}(-x) &= \mathbf{if}(-x \leq 0; 0, -x) = -x \quad (\text{因为 } -x > 0 \text{, 第二个分支触发}) \\
\therefore \mathbf{ReLU}(x) - \mathbf{ReLU}(-x) &= 0 - (-x) = x
\end{aligned}
$$

综合两种情况, 对所有 $$x \in \mathbb{R}$$:

$$
\llbracket M_1 \rrbracket(x) = x = \mathbf{ReLU}(x) - \mathbf{ReLU}(-x) = \llbracket M_2 \rrbracket(x)
$$

因此在指称语义中: $$\llbracket M_1 \rrbracket = \llbracket M_2 \rrbracket$$。

**第三步: 内部 AD 作用于这两个程序得到什么?**

如果 $$\overrightarrow{\mathcal{D}}_\Gamma$$ 是内部 AD 算子 (类型为某种对偶类型变换), 那么由指称透明性, 我们必然要求:

$$
\llbracket \overrightarrow{\mathcal{D}}_\Gamma M_1 \rrbracket = \llbracket \overrightarrow{\mathcal{D}}_\Gamma M_2 \rrbracket
$$

但是, 让我们看看外部 AD 变换 (即 PCF 中 AD 变换的实际效果) 作用于 $$M_1$$ 和 $$M_2$$ 时分别产生什么。回顾 $$\overrightarrow{\mathcal{D}}_\Gamma$$ 在项上的作用:

对于 $$M_1 = \lambda f(x).\,x$$ (这里 $$f$$ 未使用, 为非递归抽象):

$$
\begin{aligned}
\overrightarrow{\mathcal{D}}_\Gamma(\lambda x.\,x) &= \lambda \langle x, x^*\rangle.\,\langle x, x^*\rangle
\end{aligned}
$$

因为 $$\overrightarrow{\mathcal{D}}_{\Gamma, x:R}(x) = \langle x, \mathbf{e}_1 \rangle = \langle x, x^* \rangle$$ (在单变量情况下, $$\mathbf{e}_1$$ 就是 $$x^*$$)。

这个变换后的函数的语义是:
$$
\llbracket \overrightarrow{\mathcal{D}}_\Gamma M_1 \rrbracket(\langle x, dx \rangle) = \langle x, dx \rangle
$$

即它返回原值 $$x$$ 和导数 $$dx$$ (恒等函数的导数为 $$1$$, 所以 $$dx \cdot 1 = dx$$)。

对于 $$M_2 = \lambda x.\,\mathbf{ReLU}(x) - \mathbf{ReLU}(-x)$$:

首先展开 ReLU:

$$
M_2 = \lambda x.\,\mathbf{if}(x \leq 0; 0, x) - \mathbf{if}(-x \leq 0; 0, -x)
$$

现在应用 AD 变换。回顾变换规则:
- $$\overrightarrow{\mathcal{D}}_\Gamma(\mathbf{if}(P \leq 0; A, B)) = \mathbf{if}(\pi_1 \overrightarrow{\mathcal{D}}_\Gamma P \leq 0; \overrightarrow{\mathcal{D}}_\Gamma A, \overrightarrow{\mathcal{D}}_\Gamma B)$$
- $$\overrightarrow{\mathcal{D}}_\Gamma(A - B) = \langle \pi_1 \overrightarrow{\mathcal{D}}_\Gamma A - \pi_1 \overrightarrow{\mathcal{D}}_\Gamma B, \; \pi_2 \overrightarrow{\mathcal{D}}_\Gamma A - \pi_2 \overrightarrow{\mathcal{D}}_\Gamma B \rangle$$

关键计算——在 $$x = 0$$ 处:

$$
\begin{aligned}
\overrightarrow{\mathcal{D}}_\Gamma(\mathbf{ReLU}(x))\big\vert _{x=0}
&= \mathbf{if}(0 \leq 0; \overrightarrow{\mathcal{D}}_\Gamma 0, \overrightarrow{\mathcal{D}}_\Gamma x) \\
&= \mathbf{if}(\text{true}; \langle 0, 0 \rangle, \langle x, 1 \rangle) \\
&= \langle 0, 0 \rangle
\end{aligned}
$$

$$
\begin{aligned}
\overrightarrow{\mathcal{D}}_\Gamma(\mathbf{ReLU}(-x))\big\vert _{x=0}
&= \mathbf{if}(-0 \leq 0; \overrightarrow{\mathcal{D}}_\Gamma 0, \overrightarrow{\mathcal{D}}_\Gamma (-x)) \\
&= \mathbf{if}(\text{true}; \langle 0, 0 \rangle, \langle -x, -1 \rangle) \\
&= \langle 0, 0 \rangle
\end{aligned}
$$

因此:
$$
\overrightarrow{\mathcal{D}}_\Gamma M_2\big\vert _{x=0} = \langle 0-0, 0-0 \rangle = \langle 0, 0 \rangle
$$

而对于 $$M_1$$:
$$
\overrightarrow{\mathcal{D}}_\Gamma M_1\big\vert _{x=0} = \langle 0, 1 \rangle
$$

**结论**: 在 $$x = 0$$ 处:

$$
\llbracket \overrightarrow{\mathcal{D}}_\Gamma M_1 \rrbracket(0) = \langle 0, 1 \rangle \neq \langle 0, 0 \rangle = \llbracket \overrightarrow{\mathcal{D}}_\Gamma M_2 \rrbracket(0)
$$

因此:

$$
\boxed{\llbracket \overrightarrow{\mathcal{D}}_\Gamma(\lambda x.\,x) \rrbracket \neq \llbracket \overrightarrow{\mathcal{D}}_\Gamma(\lambda x.\,\mathbf{ReLU}(x) - \mathbf{ReLU}(-x)) \rrbracket}
$$

尽管 $$\llbracket \lambda x.\,x \rrbracket = \llbracket \lambda x.\,\mathbf{ReLU}(x) - \mathbf{ReLU}(-x) \rrbracket$$!

### 2.6 不可靠性的深层分析

上述反例揭示了**可微编程中的一个根本张力**:

1. **指称语义是组合性的**: $$\llbracket M \rrbracket$$ 只依赖于 $$M$$ 中子项的指称。如果 $$M =_{\beta\eta} N$$, 那么 $$\llbracket M \rrbracket = \llbracket N \rrbracket$$。

2. **AD 变换是句法的**: $$\overrightarrow{\mathcal{D}}_\Gamma M$$ 依赖于 $$M$$ 的**具体语法结构**——特别是 if-then-else 的分支方式。两个语法不同但指称相等的程序可以产生不同的 AD 结果。

3. **内部 AD 要求 AD 是组合性的**: 如果 $$\overrightarrow{\mathcal{D}}_\Gamma$$ 是语言内的一个操作符, 那么它的指称语义 $$\llbracket \overrightarrow{\mathcal{D}}_\Gamma (-) \rrbracket$$ 必须是一个从 $$\llbracket A \rrbracket$$ 到 $$\llbracket \overrightarrow{\mathcal{D}}_\Gamma(A) \rrbracket$$ 的函数。但上面的反例证明了这样的函数**不存在**——因为同一个输入 ($$\llbracket M_1 \rrbracket = \llbracket M_2 \rrbracket$$) 需要映射到两个不同的输出。

用范畴论的语言来说: **$$\overrightarrow{\mathcal{D}}_\Gamma$$ 不能被提升 (lift) 为 Kleisli 范畴或任何指称模型上的函子 (functor)** , 因为在语法层面函子性 (functoriality) 就已经失效了。

### 2.7 为什么这很重要?

这个结果的重要性不仅限于理论。在实践层面:
- PyTorch 和 JAX 的 AD 都是**外部的** (作为程序变换实现)
- 如果我们要构建一个原生支持可微编程的语言 (如 Swift for TensorFlow 的愿景), 我们必须直面内部 AD 的不可靠性
- Mazza 和 Pagani 的结果表明, 只要语言包含 if-then-else (或任何非光滑构造), 纯粹的、组合性的内部 AD 就不可能既是可靠的又是指称透明的

**可能的出路**:
- 放弃完全的指称透明性: 允许 AD 的结果依赖于程序的语法 (即采用外部 AD 的视角, 接受"相同的数学函数可以由不同的程序表示, 而 AD 关心的是程序而非函数")
- 限制语言: 只允许光滑可微的构造 (这正是微分 λ-演算的路径)
- 使用效应系统 (effect systems) 或其他类型机制来追踪不可微点

---

## 三、组合性 vs. 一阶变换 (Compositionality vs. First-Order Transformation)

### 3.1 回顾: 从 $$\mathbb{R}^n \to \mathbb{R}$$ 到其对偶空间的两种路径

在第10-12章中, 我们详细讨论了反向模式 AD (反向传播) 的两种实现路径。本节从一个更高的视角重新审视这两种路径, 并探讨一个深刻的开放问题。

设 $$\mathcal{C}$$ 是所有从 $$\mathbb{R}^n$$ 到 $$\mathbb{R}$$ 的可计算函数的集合。我们关心如何为这些函数计算梯度。在高阶可微编程的框架下, 梯度计算对应于一个映射:

$$
\mathcal{C} \longrightarrow \mathcal{C}^*
$$

其中 $$\mathcal{C}^*$$ 是某种"对偶"函数空间——即接受原输入并返回 (原值, 反向传播器) 的函数空间。

存在两种根本上不同的路径来实现这个映射:

**路径1 (高阶路径, HO, 组合性的)**: 直接在原程序上应用组合性的反向传播变换:

$$
[\mathbb{R}^n \to \mathbb{R}] \xrightarrow{\;\;\text{组合性反向传播}\;\;} [\mathcal{D}(\mathbb{R})^n \to \mathcal{D}(\mathbb{R})]
$$

这里, $$\mathcal{D}(\mathbb{R}) = \mathbb{R} \times (\mathbb{R} \multimap \mathbb{R})$$ 是实数的"对偶类型"——它不仅包含原值, 还包含一个**线性的反向传播器** (cotangent 累加器)。这个变换是**组合性**的: 复合函数的梯度由子函数的梯度组合而成, 且保持了程序的高阶结构 (包括 λ-抽象和函数作为一等公民)。

**路径2 (一阶路径, FO, 非组合性的)**: 先执行程序获得迹 (trace), 然后在迹上执行反向传播:

$$
[\mathbb{R}^n \to \mathbb{R}] \xrightarrow{\;\;\text{执行}\;\;} [\mathbb{R}^n \to \mathbb{R}]_{\text{直线}} \xrightarrow{\;\;\text{反向传播}\;\;} [\mathbb{R}^{n+1} \to \mathbb{R}^{1+n}]_{\text{直线}} \xrightarrow{\;\;\text{执行}\;\;} [\mathcal{D}(\mathbb{R})^n \to \mathcal{D}(\mathbb{R})]
$$

这里, 中间步骤 (反向传播) 作用在**直线程序** (straight-line programs) 上——即那些没有 λ-抽象、只有基本操作序列的程序。这种方法**丧失了组合性**: 你获得的是一个"扁平的"迹的梯度, 而非程序的梯度。

### 3.2 交换图

这两种路径可以通过以下交换图来精确刻画:

$$
\begin{CD}
[\mathbb{R}^n \to \mathbb{R}]_{\text{arbitrary}} @>{\text{HO backprop}}>{\text{组合性}}> [\mathcal{D}(\mathbb{R})^n \to \mathcal{D}(\mathbb{R})] \\
@V{\text{exec}}VV @AA{\text{exec}}A \\
[\mathbb{R}^n \to \mathbb{R}]_{\text{straight-line}} @>{\text{FO backprop}}>{\text{非组合性}}> [\mathbb{R}^{n+1} \to \mathbb{R}^{1+n}]_{\text{straight-line}}
\end{CD}
$$

**图的解读**:
- **顶部水平箭头**: 组合性反向传播——直接在高阶程序上操作, 保持程序的模块结构
- **底部水平箭头**: 一阶反向传播——在直线程序迹上操作, 失去了程序结构
- **左侧垂直箭头**: 程序执行——将任意程序具体化为给定输入上的直线迹
- **右侧垂直箭头**: 执行对偶程序——将对偶程序应用于具体输入

**关键问题**: 这个图**交换 (commute)** 吗? 即, 对任意程序和任意输入, 两条路径是否产生相同的结果?

答案: 在几乎所有输入上**几乎处处交换** (commutes almost everywhere)。具体来说, 在 PCF$$_{+, \times}$$ 中, 两条路径在同一输入上产生相同的结果, 只要该输入不在某个测度零的集合中。这是第8章和第9章中可靠性定理的一个推论。

### 3.3 高阶路径的优势: 一个具体例子

虽然两条路径在数学上几乎处处等价, 但在实际使用中可能有显著差异。考虑一个接受函数作为参数的高阶程序:

$$
\text{M} \equiv \lambda g^{R \to R}.\,\lambda x^R.\,g(g(x))
$$

即 $$\text{M} = \lambda g.\,\lambda x.\,g(g(x))$$。在神经网络中, 这种模式出现于**共享权重的层** (weight-tied layers) 和 **递归结构** (recurrent structures)。

对于这个程序, **路径1 (HO)** 可以给出一个**结构化的导数**:

$$
\overrightarrow{\mathcal{D}}(\lambda g.\,\lambda x.\,g(g(x))) = \lambda \langle g, g^*\rangle.\,\lambda \langle x, x^*\rangle.\,\langle g(g(x)), \lambda a.\,g^*(g(x), x^* \cdot g'(g(x)) \cdot a + g^*(x, a)) \rangle
$$

这里, 反向传播器 $$g^*$$ 被复用了——它在梯度计算中出现了两次, 对应 $$g$$ 在函数体中的两次出现。

**路径2 (FO)** 则需要:
1. 对于每个具体的 $$g$$ 和 $$x$$, 执行程序获得迹
2. 在迹上进行反向传播
3. 梯度计算不能复用 $$g$$ 的梯度信息 (因为迹已经"摊平"了程序结构)

对于**深度学习**中的标准前馈网络, 这两种路径在时间复杂度上没有本质差异 (都是 $$\mathcal{O}(\text{程序大小})$$)。但问题在于: **是否存在这样的神经网络架构, 其中组合性路径显著优于一阶路径?**

### 3.4 开放问题: 组合性是否带来实质性的优势?

Mazza 提出的开放问题是:

> **是否存在 (实际的或理论上的) 神经网络架构, 其中高阶 (组合性) 的反向传播相比于基于迹的反向传播在一阶路径上具有显著的优越性 (更快、更方便、或者能够表达一阶路径无法表达的结构)?**

**为什么这个问题重要?**

1. **实践层面**: PyTorch, JAX, TensorFlow 都使用**基于迹的**反向传播 (路径2)。如果路径1 在某些重要架构上有显著优势, 那么当前的实现可能错过了关键的优化机会。

2. **理论层面**: 如果路径1 和路径2 在所有实际相关的程序中表现相同, 那么组合性 (至少对于深度学习而言) 是一个理论上的优雅性质, 而非实际必需的特性。

3. **语言设计层面**: 如果我们想要设计"原生可微"的编程语言, 是否值得付出内部 AD 的巨大代价? 或者, 基于迹的外部 AD 已经足够?

**Pearlmutter 和 Siskind (2008)** 的一个重要洞见是: **反向传播本质上是高阶的**——即, 它不是一个将 $$\mathbb{R}^n \to \mathbb{R}$$ 类型函数映射到 $$\mathbb{R}^n \to \mathbb{R}^n$$ 类型的操作 (这是一阶的), 而是一个将 $$\mathbb{R}^n \to \mathbb{R}$$ 类型映射到 $$\mathbb{R}^n \to (\mathbb{R}^n \multimap \mathbb{R})$$ 类型的操作 (这是高阶的)。

当前的状态是: **我们尚不知道这个高阶性是否在实践中有实质性的价值**。这是一个活跃的研究问题。

---

## 四、几乎处处正确性的局限 (Limitations of Almost-Everywhere Correctness)

### 4.1 标准的"几乎处处"论证

AD 的可靠性定理 (第8章) 给出了一个经典的"几乎处处"保证: **AD 变换后的程序计算的导数, 在几乎所有输入上与真实导数一致**。用测度论的语言:

$$
\mu\left(\{x \in \mathbb{R}^n \mid \overrightarrow{\mathcal{D}}_\Gamma M \text{ 在 } x \text{ 处的导数} \neq J_M(x)\}\right) = 0
$$

其中 $$\mu$$ 是 $$\mathbb{R}^n$$ 上的勒贝格测度 (Lebesgue measure), $$J_M(x)$$ 是程序 $$M$$ 所表示的数学函数在 $$x$$ 处的雅可比矩阵。

这听起来很令人安心: AD 在测度零的集合之外总是正确的。在机器学习中, 由于参数被随机初始化, 碰到这个"坏集合"的概率也是零。

### 4.2 反论证: 可表示的实数也只有测度零

然而, Mazza 指出了一个尖锐的逻辑漏洞。考虑一下**计算机中实际可表示的实数**:

在有限精度的浮点运算中, 可表示的实数只有**有限多个** (例如, float64 只有 $$2^{64}$$ 个可能的值)。有限集的勒贝格测度是零:

$$
\mu(\{\text{可表示的实数}\}) = 0
$$

因此, 任何关于"测度零"的论证都是空洞的——在有限精度下, **所有**我们实际能遇到的输入都落在一个测度零的集合中! "坏集合有测度零"这个事实和"好集合有测度零"在有限精度下没有任何区别。

换言之: **"以概率1正确"不能区分 AD 和一个在所有可表示输入上都给出错误导数的恶意程序**。

### 4.3 PCF$$_{+, \times}$$ 中的精确刻画

当然, AD 并不是在所有输入上都给出错误导数。我们需要一个比"测度零"更精细的刻画。Mazza 和 Pagani (POPL 2021) 给出了 PCF$$_{+, \times}$$ (带有加法、乘法和基本光滑函数的 PCF) 中 AD 失效集的精确代数特征:

$$
\boxed{\text{Fail} \subseteq \bigcup_{i < \omega} P_i^{-1}(0)}
$$

其中:
- $$\{P_i\}_{i < \omega}$$ 是一族**可数个**多项式 (不一定互异)
- 每个 $$P_i$$ 是 $$\mathbb{R}^n$$ 上的多项式, 且不恒为零
- $$P_i^{-1}(0) = \{x \in \mathbb{R}^n \mid P_i(x) = 0\}$$ 是多项式 $$P_i$$ 的**零点集** (zero set)
- $$\bigcup_{i < \omega}$$ 表示可数并 (countable union)

**这意味着什么?** AD 的失效集被包含在可数个代数超曲面 (algebraic hypersurfaces) 的**可数并集**中。每一个 $$P_i^{-1}(0)$$ 是一个余维度为 1 的代数簇 (algebraic variety) ——即它是 $$\mathbb{R}^n$$ 的一个"薄"子集, 但其维数仍然可能比单独的"测度零集"大得多。

### 4.4 多项式 $$P_i$$ 的来源: if-then-else 的"尖端"

这些多项式 $$P_i$$ 从何而来? Mazza 的答案非常漂亮:

> **$$P_i$$ 来自程序中 if-then-else 语句的"尖端 (cusps)"。**

具体来说, 考虑程序中的每个条件分支:

$$
\mathbf{if}(P \leq 0; M, N)
$$

其中 $$P$$ 是某个实数表达式。条件 $$P = 0$$ 定义了**决策边界 (decision boundary)** ——输入空间中使程序的行为发生突变的超曲面。在 PCF$$_{+, \times}$$ 中:
- $$P$$ 是由基本函数 (加法、乘法、$$\sin$$、$$\cos$$ 等) 构造的表达式
- $$P = 0$$ 的解集是一个**解析簇** (analytic variety)
- 在 PCF$$_{+, \times}$$ 的经典情形 (仅有加法和乘法), $$P$$ 是一个多项式, $$P = 0$$ 是一个**代数超曲面**

程序的**不可微点**恰好出现在这些 if-then-else 的决策边界上 (以及边界之间的交点上)。因此:

$$
\text{Fail} = \bigcup_{\text{程序中的每个 if-then-else}} \{\text{该 if 的条件表达式的零点集}\}
$$

这解释了 $$P_i$$ 是多项式 (在 $$+, \times$$ 情形下) 且不恒为零 (否则 if-then-else 退化) 的原因。

### 4.5 一个具体的例子

考虑程序:

$$
M = \lambda x.\,\mathbf{if}(x^2 - 1 \leq 0; x^3, x)
$$

其中 $$x \in \mathbb{R}$$。AD 在以下点上可能出错:
- $$x^2 - 1 = 0 \implies x = \pm 1$$ (决策边界)
- $$x = 0$$ ($$x^3$$ 的导数为 $$3x^2$$, 在 $$x=0$$ 处为零, 虽然此处函数可微, 但 AD 的 if-then-else 处理可能引入不连续)

所以:
$$
P_1(x) = x^2 - 1, \quad \text{Fail} \subseteq P_1^{-1}(0) = \{-1, 1\}
$$

对于更复杂的程序, 有多个嵌套的 if-then-else 语句, 每个都贡献一个多项式 $$P_i$$。失效集被包含在这些多项式零点集的可数并集中。

### 4.6 开放问题: 能否自动推断 Fail 的上界?

Mazza 提出了一个自然的问题:

> **给定一个 PCF$$_{+, \times}$$ 程序 $$M$$, 能否自动推断 (automatically infer) $$\text{Fail}(M)$$ 的上界?**

具体来说:
- 给定 $$M$$ 的源代码, 能否**静态地**识别出所有可能导致 AD 失效的输入?
- 能否自动提取所有 $$P_i$$ 并计算它们的并集?
- 这个并集能否被**有效地**表示和检查?

这个问题的困难之处在于:
1. **条件表达式的复杂度**: 在带循环的程序中, 条件表达式可能涉及迭代计算, 其中的多项式可能具有极高的次数
2. **分析的可判定性**: 多项式零点集的计算涉及实代数几何 (real algebraic geometry), 而 $$\mathbb{R}$$ 上的量化消去 (quantifier elimination) 虽然是可判定的 (Tarski-Seidenberg 定理), 但其复杂度是**双重指数**的
3. **实际可行性**: 即使理论上可计算, 是否有实用的近似算法?

**当前进展**: 据我所知, 这个问题在 2025 年仍然开放。对于**直线程序** (无循环、无递归), 可以使用圆柱代数分解 (Cylindrical Algebraic Decomposition, CAD) 来计算失效集, 但复杂度极高。对于带循环的程序, 问题更加困难——因为循环可能产生任意次数的多项式。

---

## 五、微分λ演算中的AD (AD in the Differential λ-Calculus)

### 5.1 微分 λ-演算的基本设定

**微分 λ-演算 (Differential λ-Calculus)** 由 Thomas Ehrhard 和 Laurent Regnier 在 2000 年代初期提出, 其目标是为线性逻辑 (Linear Logic) 和 λ-演算提供一个"光滑"的语义模型, 其中每个程序都是无穷可微的 ($$C^\infty$$)。

微分 λ-演算的核心设定如下:

**(1) 类型 = 拓扑 R-向量空间**

在微分 λ-演算的解释中, 每个类型 $$A$$ 被解释为一个**拓扑 R-向量空间 (topological R-vector space)**:

$$
\llbracket A \rrbracket \in \mathbf{TVect}_{\mathbb{R}}
$$

这里的"拓扑"性是为了能够谈论极限和连续性, 而"R-向量空间"结构则是微分的先决条件。

**(2) 程序 A → B = 光滑函数**

类型为 $$A \to B$$ 的程序被解释为从 $$\llbracket A \rrbracket$$ 到 $$\llbracket B \rrbracket$$ 的**光滑 ($$C^\infty$$) 函数**:

$$
\llbracket A \to B \rrbracket = \mathcal{C}^\infty(\llbracket A \rrbracket, \llbracket B \rrbracket)
$$

这里的关键是: **所有程序都是光滑的**——程序中不存在 if-then-else 或任何非光滑构造。

**(3) 导数 = 光滑函数 A → (A ⊸ B)**

微分 λ-演算的核心创新是**微分算子 D** 的类型:

$$
D : (A \to B) \to (A \to (A \multimap B))
$$

其中:
- $$A \multimap B$$ 是**线性函数空间** (linear function space), 即从 $$A$$ 到 $$B$$ 的**线性映射**的集合
- $$D(f)$$ 接受一个点 $$x$$, 返回 $$f$$ 在 $$x$$ 处的**微分 (differential)** ——一个从 $$A$$ 到 $$B$$ 的线性映射
- 在线性逻辑的语言中, $$A \multimap B = \;!A \multimap B$$, 其中 $$!$$ 是指数模态词 (exponential modality)

### 5.2 基本类型的解释

微分 λ-演算对基本类型的解释与我们直观的理解截然不同:

$$
\begin{aligned}
\llbracket \mathbf{1} \rrbracket &= \mathbb{R} && \text{(单位类型 = 实数)} \\
\llbracket \mathbf{Bool} \rrbracket &= \mathbb{R}^2 && \text{(布尔类型 = 2维向量空间)} \\
\llbracket \mathbf{Real} \rrbracket &= \mathbb{R}^{\langle \text{不可数基} \rangle} && \text{(实数类型 = 具有不可数基的自由R-向量空间)}
\end{aligned}
$$

**为什么实数类型具有不可数基?**

在微分 λ-演算中, 标量乘法 $$a \cdot v$$ 使用的是 R-向量空间的标量乘法, 而非实数域上的乘法。因此,"实数"类型的居民是一个形式线性组合:

$$
\sum_{r \in \mathbb{R}} \alpha_r \cdot \mathbf{e}_r
$$

其中:
- $$\{\mathbf{e}_r\}_{r \in \mathbb{R}}$$ 是一组基向量, 每个实数 $$r$$ 对应一个基向量
- $$\alpha_r \in \mathbb{R}$$ 是标量系数
- 只有有限多个 $$\alpha_r$$ 非零 (因为是形式线性组合)

这意味着:
- **标量乘法和加法是向量空间操作**, 不是实数域操作
- 例如, $$0.5 \cdot 2 + 0.5 \cdot 4$$ 在微分 λ-演算中表示向量 $$0.5 \mathbf{e}_2 + 0.5 \mathbf{e}_4$$ (一个形式线性组合), 而**不是**实数 $$3$$
- 在标准实数算术中: $$0.5 \times 2 + 0.5 \times 4 = 3$$ (域运算)
- 在微分 λ-演算中: $$0.5 \cdot 2 + 0.5 \cdot 4 = 0.5\mathbf{e}_2 + 0.5\mathbf{e}_4 \neq \mathbf{e}_3$$ (向量空间运算)

这就是幻灯片中公式 $$0.5 \cdot 2 + 0.5 \cdot 4 = 3 \neq 0.5 \cdot 2 + 0.5 \cdot 4$$ 的含义——同一个表达式在两种不同的解释下产生不同的结果。

### 5.3 高层类型上的不同行为

微分 λ-演算中最令人惊讶的现象是: **同一程序在不同类型下的导数行为截然不同**。

考虑函数 $$f: \mathbb{R} \to \mathbb{R}$$ (标准数学意义上的)。分析表达式:

$$
M = \lambda x.\,f(f(x))
$$

**(情形 1) 在类型 $$\mathbf{Real} \to \mathbf{Real}$$ (具有不可数基) 中:**

$$
D(\lambda x^{\mathbf{Real}}.\,f(f\,x)) = \lambda x^{\mathbf{Real}}.\,\alpha(f\,x) + f'(f\,x) \cdot (\alpha\,x)
$$

其中 $$\alpha: \mathbf{Real} \to \mathbf{Real}$$ 是一个线性映射。这个公式反映了不可数基带来的复杂性: $$\alpha$$ 是"任意方向"的线性扰动, 而 $$f'(f\,x) \cdot (\alpha\,x)$$ 表示 $$f$$ 的微分在方向 $$\alpha\,x$$ 上的作用。

这个公式的推导基于链式法则在微分 λ-演算中的形式: $$D(g \circ f)(x) = Dg(f(x)) \circ Df(x)$$。当基础空间具有不可数基时, $$Df(x)$$ 被编码为一个线性映射 $$\alpha$$ 的结构操作。

**(情形 2) 在类型 $$\mathbf{Bool} \to \mathbf{Bool}$$ (即 $$\mathbb{R}^2 \to \mathbb{R}^2$$, 具有有限基) 中:**

$$
\overrightarrow{D}(\lambda x^{\mathbf{Bool}}.\,f(f\,x)) = \lambda X^{\mathbb{R}^2}.\,F(F\,X)
$$

其中 $$F: \mathbb{R}^2 \to \mathbb{R}^2$$ 是一个矩阵 (即 $$\mathbb{R}^2$$ 上的线性映射)。这里, 有限维度使得导数简化为标准的矩阵乘法——这就是我们在标准 AD 中看到的行为。

### 5.4 直觉解释: 为什么类型改变一切

这两个公式的对比揭示了微分 λ-演算的一个深层洞见:

> **导数的"复杂度"取决于基础类型的维数。在无限维空间中, 导数携带的信息远多于有限维空间中的雅可比矩阵。**

具体来说:
- $$\mathbf{Real}$$ (不可数基) 的"维度"是不可数无限的, 因此切线空间也是不可数无限维的。导数 $$Df(x): \mathbf{Real} \multimap \mathbf{Real}$$ 是一个不可数无限维空间之间的线性映射, 其信息量极其丰富。
- $$\mathbf{Bool}$$ ($$\mathbb{R}^2$$) 的维度是 2, 因此切线空间是 $$\mathbb{R}^2$$, 导数只是一个 $$2 \times 2$$ 矩阵。

这就是**类型驱动的微分** (type-driven differentiation): 同一程序在不同类型下的导数行为由类型的基础向量空间结构决定。

### 5.5 微分 PCF 的缺失与 Ehrhard 的相干微分

幻灯片中的一个重要历史注记是:

> **直到最近, 都不存在"微分 PCF" (differential PCF)!**

PCF 的问题在于它包含 if-then-else, 而 if-then-else 不是光滑的。微分 λ-演算只能处理光滑函数, 因此无法直接建模 PCF 的全部构造。

**Ehrhard 的相干微分 (Coherent Differentiation)** 解决了这个问题。其核心思想是:

1. **将非光滑函数分解为"光滑片段"**: 每个 PCF 可定义函数都可以被分解为一族在不相交的开集上光滑的函数
2. **在相干空间 (coherent spaces) 上定义微分**: 相干空间提供了处理"分段光滑"函数的框架
3. **微分在片段内部是标准的**, 在片段交界处需要额外的相容性条件 (相干性)

相干微分的完整技术细节超出了本章的范围 (它涉及 Coherent Banach Spaces、幂级数展开和线性逻辑的深层理论), 但关键要点是: Ehrhard 的工作为 PCF 提供了一个**完全组合性的微分语义**, 从而填补了可微编程理论的一个重要空白。

### 5.6 微分 λ-演算与标准 AD 的对比

| 维度 | 标准 AD (外部变换) | 微分 λ-演算 |
|------|-------------------|-------------|
| 微分定义方式 | 程序变换 (句法的) | 语义原语 (组合性的) |
| 实数的表示 | 有限精度浮点数 | 不可数基的向量空间 |
| 非光滑函数 | 允许 (if-then-else) | 不允许 (但 Ehrhard 的工作扩展了这一点) |
| 高阶导数 | 通过重复变换获得 | 原生支持 (D 是类型系统的一部分) |
| 可用性 | PyTorch, JAX 等实用系统 | 目前主要是理论研究 |
| 可靠性保证 | 几乎处处正确 | 组合性保证 (如果只使用光滑函数) |

---

## 六、展望: 可微编程的未来 (Outlook: The Future of Differentiable Programming)

### 6.1 本课程的旅程

让我们回顾本课程 13 章的旅程:

- **第1-2章**: 从导数和梯度下降开始, 建立了可微编程的数学直觉
- **第3章**: 引入了自动微分的基本概念, 区分了前向模式与反向模式
- **第4-6章**: 系统性地建立了前向模式 AD 的理论——从对偶数到直线程序再到任意控制流, 最终抵达 Joss 定理
- **第7-9章**: 将 AD 嵌入 PCF 语言的形式框架, 证明了前向 AD 的可靠性, 并揭示了不可靠性的代数本质 (拟簇)
- **第10-12章**: 转向反向模式 AD, 从雅可比矩阵的线性代数到回传器的形式化, 最终通过线性否定建立了反向 AD 的可靠性定理
- **第13章** (本章): 直面理论的边界——内部 AD 的不可靠性、组合性的价值问题、几乎处处正确性的局限, 以及微分 λ-演算的前沿

这个旅程反映了一个更宏观的叙事: **可微编程从工程实践 (PyTorch/JAX) 中涌现, 但它的理论基础仍然在构建中。** 我们正处于一个类似于 20 世纪 30 年代"可计算性理论"初期的时刻——我们有一套可行的实践 (梯度下降 + 反向传播), 但对其理论极限和形式基础的理解仍在深化。

### 6.2 当前研究的几个主要方向

基于 Mazza 课程末尾的文献指南和 2024-2026 年的进展, 以下几个研究方向值得关注:

**(1) 范畴论基础 (Categorical Foundations)**

Elliott (2018) 提出了 AD 的函子性 (functorial) 视角, Vakar 和 Smeding (2022) 进一步将其发展为范畴论基础上的 AD。这个方向的终极目标是: 为 AD 找到类似于"单子 (monad) 之于计算效应"或"笛卡尔闭范畴 (CCC) 之于 λ-演算"那样的**普适代数结构**。

**(2) 逻辑关系与可靠性证明 (Logical Relations and Correctness Proofs)**

Barthe, Crubille, Dal Lago, Gavazzo (ESOP 2020) 和 Huot, Staton, Vakar (FoSSaCS 2020) 使用**逻辑关系 (logical relations)** 技术为 AD 的可靠性提供了更加结构化的证明。这些证明不依赖于具体的句法变换规则, 而是基于程序的行为等价性。

**(3) 微分 PCF 的实现 (Implementing Differential PCF)**

Smeding 和 Vakar (POPL 2023) 给出了 Brunel, Mazza, Pagani (POPL 2020) 论文的一个实现。这意味着理论上的反向 AD 变换正在被转化为可运行的代码。这将使"高阶可微编程"不仅是纸面上的可能性, 而是实际的工具。

**(4) 字符串图与张量网络 (String Diagrams and Tensor Networks)**

Alvarez-Picallo, Ghica, Sprunger, Zanasi (CSL 2023) 使用字符串图 (string diagrams) 来形式化反向模式 AD。字符串图与张量网络 (tensor networks) 有自然的对应关系, 这暗示了 AD 可能与**量子计算**和**张量范畴**有深层联系。

**(5) 非光滑分析 (Non-smooth Analysis)**

ReLU, max-pooling 和其他非光滑激活函数带来了不可微点的问题。当前的理论将 AD 在不可微点上的行为视为"未定义", 但 Clarke 广义梯度 (generalized gradient) 和凸分析提供了替代方案。如何将非光滑分析纳入 AD 的形式框架, 是一个重要的开放问题。

### 6.3 对实践者的建议

对于**机器学习工程师**和**可微编程的实践者**, 从本课程中我认为最重要的几条收获是:

1. **理解 AD 的极限**: 当你的模型包含 ReLU 或 max 等非光滑操作时, 梯度下降的"正确性"仅几乎处处成立。在罕见情况下 (例如, 参数恰好落在决策边界上), 梯度可能是无意义的。

2. **高阶可微编程不是空谈**: 虽然 PyTorch 和 JAX 使用基于迹的 AD, 但对于某些架构 (如神经 ODE、嵌套优化、元学习), 高阶自动微分的组合性可能是必需的。

3. **关注理论基础**: 可微编程的理论发展速度很快。理解 PCF、线性否定、和微分 λ-演算的基本概念, 将帮助你理解下一代 AD 工具的设计原理。

4. **开放问题 = 研究机会**: 本章中讨论的四个开放问题——内部 AD、组合性的价值、失效集推断、微分 PCF——仍然是活跃的研究领域。对于有志于编程语言理论或机器学习理论的研究者, 这些都是值得投入的方向。

---

## 七、核心 Takeaway 与延伸阅读 (Key Takeaways and Further Reading)

### 7.1 核心要点

1. **内部 AD 与外部 AD 有本质区别**: 内部 AD 要求微分是语言的原语 (组合性的), 而外部 AD 将其视为程序变换 (句法的)。在带 if-then-else 的语言中, 内部 AD 是**不可靠的**——它破坏了指称透明性。

2. **AD 的失效集是可数个代数超曲面的并集**: 这不是"随机的"不可靠——失效发生在 if-then-else 的决策边界 (多项式零点集) 上。

3. **组合性反向传播与基于迹的反向传播在数学上几乎处处等价**: 但在实践中是否有实质差异, 仍然是一个开放问题。

4. **微分 λ-演算提供了导数的最深层语义**: 但在该语义中, 实数具有不可数基, 导致高层类型上的行为与直觉不同。

5. **Ehrhard 的相干微分填补了"微分 PCF"的空白**: 将微分 λ-演算的框架扩展到了可以处理非光滑函数的语言。

### 7.2 延伸阅读

- **Mazza and Pagani (POPL 2021)** : "(Un)soundness of AD in PCF" —— 内部 AD 不可靠性的完整证明。必读文献。
- **Pearlmutter and Siskind (2008)** : "Reverse-mode AD is higher-order" —— 高阶可微编程的开创性论文。
- **Ehrhard and Regnier (2003)** : "The differential λ-calculus" —— 微分 λ-演算的经典介绍。
- **Ehrhard (2018)** : "An introduction to differential linear logic" —— 相干微分和微分线性逻辑的导论。
- **Vakar (2021)** : "Homomorphic Automatic Differentiation" —— AD 的范畴论视角。
- **Sherman, Michel, Carbin (POPL 2021)** : "Semantics for AD" —— AD 的指称语义。
- **Brunel, Mazza, Pagani (POPL 2020)** : "Reverse mode AD with linear negation" —— 本课程第10-12章的理论基础。
- **Abadi and Plotkin (POPL 2020)** : "A simple differentiable programming language" —— 一阶内部 AD 的尝试。
- **Huot, Staton, Vakar (FoSSaCS 2020)** : "Correctness proofs by logical relations with diffeologies" —— 使用微分几何 (diffeology) 的可靠性证明。

---

## 八、练习与思考 (Exercises)

### 练习 1: ReLU 恒等式的验证

验证对所有 $$x \in \mathbb{R}$$:

$$
\mathbf{ReLU}(x) - \mathbf{ReLU}(-x) = x
$$

并找出使 $$\overrightarrow{\mathcal{D}}_\Gamma(\lambda x.\,\mathbf{ReLU}(x) - \mathbf{ReLU}(-x))$$ 的导数不同于恒等函数导数 (即 1) 的所有点。

### 练习 2: 失效集的具体构造

考虑程序:

$$
M = \lambda \langle x, y \rangle.\,\mathbf{if}(x \leq 0; \mathbf{if}(y \leq 0; x + y, x - y); \mathbf{if}(x + y \leq 0; y - x, x \times y))
$$

1. 找出该程序的所有决策边界 (即所有使某个 if 条件为零的点)。
2. 给出 $$\text{Fail}(M)$$ 的代数刻画 (作为多项式零点集的并)。
3. 给定输入 $$\langle 1, -2 \rangle$$, 追踪程序的执行路径并计算 AD 产生的导数值。与数学上的偏导数进行比较。

### 练习 3: 高阶 vs. 一阶的思考实验

考虑以下"嵌套优化"程序:

$$
M = \lambda x.\,\arg\min_{y}\; f(y) \text{ 使得 } g(y) = x
$$

其中 $$\arg\min$$ 表示内层优化的解。在高阶可微编程中, 我们想通过这个程序反向传播梯度。

1. 为什么基于迹的 AD (路径2) 难以处理这种程序?
2. 组合性 AD (路径1) 在理论上如何处理这种情况?
3. 思考这种模式在元学习 (meta-learning) 和双层优化 (bilevel optimization) 中的应用。

### 练习 4: 微分 λ-演算中的简单计算

在微分 λ-演算中, 设 $$f(x) = \sin(x)$$。计算:

1. $$D(\lambda x^{\mathbf{Real}}.\,f(f(x)))$$
2. $$D(\lambda x^{\mathbf{Bool}}.\,f(f(x)))$$

并解释为什么两者不同。注意"实数"类型在微分 λ-演算中是具有不可数基的自由 R-向量空间, 而"布尔"类型是 $$\mathbb{R}^2$$。

### 练习 5: 开放问题的探索

Mazza 提出了"能否自动推断 Fail 的上界"这一开放问题。请思考:

1. 对于**无循环**的 PCF$$_{+, \times}$$ 程序 (即程序不包含不动点/递归), 为什么这个问题在理论上可判定? (提示: Tarski-Seidenberg 定理)
2. 为什么在有循环的情况下问题变得更加困难?
3. 提出一个简单的启发式算法, 对于一般的直线程序近似计算 Fail 的上界, 并讨论其局限性。

---

<!-- chapter-nav -->
<div style="display:flex; justify-content:space-between; align-items:center; padding:1em 0;">
  <div><a href="ch12_线性否定与反向AD可靠性.md">← 第12章 线性否定与反向AD可靠性</a></div>
  <div><a href="index.md">↑ 目录</a></div>
  <div></div>
</div>
