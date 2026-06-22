# 第4章: 对偶数与前向模式AD (Dual Numbers and Forward Mode AD)
> 原课程: An Introduction to Differentiable Programming, FoPSS 2023
> 主讲: Damiano Mazza

## 一、本章概要 (Overview)

- **核心问题**: 如何让计算机自动、精确地计算导数？前向模式自动微分 (Forward Mode AD) 是一种方案，其数学基础是对偶数 (dual numbers) 环。本章从对偶数环的代数构造出发，证明任意可微函数都可自然地延拓到对偶数上，从而揭示前向模式 AD 本质上就是将对偶数作为程序变换来执行。
- **动机**: 第3章综览了自动微分的三种路径（数值微分、符号微分、自动微分），本章深入第一种 AD 模式——前向模式——的数学内核。理解对偶数不仅有助于理解 AD 的工作原理，也为后续章节分析 AD 的可靠性与复杂度奠定基础。
- **与后续章节的逻辑关系**: 本章建立对偶数代数，第5章将其推广到多元直线程序，第6章处理任意控制流，第8章将讨论前向 AD 的可靠性问题。

## 二、对偶数环的代数构造 (Algebraic Construction of the Dual Number Ring)

### 2.1 动机: 一个能承载微分信息的数系

我们希望构造一个数系，使得每个"数"不仅携带一个值，还携带该值处的导数信息。换句话说，我们希望有一种数，它像一个二元组 $$(a, a')$$，其中 $$a$$ 是函数值，$$a'$$ 是导数值。更重要的是，我们希望这些数之间的代数运算（加法、乘法）自动遵循微积分的规则——特别是链式法则。

这引导我们考虑以下想法: 引入一个无穷小量 $$\varepsilon$$，满足 $$\varepsilon^2 = 0$$。那么形如 $$a + a'\varepsilon$$ 的数在乘法时自动产生 Leibniz 规则。对偶数环正是这一直觉的严格代数实现。

### 2.2 多项式环与商环构造

设 $$\mathbb{R}$$ 为实数域（事实上，以下构造对任意交换环 $$R$$ 都成立，但我们聚焦于 $$\mathbb{R}$$ 以与微积分对接）。

**第一步: 构造多项式环** $$\mathbb{R}[\varepsilon]$$。

$$\mathbb{R}[\varepsilon]$$ 是所有以 $$\varepsilon$$ 为不定元、系数在 $$\mathbb{R}$$ 中的多项式集合:
$$\mathbb{R}[\varepsilon] = \{p_0 + p_1\varepsilon + p_2\varepsilon^2 + \cdots + p_n\varepsilon^n \mid n \in \mathbb{N}, p_i \in \mathbb{R}\}$$

这是一个交换环，其加法和乘法如通常的多项式运算。

**第二步: 定义理想** $$\langle \varepsilon^2 \rangle$$。

考虑由 $$\varepsilon^2$$ 生成的理想:
$$\langle \varepsilon^2 \rangle = \{\varepsilon^2 \cdot q(\varepsilon) \mid q(\varepsilon) \in \mathbb{R}[\varepsilon]\}$$

这是所有能被 $$\varepsilon^2$$ 整除的多项式的集合。换言之，$$\langle \varepsilon^2 \rangle$$ 是所有次数 $$\ge 2$$ 且可被 $$\varepsilon^2$$ 整除的多项式（实际上是所有 $$\varepsilon$$ 的次数 $$\ge 2$$ 的项构成的主理想）。

**第三步: 构造商环**。

对偶数环 $$\hat{\mathbb{R}}$$ 定义为商环:
$$\hat{\mathbb{R}} := \mathbb{R}[\varepsilon] / \langle \varepsilon^2 \rangle$$

商环的元素是 $$\langle \varepsilon^2 \rangle$$ 的陪集 (coset)。对于任意 $$p(\varepsilon) \in \mathbb{R}[\varepsilon]$$，其陪集为:
$$p(\varepsilon) + \langle \varepsilon^2 \rangle = \{p(\varepsilon) + r(\varepsilon) \mid r(\varepsilon) \in \langle \varepsilon^2 \rangle\}$$

**第四步: 商环中的等价关系**。

在 $$\hat{\mathbb{R}}$$ 中，两个多项式 $$p(\varepsilon)$$ 和 $$q(\varepsilon)$$ 属于同一陪集当且仅当 $$p(\varepsilon) - q(\varepsilon) \in \langle \varepsilon^2 \rangle$$，即它们的差可以被 $$\varepsilon^2$$ 整除。记作:
$$p(\varepsilon) \equiv q(\varepsilon) \pmod{\varepsilon^2}$$

特别地，$$\varepsilon^2 \equiv 0 \pmod{\varepsilon^2}$$。这正是我们想要的: 在商环中，$$\varepsilon^2 = 0$$。

**第五步: 标准表示**。

任意多项式 $$p(\varepsilon) = p_0 + p_1\varepsilon + p_2\varepsilon^2 + \cdots + p_n\varepsilon^n$$ 在 $$\hat{\mathbb{R}}$$ 中等价于:
$$p(\varepsilon) \equiv p_0 + p_1\varepsilon \pmod{\varepsilon^2}$$

因为所有 $$\varepsilon^2$$ 及更高次项都在理想 $$\langle \varepsilon^2 \rangle$$ 中，所以在商环中为零。因此，$$\hat{\mathbb{R}}$$ 的每个元素都有唯一的代表元:
$$a + a'\varepsilon, \quad a, a' \in \mathbb{R}$$

这就给出了同构 $$\hat{\mathbb{R}} \cong \mathbb{R}^2$$，其中元素 $$a + a'\varepsilon$$ 对应到有序对 $$(a, a')$$。我们称 $$a$$ 为**实部** (real part) 或**原值** (primal)，称 $$a'$$ 为**对偶部** (dual part) 或**切线/扰动** (tangent/perturbation)。

### 2.3 对偶数环中的运算

在 $$\hat{\mathbb{R}}$$ 中，运算定义如下（我们使用有序对表示法）:

**零元**:
$$0_{\hat{\mathbb{R}}} = (0, 0)$$

对应多项式 $$0 + 0\varepsilon$$。

**加法**（逐分量加法，继承自多项式的加法）:
$$(a, a') + (b, b') = (a + b, a' + b')$$

**幺元**:
$$1_{\hat{\mathbb{R}}} = (1, 0)$$

对应多项式 $$1 + 0\varepsilon$$。

**乘法**: 我们从多项式乘法推导。在 $$\mathbb{R}[\varepsilon]$$ 中:
$$(a + a'\varepsilon)(b + b'\varepsilon) = ab + a b'\varepsilon + a'b\varepsilon + a'b'\varepsilon^2$$

在商环 $$\hat{\mathbb{R}}$$ 中，$$\varepsilon^2 = 0$$，因此:
$$(a + a'\varepsilon)(b + b'\varepsilon) \equiv ab + (a b' + a' b)\varepsilon \pmod{\varepsilon^2}$$

即:
$$(a, a')(b, b') = (ab, a'b + ab')$$

这一定义至关重要: 实部的乘法与实数乘法一致，而对偶部遵循 Leibniz 规则——这正是乘法的导数法则。

### 2.4 环公理的验证

我们验证 $$(\hat{\mathbb{R}}, +, \cdot)$$ 构成一个交换环。

**(R1) 加法结合律**:
$$((a, a') + (b, b')) + (c, c') = (a+b, a'+b') + (c, c') = (a+b+c, a'+b'+c')$$
$$(a, a') + ((b, b') + (c, c')) = (a, a') + (b+c, b'+c') = (a+b+c, a'+b'+c')$$

等式两边相等。

**(R2) 加法交换律**:
$$(a, a') + (b, b') = (a+b, a'+b') = (b+a, b'+a') = (b, b') + (a, a')$$

**(R3) 加法零元**:
$$(a, a') + (0, 0) = (a+0, a'+0) = (a, a')$$

**(R4) 加法逆元**:
$$(a, a') + (-a, -a') = (a-a, a'-a') = (0, 0)$$

**(R5) 乘法结合律**:
$$
\begin{aligned}
((a, a')(b, b'))(c, c') &= (ab, a'b + ab')(c, c') \\
&= (ab \cdot c, (a'b + ab')c + ab \cdot c') \\
&= (abc, a'bc + ab'c + abc')
\end{aligned}
$$

$$
\begin{aligned}
(a, a')((b, b')(c, c')) &= (a, a')(bc, b'c + bc') \\
&= (a \cdot bc, a'(bc) + a(b'c + bc')) \\
&= (abc, a'bc + ab'c + abc')
\end{aligned}
$$

两边相等。

**(R6) 乘法交换律**:
$$
\begin{aligned}
(a, a')(b, b') &= (ab, a'b + ab') \\
(b, b')(a, a') &= (ba, b'a + ba') \\
&= (ab, ab' + a'b)
\end{aligned}
$$

由于实数乘法交换，$$a'b + ab' = ab' + a'b$$，两边相等。

**(R7) 乘法幺元**:
$$(a, a') \cdot (1, 0) = (a \cdot 1, a' \cdot 1 + a \cdot 0) = (a, a')$$

**(R8) 分配律**:
$$
\begin{aligned}
(a, a')((b, b') + (c, c')) &= (a, a')(b+c, b'+c') \\
&= (a(b+c), a'(b+c) + a(b'+c')) \\
&= (ab + ac, a'b + a'c + ab' + ac')
\end{aligned}
$$

$$
\begin{aligned}
(a, a')(b, b') + (a, a')(c, c') &= (ab, a'b + ab') + (ac, a'c + ac') \\
&= (ab + ac, a'b + ab' + a'c + ac')
\end{aligned}
$$

两边相等。

综上，$$\hat{\mathbb{R}}$$ 是一个交换环。注意，$$\hat{\mathbb{R}}$$ **不是域**，因为存在非零元没有乘法逆元。例如，$$(0, 1)$$ 不为零但其平方为 $$(0, 1)^2 = (0, 0)$$，它是一个零因子 (zero divisor)。这就是为什么 $$\varepsilon$$ 被称为**幂零元** (nilpotent): $$\varepsilon^2 = 0$$。

### 2.5 对偶数的几何直觉

对偶数 $$(a, a')$$ 可以理解为: 在点 $$a$$ 处附带了一个一阶无穷小邻域的信息 $$a'\varepsilon$$。由于 $$\varepsilon^2 = 0$$，任何二阶及以上的项自动为零，这恰好符合一阶微积分的精神——我们只关心一阶导数（线性近似），忽略高阶项。

如果我们用 Taylor 展开的视角:
$$f(a + a'\varepsilon) = f(a) + f'(a)a'\varepsilon + \frac{f''(a)}{2}(a'\varepsilon)^2 + \cdots$$

因为 $$\varepsilon^2 = 0$$，所有二阶及以上项自动消失，留下:
$$f(a + a'\varepsilon) \equiv f(a) + f'(a)a'\varepsilon \pmod{\varepsilon^2}$$

这正是下节中我们将建立的函数延拓公式的直觉来源。

## 三、函数到对偶数的延拓 (Extension of Functions to Dual Numbers)

### 3.1 延拓的定义

设 $$f: \mathbb{R} \to \mathbb{R}$$ 是一个可微函数。我们希望将 $$f$$ "提升" 为一个从 $$\hat{\mathbb{R}}$$ 到 $$\hat{\mathbb{R}}$$ 的函数，记为 $$\hat{f}: \hat{\mathbb{R}} \to \hat{\mathbb{R}}$$。

**定义** (函数到对偶数的延拓):
$$\hat{f}(a, a') := (f(a), f'(a)a')$$

即，实部保持原函数的计算，对偶部将导数 $$f'(a)$$ 乘以输入的对偶部分 $$a'$$。

### 3.2 定理: 该延拓是唯一保持链式法则的延拓

**定理 1**: 设 $$f: \mathbb{R} \to \mathbb{R}$$ 在 $$a \in \mathbb{R}$$ 处可微。则存在唯一的对偶数函数 $$\hat{f}: \hat{\mathbb{R}} \to \hat{\mathbb{R}}$$ 满足:
1. $$\hat{f}$$ 在实部上与 $$f$$ 一致: 即对任意 $$a' \in \mathbb{R}$$，$$\hat{f}(a, a')$$ 的实部等于 $$f(a)$$。
2. $$\hat{f}$$ 保持链式法则: 对任意可微函数 $$g$$，$$\widehat{f \circ g} = \hat{f} \circ \hat{g}$$。

那么 $$\hat{f}$$ 必须满足 $$\hat{f}(a, a') = (f(a), f'(a)a')$$。

**证明**:

**(A) 写出** $$\hat{f}$$ **的一般形式**。

设 $$\hat{f}(a, a') = (f(a), \phi_f(a, a'))$$，其中 $$\phi_f(a, a')$$ 是某个待定函数。条件 (1) 要求实部为 $$f(a)$$。

**(B) 利用链式法则条件确定** $$\phi_f$$。

任取恒等函数 $$\mathrm{id}(x) = x$$。我们需要 $$\widehat{\mathrm{id}}$$ 应满足:
$$\widehat{\mathrm{id}}(a, a') = (a, a' \cdot \mathrm{id}'(a)) = (a, a' \cdot 1) = (a, a')$$

即 $$\phi_{\mathrm{id}}(a, a') = a'$$。

现在，对任意 $$f$$，考虑它与 $$\mathrm{id}$$ 的复合。由于 $$f = f \circ \mathrm{id}$$，应用链式法则条件 (2):
$$\hat{f} = \widehat{f \circ \mathrm{id}} = \hat{f} \circ \widehat{\mathrm{id}}$$

右侧展开:
$$\hat{f}(\widehat{\mathrm{id}}(a, a')) = \hat{f}(a, a')$$

这给出了自洽性要求，但尚未确定 $$\phi_f$$。

**(C) 利用对偶数的代数结构**。

我们将 $$\hat{f}$$ 视为环同态、或至少与环结构相容的映射。最自然的延拓方式是将 $$f$$ 形式地作用于对偶数 $$a + a'\varepsilon$$ 上，并利用 $$\varepsilon^2 = 0$$ 截断 Taylor 展开。但是，$$f$$ 是任意可微函数，不是多项式——我们不能直接将 $$f$$ 应用于环 $$\hat{\mathbb{R}}$$ 中的抽象元素。

解决方法是: 对于充分光滑的 $$f$$，其 Taylor 展开为:
$$f(a + h) = f(a) + f'(a)h + \frac{f''(a)}{2}h^2 + \cdots$$

将对偶数 $$a + a'\varepsilon$$ 代入 $$h = a'\varepsilon$$。由于 $$\varepsilon^2 = 0$$，所有 $$h^2$$ 及以上项为零:
$$f(a + a'\varepsilon) = f(a) + f'(a)a'\varepsilon$$

注意: 这个推导假定 $$f$$ 解析 (analytic)，但定义 $$\hat{f}(a, a') = (f(a), f'(a)a')$$ 只要求 $$f$$ 可微 (differentiable)，甚至更强地，只要一阶导数存在就足够了——因为在对偶数设定中，高阶项自动被 $$\varepsilon^2 = 0$$ 截断。

**(D) 验证链式法则**。

这是关键验证。对于复合函数 $$h = f \circ g$$，其中 $$h(x) = f(g(x))$$，由链式法则我们有 $$h'(x) = f'(g(x))g'(x)$$。

计算 $$\hat{f} \circ \hat{g}$$:
$$
\begin{aligned}
\hat{g}(a, a') &= (g(a), g'(a)a') \\[4pt]
\hat{f}(\hat{g}(a, a')) &= \hat{f}(g(a), g'(a)a') \\
&= (f(g(a)), f'(g(a)) \cdot (g'(a)a'))
\end{aligned}
$$

即:
$$\hat{f}(\hat{g}(a, a')) = (f(g(a)), f'(g(a))g'(a)a')$$

另一方面，直接计算 $$\widehat{f \circ g}$$:
$$\widehat{f \circ g}(a, a') = ((f \circ g)(a), (f \circ g)'(a)a') = (f(g(a)), f'(g(a))g'(a)a')$$

两边完全相等:
$$\widehat{f \circ g}(a, a') = \hat{f}(\hat{g}(a, a'))$$

这证明了延拓 $$\hat{f}$$ 确实保持链式法则。从推导过程可以看出，对偶数乘法的 Leibniz 规则 $$(ab, a'b + ab')$$ 恰好对应了微积分中复合函数求导的乘法结构。

**(E) 唯一性**。

反过来，假设存在另一种延拓 $$\tilde{f}(a, a') = (f(a), \psi_f(a, a'))$$，满足保持链式法则 $$\widehat{f \circ g} = \tilde{f} \circ \tilde{g}$$ 且 $$\tilde{\mathrm{id}}(a, a') = (a, a')$$。

任取可微函数 $$f$$ 和任意 $$a, a' \in \mathbb{R}$$。考虑辅助函数 $$g_a(t) = f(a + t a')$$，则:
$$g_a'(0) = f'(a)a'$$

但无论如何选择$$\psi_f$$，为满足链式法则，必须:
$$\tilde{f}(a, a') = (f(a), f'(a)a')$$

因为对偶数环的结构（$$\varepsilon^2 = 0$$）迫使所有超过一阶的信息丢失，延拓只能是第一阶 Taylor 近似。因此该延拓是唯一的。

### 3.3 环同态性质

**定理 2**: 映射 $$f \mapsto \hat{f}$$ 将可微函数族映射为对偶数环的自映射，且保持加法、数乘、乘法和复合结构:
- $$\widehat{f + g} = \hat{f} + \hat{g}$$
- $$\widehat{\alpha f} = \alpha \hat{f}$$ （其中 $$\alpha \in \mathbb{R}$$ 视为常数函数）
- $$\widehat{f \cdot g} = \hat{f} \cdot \hat{g}$$
- $$\widehat{f \circ g} = \hat{f} \circ \hat{g}$$

**证明**（以乘法为例）:
$$
\begin{aligned}
\widehat{f \cdot g}(a, a') &= ((f \cdot g)(a), (f \cdot g)'(a)a') \\
&= (f(a)g(a), (f'(a)g(a) + f(a)g'(a))a') \quad \text{(Leibniz 规则)}
\end{aligned}
$$

$$
\begin{aligned}
\hat{f}(a, a') \cdot \hat{g}(a, a') &= (f(a), f'(a)a') \cdot (g(a), g'(a)a') \\
&= (f(a)g(a), f'(a)a' \cdot g(a) + f(a) \cdot g'(a)a') \\
&= (f(a)g(a), (f'(a)g(a) + f(a)g'(a))a')
\end{aligned}
$$

两边相等，证明了 $$\widehat{f \cdot g} = \hat{f} \cdot \hat{g}$$。

类似地可验证加法、数乘和复合。这个同态性质是前向模式 AD 能够作为程序变换来执行的根本原因: 对每个基本操作 $$f$$，我们只需知道如何计算 $$\hat{f}$$，程序的其他部分保持不变，AD 变换自然保持程序的语义结构。

### 3.4 恒等函数

恒等函数 $$\mathrm{id}(x) = x$$ 的对偶数延拓为:
$$
\begin{aligned}
\widehat{\mathrm{id}}(a, a') &= (\mathrm{id}(a), \mathrm{id}'(a)a') \\
&= (a, 1 \cdot a') \\
&= (a, a')
\end{aligned}
$$

这一结果在直觉上也非常自然: 恒等函数不改变值，也不改变导数信息。对偶数的恒等映射就是保持原数不变。

### 3.5 核心洞察: 设置 $$a' = 1$$ 即可提取导数

**最重要的观察**:
$$\hat{f}(a, 1) = (f(a), f'(a) \cdot 1) = (f(a), f'(a))$$

也就是说，如果我们以对偶数 $$(a, 1)$$ 作为 $$\hat{f}$$ 的输入，输出的对偶部恰好是 $$f$$ 在 $$a$$ 处的导数 $$f'(a)$$。

这正是对偶数计算导数的核心机制:
- 输入 $$(a, 1)$$ 表示: "计算 $$f(a)$$，同时跟踪 $$a$$ 的单位变化对输出的影响"。
- 输出 $$(f(a), f'(a))$$ 同时给出了函数值和导数值。

将这一机制扩展到程序变换: 我们给程序中的每个变量赋予一个对偶数（原值 + 导数），并在每个操作上执行对偶数运算。输入的导数分量设为 1（对应自变量），通过程序传播后，输出的导数分量就是所要求的导数。

### 3.6 常数函数

对于常数函数 $$c(x) = k$$（其中 $$k \in \mathbb{R}$$）:
$$\hat{c}(a, a') = (c(a), c'(a)a') = (k, 0 \cdot a') = (k, 0)$$

常数函数的导数为零，因此其对偶部恒为零。在对偶数的表示中，常数函数将任何对偶数映射到实部为该常数、对偶部为零的对偶数。

## 四、前向模式AD的程序变换 (Forward Mode AD as Program Transformation)

### 4.1 直线程序 (Straight-Line Programs)

**定义**: 一元直线程序 (unary straight-line program) 是一个具有如下结构的程序:
```
def f(x):
    z1 = f1(x)
    z2 = f2(z1)
    ...
    zn = fn(z_{n-1})
    return g(zn)
```

其中每个 $$f_i$$ 和 $$g$$ 是基本操作 (elementary operations)，如 `sin`、`cos`、`exp`、`+`、`*` 等。关键是程序中没有条件分支、没有循环——控制流是直线式的。

### 4.2 前向模式程序变换

基于第3节的数学理论，前向模式 AD 将上述程序变换为:
```
def df(x):
    dx = 1
    z1 = f1(x)
    dz1 = dx * df1(x)
    z2 = f2(z1)
    dz2 = dz1 * df2(z1)
    ...
    zn = fn(z_{n-1})
    dzn = dz_{n-1} * dfn(z_{n-1})
    return dzn * dg(zn)
```

其中 $$df_i$$ 表示 $$f_i$$ 的导数函数（即 $$f_i'$$），$$dg$$ 表示 $$g$$ 的导数函数（即 $$g'$$）。

**变换规则**: 对于每个形如 `z = h(w)` 的赋值:
- 保持原计算: `z = h(w)`
- 增加导数计算: `dz = dw * dh(w)`

这就是**逐操作应用链式法则**的直接翻译:
$$\frac{dz}{dx} = \frac{dz}{dw} \cdot \frac{dw}{dx}$$

由于我们沿数据流方向（前向）传播导数，所以称为**前向模式** (forward mode)。

### 4.3 完整示例: $$f(x) = \sin(x^2 + 1)$$

我们逐步展示如何用对偶数和程序变换计算 $$f(x)$$ 在 $$x = \pi/4$$ 处的导数。

**步骤 1: 分解为基本操作**。

将 $$f(x) = \sin(x^2 + 1)$$ 分解为:
```
def f(x):
    z1 = x * x          # z1 = x²
    z2 = z1 + 1         # z2 = x² + 1
    z3 = sin(z2)        # z3 = sin(x² + 1)
    return z3
```

基本操作: $$f_1(u) = u^2$$, $$f_2(u) = u + 1$$, $$f_3(u) = \sin(u)$$。它们的导数:
- $$f_1'(u) = 2u$$
- $$f_2'(u) = 1$$
- $$f_3'(u) = \cos(u)$$

**步骤 2: 应用前向模式变换**。

```
def df(x):
    dx = 1
    z1 = x * x
    dz1 = dx * (2 * x)      # f1'(x) = 2x
    z2 = z1 + 1
    dz2 = dz1 * 1           # f2'(z1) = 1
    z3 = sin(z2)
    dz3 = dz2 * cos(z2)     # f3'(z2) = cos(z2)
    return dz3
```

**步骤 3: 对偶数视角的执行追踪**。

在 $$x = \pi/4$$ 处，我们以对偶数 $$(\pi/4, 1)$$ 为输入执行追踪:

**(输入)**:
$$x = (\pi/4, 1)$$

**(操作 1: 平方)** $$\hat{f}_1$$:
$$
\begin{aligned}
\mathrm{Re}(z_1) &= (\pi/4)^2 = \pi^2/16 \approx 0.61685 \\
\mathrm{Du}(z_1) &= \mathrm{Du}(x) \cdot f_1'(\mathrm{Re}(x)) = 1 \cdot 2(\pi/4) = \pi/2 \approx 1.57080
\end{aligned}
$$

所以 $$z_1 = (\pi^2/16, \pi/2)$$。

**(操作 2: 加一)** $$\hat{f}_2$$:
$$
\begin{aligned}
\mathrm{Re}(z_2) &= \pi^2/16 + 1 \approx 1.61685 \\
\mathrm{Du}(z_2) &= \mathrm{Du}(z_1) \cdot f_2'(\mathrm{Re}(z_1)) = (\pi/2) \cdot 1 = \pi/2 \approx 1.57080
\end{aligned}
$$

所以 $$z_2 = (\pi^2/16 + 1, \pi/2)$$。

**(操作 3: 正弦)** $$\hat{f}_3$$:
$$
\begin{aligned}
\mathrm{Re}(z_3) &= \sin(\pi^2/16 + 1) \approx \sin(1.61685) \approx 0.99891 \\
\mathrm{Du}(z_3) &= \mathrm{Du}(z_2) \cdot f_3'(\mathrm{Re}(z_2)) = (\pi/2) \cdot \cos(\pi^2/16 + 1) \approx 1.57080 \cdot \cos(1.61685) \approx 1.57080 \cdot (-0.04683) \approx -0.07355
\end{aligned}
$$

**(输出)**:
$$f(\pi/4) \approx 0.99891, \quad f'(\pi/4) \approx -0.07355$$

**步骤 4: 解析验证**。

$$f(x) = \sin(x^2 + 1)$$ 的精确导数:
$$f'(x) = \cos(x^2 + 1) \cdot 2x$$

在 $$x = \pi/4$$ 处:
$$f'(\pi/4) = \cos((\pi/4)^2 + 1) \cdot 2(\pi/4) = \cos(\pi^2/16 + 1) \cdot (\pi/2)$$

这与前向模式 AD 计算的结果完全一致。注意在前向模式中，导数是**精确**计算的（浮点精度限制除外），不是数值近似。

### 4.4 计算过程的逐步追踪表

下面以表的形式展示完整的前向传播过程:

| 步骤 | 变量 | 操作 | 原值 (Primal) | 导数 (Tangent) | 计算 |
|------|------|------|---------------|----------------|------|
| 0 | $$x$$ | 输入 | $$a = \pi/4$$ | $$a' = 1$$ | — |
| 1 | $$z_1$$ | $$x^2$$ | $$a^2 = \pi^2/16$$ | $$a' \cdot 2a = \pi/2$$ | $$f_1'(a)=2a$$ |
| 2 | $$z_2$$ | $$z_1 + 1$$ | $$a^2 + 1$$ | $$(\pi/2) \cdot 1 = \pi/2$$ | $$f_2'(a^2)=1$$ |
| 3 | $$z_3$$ | $$\sin(z_2)$$ | $$\sin(a^2+1)$$ | $$(\pi/2) \cdot \cos(a^2+1)$$ | $$f_3'(a^2+1)=\cos(a^2+1)$$ |

注意每一步中，导数 $$dz_i$$ 的计算都只依赖上一步的 $$dz_{i-1}$$ 和当前操作在原值处的导数。这正是**链式法则的逐步展开**:
$$\frac{dz_3}{dx} = \underbrace{\cos(z_2)}_{\partial z_3/\partial z_2} \cdot \underbrace{1}_{\partial z_2/\partial z_1} \cdot \underbrace{2x}_{\partial z_1/\partial x}$$

### 4.5 复杂度分析: 因子 3 的开销

**定理 3**: 前向模式 AD 的程序变换最多增加一个常数因子 3 的计算开销（相对于原程序）。

**证明**:

考虑原程序中的一次基本操作 $$z = h(w)$$。变换后的代码为:
```
z = h(w)           # 原计算
dz = dw * dh(w)    # 导数计算
```

开销分析:
- **原计算** $$h(w)$$: 开销为 $$C_h$$ （原程序开销）。
- **导数计算** $$dh(w)$$: 对于大多数基本操作，导数计算与原函数计算的计算复杂度相当或更低。例如:
  - $$\sin'(x) = \cos(x)$$: 与 $$\sin$$ 相同的复杂度。
  - $$\exp'(x) = \exp(x)$$: 实际上可以复用 $$\exp(x)$$ 的结果。
  - 乘法 $$(u \cdot v)' = u'v + uv'$$: 需要 2 次乘法和 1 次加法，与原始乘法的 1 次乘法相比约为 3 倍。
- **额外的乘法** $$dw \cdot dh(w)$$: 一次乘法。
- **额外的加法/赋值**: 可忽略。

最坏情况下，每步增加 2 倍于原始计算的开销，总共约为原始开销的 3 倍。精确地说:
$$\text{cost}(\text{AD}(P)) \le 3 \cdot \text{cost}(P)$$

注意，因子 3 是**常数因子**——它不依赖于程序的长度或输入的大小。这意味着 AD 保持了原始程序的计算复杂度（以大 O 记号的渐进意义）。

**对比数值微分**: 数值微分（有限差分）需要至少两次程序执行来计算 $$(f(x+h)-f(x))/h$$，且需要选择合适的 $$h$$ 来平衡截断误差和舍入误差。AD 只需要一次前向传播即可精确计算导数（对于一元函数），且无截断误差。

**对比符号微分**: 符号微分可能导致表达式膨胀 (expression swell)，产生指数级大小的表达式。前向模式 AD 通过在每一步数值地传播导数值而非符号地传播表达式，避免了这一问题。

## 五、核心 Takeaway 与延伸阅读 (Takeaways)

### 核心要点

1. **对偶数环** $$\hat{\mathbb{R}} = \mathbb{R}[\varepsilon]/\langle \varepsilon^2 \rangle$$ 是自动微分的代数基础。其元素 $$(a, a')$$ 同时携带值和导数信息，乘法的 Leibniz 规则自动编码了微积分的运算法则。

2. **函数延拓** $$\hat{f}(a, a') = (f(a), f'(a)a')$$ 是唯一保持链式法则的延拓，且保持了环的代数结构（环同态）。

3. **导数提取**: $$\hat{f}(a, 1) = (f(a), f'(a))$$ ——以 1 为种子（seed）输入，输出的对偶部即为导数。这是 AD 的核心机制。

4. **前向模式 AD** = 将对偶数计算作为程序变换执行: 每个基本操作 $$z = h(w)$$ 被替换为原操作加导数操作 $$dz = dw \cdot dh(w)$$。

5. **复杂度**: 前向模式 AD 保持了原程序的渐进复杂度，常数因子约为 3。

### 延伸阅读

- **Griewank & Walther (2008)**, *Evaluating Derivatives: Principles and Techniques of Algorithmic Differentiation*, 2nd ed. SIAM. — AD 领域的标准参考书，第 3 章深入讨论前向模式。
- **Baydin, Pearlmutter, Radul & Siskind (2018)**, "Automatic Differentiation in Machine Learning: A Survey", *JMLR*, 18(153):1-43. — AD 在机器学习中的综述，对偶数部分见 2.2.1 节。
- **Clifford (1873)**, "Preliminary Sketch of Biquaternions", *Proc. London Math. Soc.*, s1-4(1):381-395. — 对偶数最早由 William Clifford 引入 ("双四元数" biquaternions 的背景下)，之后由 Study 和 Kotelnikov 发展。

## 六、练习与思考 (Exercises)

**练习 1** (环的验证): 验证 $$(0, 1)$$ 是 $$\hat{\mathbb{R}}$$ 中的零因子，即存在非零元 $$x \in \hat{\mathbb{R}}$$ 使得 $$x \cdot (0, 1) = (0, 0)$$。这说明 $$\hat{\mathbb{R}}$$ 不是整环。

**练习 2** (函数延拓): 对 $$f(x) = e^x$$，验证 $$\hat{f}(a, a') = (e^a, e^a a')$$。进而证明 $$\hat{f}(0, 1) = (1, 1)$$。

**练习 3** (链式法则验算): 取 $$f(x) = \ln x$$, $$g(x) = \cos x$$。手动计算 $$\hat{f} \circ \hat{g}(a, a')$$，验证其与 $$\widehat{f \circ g}(a, a')$$ 相等。

**练习 4** (程序变换): 对 $$f(x) = \sqrt{e^x + x^3}$$，写出其直线程序分解，应用前向模式 AD 变换，并手工追踪 $$x=2$$ 时的计算过程。

**练习 5** (复杂度): 证明前向模式 AD 对 $$f(x) = \sin(x) + \cos(x) + \exp(x)$$ 的最坏情况常数因子。考虑操作融合 (operation fusion) 能否降低这个因子。

**练习 6** (思考题): 对偶数环 $$\hat{\mathbb{R}}$$ 中，$$\varepsilon$$ 的直观含义是什么？为什么 $$\varepsilon^2 = 0$$ 恰好对应了一阶微积分？如果我们要处理二阶导数，应该如何修改这个构造？

---
<!-- chapter-nav -->
<div style="display:flex; justify-content:space-between; align-items:center; padding:1em 0;">
  <div><a href="ch03_自动微分综览.md">← 第3章 自动微分综览</a></div>
  <div><a href="index.md">↑ 目录</a></div>
  <div><a href="ch05_直线程序的前向AD.md">第5章 直线程序的前向AD →</a></div>
</div>
