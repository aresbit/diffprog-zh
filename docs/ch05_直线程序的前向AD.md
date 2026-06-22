# 第5章: 直线程序的前向模式AD (Forward Mode AD for Straight-line Programs)

> 原课程: An Introduction to Differentiable Programming, FoPSS 2023
> 主讲: Damiano Mazza (CNRS, LIPN, Universite Sorbonne Paris Nord)

---

## 一、本章概要 (Overview)

第4章建立了对偶数与一元函数前向模式AD之间的基本联系。本章将该框架推广到多元函数 $$f: \mathbb{R}^n \to \mathbb{R}$$，这正是神经网络损失函数的核心场景。我们将看到：

1. 如何将对偶数延拓从一元推广到多元，自然地引出梯度与对偶扰动之间的关系；
2. 延拓后的对偶数映射保持复合性质，从而允许对任意直线程序进行机械化的程序变换；
3. 通过"one-hot"播种技巧，可精确提取单个偏导数，但代价是需要 $$n$$ 次独立的前向传播——这正是前向模式的根本瓶颈，也为后续的反向模式提供了动机。

---

## 二、多元函数的对偶数延拓 (Extension of Multivariate Functions to Dual Numbers)

### 2.1 从一元到多元：定义

设 $$f: \mathbb{R}^n \to \mathbb{R}$$ 为可微函数。回顾一元情形中，我们定义了对偶数延拓：

$$\hat{f}(a, a') := (f(a), f'(a)\,a')$$

其中 $$(a, a') \in \widehat{\mathbb{R}} = \mathbb{R}[\varepsilon]/\langle\varepsilon^2\rangle$$ 是一个对偶数。

**思路**：对于多元函数，输入是一组 $$n$$ 个实数 $$a_1, \ldots, a_n$$，每个都需要一个对应的"对偶扰动"分量 $$a'_1, \ldots, a'_n$$。因此，延拓后的域是对偶数空间的 $$n$$ 重笛卡尔积，即每个自变量都由一个对偶数表示。

正式定义如下：

$$
\widehat{f}(a_1, a'_1, \ldots, a_n, a'_n) := \bigl(f(\vec{a}),\; \nabla f(\vec{a}) \cdot \vec{a}\,'\bigr)
$$

其中：
- $$\vec{a} = (a_1, a_2, \ldots, a_n) \in \mathbb{R}^n$$ 是自变量的原值向量；
- $$\vec{a}\,' = (a'_1, a'_2, \ldots, a'_n) \in \mathbb{R}^n$$ 是对偶扰动向量；
- $$\nabla f(\vec{a}) = (\partial_1 f(\vec{a}), \partial_2 f(\vec{a}), \ldots, \partial_n f(\vec{a}))$$ 是 $$f$$ 在 $$\vec{a}$$ 处的梯度；
- $$\nabla f(\vec{a}) \cdot \vec{a}\,' = \sum_{i=1}^{n} a'_i \, \partial_i f(\vec{a})$$ 是梯度与扰动向量的点积（即方向导数）。

### 2.2 详细推导：方向导数的对偶数表示

为什么延拓的第二个分量取为 $$\nabla f(\vec{a}) \cdot \vec{a}\,'$$？我们从链式法则出发给出推导。

考虑一个辅助的单变量函数 $$\phi: \mathbb{R} \to \mathbb{R}$$，定义为：

$$\phi(t) := f(\vec{a} + t\vec{a}\,')$$

即沿方向 $$\vec{a}\,'$$ 的参数化。则 $$\phi(t)$$ 是 $$f$$ 限制在方向 $$\vec{a}\,'$$ 上的截面，$$\phi(0) = f(\vec{a})$$。

由**多元链式法则**，对 $$t$$ 求导：

$$
\begin{aligned}
\phi'(t) &= \frac{d}{dt} f(a_1 + t a'_1, \ldots, a_n + t a'_n) \\[4pt]
         &= \sum_{i=1}^{n} \partial_i f(a_1 + t a'_1, \ldots, a_n + t a'_n) \cdot \frac{d}{dt}(a_i + t a'_i) \\[4pt]
         &= \sum_{i=1}^{n} a'_i \; \partial_i f(\vec{a} + t\vec{a}\,').
\end{aligned}
$$

在 $$t = 0$$ 处取值，得到 $$f$$ 在点 $$\vec{a}$$ 处沿方向 $$\vec{a}\,'$$ 的**方向导数**：

$$
\phi'(0) = \sum_{i=1}^{n} a'_i \, \partial_i f(\vec{a}) = \nabla f(\vec{a}) \cdot \vec{a}\,'.
$$

这正是我们所需的第二个分量。换言之，对偶数延拓的"扰动分量"恰好编码了 $$f$$ 在点 $$\vec{a}$$ 处沿扰动向量 $$\vec{a}\,'$$ 的方向导数。

**几何意义**：对偶数延拓

$$
\widehat{f}(a_1, a'_1, \ldots, a_n, a'_n) = (f(\vec{a}), \nabla f(\vec{a}) \cdot \vec{a}\,')
$$

同时计算了函数值和沿任意方向的方向导数。这是前向模式AD的数学根基。

### 2.3 回看一元特例

作为一致性检查，当 $$n = 1$$ 时：

$$
\widehat{f}(a, a') = (f(a), a' \cdot f'(a))
$$

这恰好退回第4章中的定义 $$\widehat{f}(a, a') = (f(a), f'(a)\,a')$$。所以多元延拓是一元延拓的自然推广。

---

## 三、复合性质 (Compositionality)

### 3.1 陈述

设 $$f: \mathbb{R}^n \to \mathbb{R}$$ 可微，$$g_1, \ldots, g_n: \mathbb{R}^m \to \mathbb{R}$$ 均可微。考虑复合函数

$$h := f \circ (g_1, \ldots, g_n): \mathbb{R}^m \to \mathbb{R}, \qquad h(\vec{x}) = f(g_1(\vec{x}), \ldots, g_n(\vec{x})).$$

则对偶数延拓满足：

$$
\widehat{f \circ (g_1, \ldots, g_n)} = \widehat{f} \circ (\widehat{g}_1, \ldots, \widehat{g}_n).
$$

即：**复合函数的延拓等于各函数延拓的复合**。这一性质是直线程序能机械化变换的基石。

### 3.2 详细证明

设输入为 $$(\vec{x}, \vec{x}\,') = (x_1, x'_1, \ldots, x_m, x'_m)$$。

**左端 (LHS)**：直接应用 $$\widehat{h}$$ 的定义。

先看 $$h = f \circ (g_1, \ldots, g_n)$$。记 $$\vec{g}(\vec{x}) = (g_1(\vec{x}), \ldots, g_n(\vec{x}))$$，则

$$h(\vec{x}) = f(\vec{g}(\vec{x})).$$

由多元链式法则：

$$
\partial_j h(\vec{x}) = \sum_{i=1}^{n} \partial_i f(\vec{g}(\vec{x})) \cdot \partial_j g_i(\vec{x}), \qquad j = 1, \ldots, m.
$$

现在计算 LHS：$$\widehat{h}(\vec{x}, \vec{x}\,') = (h(\vec{x}), \nabla h(\vec{x}) \cdot \vec{x}\,')$$。

展开第二个分量：

$$
\begin{aligned}
\nabla h(\vec{x}) \cdot \vec{x}\,' &= \sum_{j=1}^{m} x'_j \, \partial_j h(\vec{x}) \\[4pt]
                                   &= \sum_{j=1}^{m} x'_j \sum_{i=1}^{n} \partial_i f(\vec{g}(\vec{x})) \, \partial_j g_i(\vec{x}) \\[4pt]
                                   &= \sum_{i=1}^{n} \partial_i f(\vec{g}(\vec{x})) \sum_{j=1}^{m} x'_j \, \partial_j g_i(\vec{x}) \\[4pt]
                                   &= \sum_{i=1}^{n} \partial_i f(\vec{g}(\vec{x})) \cdot \bigl(\nabla g_i(\vec{x}) \cdot \vec{x}\,'\bigr).
\end{aligned}
$$

因此

$$
\widehat{h}(\vec{x}, \vec{x}\,') = \left( f(\vec{g}(\vec{x})),\; \sum_{i=1}^{n} \partial_i f(\vec{g}(\vec{x})) \cdot (\nabla g_i(\vec{x}) \cdot \vec{x}\,') \right). \tag{LHS}
$$

**右端 (RHS)**：先计算每个 $$\widehat{g}_i$$，再输入 $$\widehat{f}$$。

对每个 $$i = 1, \ldots, n$$：

$$\widehat{g}_i(\vec{x}, \vec{x}\,') = (g_i(\vec{x}),\; \nabla g_i(\vec{x}) \cdot \vec{x}\,').$$

记 $$b_i = g_i(\vec{x})$$，$$b'_i = \nabla g_i(\vec{x}) \cdot \vec{x}\,'$$。

然后将 $$(b_1, b'_1, \ldots, b_n, b'_n)$$ 输入 $$\widehat{f}$$：

$$
\begin{aligned}
\widehat{f}(b_1, b'_1, \ldots, b_n, b'_n) &= \bigl( f(\vec{b}),\; \nabla f(\vec{b}) \cdot \vec{b}\,' \bigr) \\[4pt]
&= \left( f(\vec{g}(\vec{x})),\; \sum_{i=1}^{n} b'_i \, \partial_i f(\vec{g}(\vec{x})) \right) \\[4pt]
&= \left( f(\vec{g}(\vec{x})),\; \sum_{i=1}^{n} \partial_i f(\vec{g}(\vec{x})) \cdot (\nabla g_i(\vec{x}) \cdot \vec{x}\,') \right). \tag{RHS}
\end{aligned}
$$

比较 (LHS) 与 (RHS)，二者完全一致。因此

$$\widehat{f \circ (g_1, \ldots, g_n)} = \widehat{f} \circ (\widehat{g}_1, \ldots, \widehat{g}_n).$$

证毕。

### 3.3 含义

这个复合性质告诉我们：可以将一个大程序的微分计算，分解为子程序微分计算的复合。在程序变换中，这直接对应着：对每一行代码（基本函数的复合），只需将该行对应的对偶数延拓规则代入即可，无需跨行进行全局分析。

---

## 四、偏导数提取与"One-Hot"播种 (Partial Derivative Extraction)

### 4.1 核心技巧

对偶数延拓能一步算出沿任意方向的方向导数。如果我们只需要第 $$i$$ 个偏导数 $$\partial_i f(\vec{a})$$，只需选择特定的扰动向量：

$$
\vec{a}\,' = \vec{e}_i = (0, \ldots, 0, \underbrace{1}_{第\;i\;位}, 0, \ldots, 0).
$$

代入定义：

$$
\begin{aligned}
\widehat{f}(a_1, 0, \ldots, a_i, 1, \ldots, a_n, 0)
&= \left( f(\vec{a}),\; \sum_{j=1}^{n} (\vec{e}_i)_j \cdot \partial_j f(\vec{a}) \right) \\[4pt]
&= \left( f(\vec{a}),\; 0 \cdot \partial_1 f(\vec{a}) + \cdots + 1 \cdot \partial_i f(\vec{a}) + \cdots + 0 \cdot \partial_n f(\vec{a}) \right) \\[4pt]
&= \bigl( f(\vec{a}),\; \partial_i f(\vec{a}) \bigr).
\end{aligned}
$$

**解释**：将第 $$i$$ 个变量的对偶扰动设为 $$1$$，其余全部设为 $$0$$，那么扰动分量就"选择"出了第 $$i$$ 个偏导数项——这就是 one-hot 播种法的原理。

### 4.2 One-Hot 播种与方向导数的关系

一般地，对于任意方向 $$\vec{a}\,'$$，延拓输出的是方向导数。one-hot 扰动 $$\vec{e}_i$$ 对应的是沿坐标轴方向 $$x_i$$ 的方向导数，而这恰好就是偏导数 $$\partial_i f$$。换言之：

- **任意 $$\vec{a}\,'$$**：输出方向导数 $$\nabla f \cdot \vec{a}\,'$$（一般情况）；
- **$$\vec{a}\,' = \vec{e}_i$$**：输出单个偏导数 $$\partial_i f$$（特殊化）。

---

## 五、通用直线程序变换 (General Straight-line Program Transformation)

### 5.1 一元回顾

第4章给出了一元直线程序的变换范式：

```
def f(x):                  def df(x):
    z1 = f1(x)                 dx = 1
    z2 = f2(z1)      ⇝         z1  = f1(x)
    ...                         dz1 = dx * df1(x)
    zn = fn(z_{n-1})            z2  = f2(z1)
    return g(zn)                dz2 = dz1 * df2(z1)
                                ...
                                return dzn * dg(zn)
```

### 5.2 多元推广

现在推广到 $$n$$ 元输入、任意元中间变量的情况。设原始程序为：

```
def f(x1, ..., xn):
    ...
    z = g(w1, ..., wk)
    ...
    return y
```

其中 $$z = g(w_1, \ldots, w_k)$$ 是每一步的通用形式：$$z$$ 由 $$k$$ 个输入 $$w_1, \ldots, w_k$$ 通过基本函数 $$g: \mathbb{R}^k \to \mathbb{R}$$ 计算得到。在直线程序中，每个 $$w_j$$ 要么是输入变量 $$x_i$$，要么是之前已计算出的中间变量。

对应的变换程序为：

```
def df(i, x1, ..., xn):
    dx1, ..., dxi, ..., dxn = 0, ..., 1, ..., 0
    ...
    z  = g(w1, ..., wk)
    dz = dw1 * dg(1, w1, ..., wk) + ... + dwk * dg(k, w1, ..., wk)
    ...
    return dy
```

### 5.3 DZ公式的推导

为什么 $$dz$$ 的公式是

$$dz = \sum_{j=1}^{k} dw_j \cdot \partial_j g(w_1, \ldots, w_k)$$

？这直接来自对偶数延拓的复合性质与基本函数的变换规则。

对于基元函数 $$g: \mathbb{R}^k \to \mathbb{R}$$，其前向AD版本 $$\text{d}g$$（即 $$\widehat{g}$$ 的扰动分量）定义为：

$$\widehat{g}(w_1, w'_1, \ldots, w_k, w'_k) = \bigl( g(\vec{w}),\; \nabla g(\vec{w}) \cdot \vec{w}\,' \bigr).$$

其中 $$w'_j = dw_j$$ 是对偶扰动（与前向模式中变量 $$w_j$$ 对应的"切线"值）。

因此，当我们执行 $$z = g(w_1, \ldots, w_k)$$ 时，对偶版本同时计算：

$$
dz = \nabla g(\vec{w}) \cdot \vec{dw} = \sum_{j=1}^{k} dw_j \cdot \partial_j g(w_1, \ldots, w_k).
$$

这恰好就是程序变换中 $$dz$$ 的计算公式。

### 5.4 完整变换表

将上述规则总结为变换表。对于直线程序中出现的每一种语句形式，其变换规则如下：

| 原始语句 | 变换后语句 |
|:---|:---|
| `dx1, ..., dxi, ..., dxn = 0, ..., 1, ..., 0` | (初始化：one-hot播种) |
| `z = c` (常数) | `dz = 0` |
| `z = x_j` (输入变量) | `dz = dx_j` |
| `z = w_1 + w_2` | `dz = dw_1 + dw_2` |
| `z = w_1 * w_2` | `dz = dw_1 * w_2 + w_1 * dw_2` |
| `z = w_1 - w_2` | `dz = dw_1 - dw_2` |
| `z = w_1 / w_2` | `dz = (dw_1 * w_2 - w_1 * dw_2) / (w_2)^2` |
| `z = \exp(w)` | `dz = dw * \exp(w)` |
| `z = \ln(w)` | `dz = dw / w` |
| `z = \sin(w)` | `dz = dw * \cos(w)` |
| `z = \cos(w)` | `dz = -dw * \sin(w)` |
| `z = g(w_1, \ldots, w_k)` | `dz = \sum_{j=1}^{k} dw_j \cdot \partial_j g(w_1, \ldots, w_k)` |

### 5.5 完整工作示例

考虑函数 $$f(x, y) = x \cdot \sin(y) + \exp(x)$$。我们来分别计算 $$\partial f/\partial x$$ 和 $$\partial f/\partial y$$。

#### 步骤0：写出原始直线程序

```
def f(x, y):
    z1 = x * sin(y)
    z2 = exp(x)
    y  = z1 + z2
    return y
```

这里基元函数包括：乘法 $$(u, v) \mapsto u \cdot v$$、$$\sin$$、$$\exp$$、加法 $$(u, v) \mapsto u + v$$。

#### 计算 $$\partial f / \partial x$$（one-hot: x指向1, y指向0）

变换后的程序：

```
def df(dx_idx, x, y):
    dx, dy = 1, 0              # one-hot: 第1个位置(x)为1
    # z1 = x * sin(y)
    z1  = x * sin(y)           # 原值: z1 = x * sin(y)
    dz1 = dx * sin(y) + x * dy * cos(y)   # d(u*v) = du*v + u*dv, d(sin(y)) = dy*cos(y)
    # z2 = exp(x)
    z2  = exp(x)               # 原值: z2 = exp(x)
    dz2 = dx * exp(x)          # d(exp(x)) = dx * exp(x)
    # y_out = z1 + z2
    y_out  = z1 + z2
    dy_out = dz1 + dz2         # d(u+v) = du + dv
    return dy_out
```

现在我们代入具体值来验证。取 $$(x, y) = (a, b)$$。

**原值路径**：
1. $$z_1 = a \cdot \sin(b)$$
2. $$z_2 = \exp(a)$$
3. $$y_{\text{out}} = a \sin(b) + \exp(a) = f(a, b)$$

**扰动路径逐行推导**：

第1行 — 乘法 $$z_1 = x \cdot \sin(y)$$：
- 原值：$$z_1 = a \sin(b)$$
- 扰动：$$dz_1 = dx \cdot \sin(y) + x \cdot (\cos(y) \cdot dy) = 1 \cdot \sin(b) + a \cdot \cos(b) \cdot 0 = \sin(b)$$

第2行 — 指数 $$z_2 = \exp(x)$$：
- 原值：$$z_2 = \exp(a)$$
- 扰动：$$dz_2 = dx \cdot \exp(x) = 1 \cdot \exp(a) = \exp(a)$$

第3行 — 加法 $$y_{\text{out}} = z_1 + z_2$$：
- 原值：$$y_{\text{out}} = a \sin(b) + \exp(a) = f(a, b)$$
- 扰动：$$dy_{\text{out}} = dz_1 + dz_2 = \sin(b) + \exp(a)$$

与解析结果对比：

$$\frac{\partial f}{\partial x} = \frac{\partial}{\partial x}[x \sin(y) + \exp(x)] = \sin(y) + \exp(x).$$

代入 $$(x, y) = (a, b)$$：$$\partial_x f(a, b) = \sin(b) + \exp(a)$$。完全一致。

#### 计算 $$\partial f / \partial y$$（one-hot: x指向0, y指向1）

```
def df(dy_idx, x, y):
    dx, dy = 0, 1              # one-hot: 第2个位置(y)为1
    # z1 = x * sin(y)
    z1  = x * sin(y)
    dz1 = dx * sin(y) + x * dy * cos(y)
    # z2 = exp(x)
    z2  = exp(x)
    dz2 = dx * exp(x)
    # y_out = z1 + z2
    y_out  = z1 + z2
    dy_out = dz1 + dz2
    return dy_out
```

**扰动路径逐行推导**：

第1行 — 乘法 $$z_1 = x \cdot \sin(y)$$：
- $$dz_1 = dx \cdot \sin(y) + x \cdot (\cos(y) \cdot dy) = 0 \cdot \sin(b) + a \cdot \cos(b) \cdot 1 = a \cos(b)$$

第2行 — 指数 $$z_2 = \exp(x)$$：
- $$dz_2 = dx \cdot \exp(x) = 0 \cdot \exp(a) = 0$$

第3行 — 加法：
- $$dy_{\text{out}} = dz_1 + dz_2 = a \cos(b) + 0 = a \cos(b)$$

与解析结果对比：

$$\frac{\partial f}{\partial y} = \frac{\partial}{\partial y}[x \sin(y) + \exp(x)] = x \cos(y).$$

代入 $$(x, y) = (a, b)$$：$$\partial_y f(a, b) = a \cos(b)$$。完全一致。

#### 汇总

两次前向传播分别得到了：
- 第1次 ($$dx=1, dy=0$$)：$$dy_{\text{out}} = \partial_x f(a, b) = \sin(b) + \exp(a)$$
- 第2次 ($$dx=0, dy=1$$)：$$dy_{\text{out}} = \partial_y f(a, b) = a \cos(b)$$

每次单独的前向传播给出了一个偏导数。这是前向模式AD的精髓。

---

## 六、复杂度分析与N-Pass问题 (Complexity Analysis and the n-Pass Problem)

### 6.1 单次前向传播的复杂度

对每个基元操作 $$g$$，变换后的程序额外计算 $$k$$ 项和式 $$dz = \sum_{j=1}^{k} dw_j \cdot \partial_j g$$。对于常见的二元操作（加法、乘法等），$$k = 2$$，因此额外工作是一个小的常数因子。

若原始程序包含 $$S$$ 条语句，变换后的程序每条语句增加大约 2-3 次额外操作（乘法+加法），总复杂度为 $$O(S)$$，常数因子约为 3。

**结论**：单次前向传播严格保持计算复杂度（模一个小的常数因子）。这是精准计算，不是近似。

### 6.2 完整的梯度需要N次传播

上述 one-hot 技巧每次只能提取一个偏导数。对于 $$f: \mathbb{R}^n \to \mathbb{R}$$，完整的梯度 $$\nabla f = (\partial_1 f, \ldots, \partial_n f)$$ 需要 $$n$$ 个偏导数。

因此需要执行 $$n$$ 次独立的前向传播：

$$
\begin{aligned}
\text{pass 1: } & (dx_1,\ldots,dx_n) = (1,0,\ldots,0) &\longrightarrow& \;\partial_1 f \\
\text{pass 2: } & (dx_1,\ldots,dx_n) = (0,1,\ldots,0) &\longrightarrow& \;\partial_2 f \\
&\;\;\vdots \\
\text{pass n: } & (dx_1,\ldots,dx_n) = (0,0,\ldots,1) &\longrightarrow& \;\partial_n f
\end{aligned}
$$

总计算复杂度：$$O(n \cdot S)$$。

### 6.3 为什么这是问题

考虑神经网络的实际场景：

- 输入维度 $$n$$ 可能是网络的**参数数量**（权重和偏置），而非特征维度。
- 现代大型网络：$$n \sim 10^8$$ 到 $$10^9$$ 甚至更大。
- 若每条语句需要约 3 次操作，总共需要 $$3n \cdot S$$ 次操作来得到一个完整梯度。
- 这在计算上是不可接受的。

**具体数值示例**：假设网络有 $$n = 10^8$$ 个参数，前向传播需 $$S = 10^{10}$$ 次浮点运算（约 10 GFLOPs）。用前向模式计算完整梯度需要 $$10^8$$ 次前向传播，共 $$\sim 10^{18}$$ FLOPs，在现代硬件上需要数十年。

### 6.4 损失函数覆盖

回到第2章讨论的损失函数：

$$e(\vec{w}) = \frac{1}{\vert X\vert } \sum_{\vec{x} \in X} \|g(\vec{w}, \vec{x}) - f(\vec{x})\|^2, \qquad e: \mathbb{R}^n \to \mathbb{R}.$$

这正是 $$n$$ 元到一元的映射（$$n$$ = 可训练参数个数）。前向模式AD可以处理这种函数：每次前向传播精确给出一个偏导数 $$\partial_i e(\vec{w})$$。但如前所述，需要 $$n$$ 次传播才能得到完整的梯度向量 $$\nabla e(\vec{w})$$。

### 6.5 前向模式的适用场景

前向模式并非全无用处。当：

- $$n$$ 较小（输入维度低），或
- 我们需要计算整个雅可比矩阵 $$J_f \in \mathbb{R}^{p \times n}$$，其中 $$p \gg n$$ 时，

前向模式反而高效。但在神经网络训练的主流场景（$$n \gg 1$$，输出是标量损失）中，前向模式性能极差。

### 6.6 动机：走向反向模式

前向模式的这个固有瓶颈——需要 $$n$$ 次前向传播来得到完整梯度——直接催生了**反向模式AD**（Reverse Mode AD，即反向传播 Backpropagation）。反向模式只需**一次前向传播 + 一次反向传播**即可算出完整的梯度向量 $$\nabla f \in \mathbb{R}^n$$，无论 $$n$$ 多大。这将在第10章详细展开。

---

## 七、核心 Takeaway 与延伸阅读 (Takeaways)

### 核心要点

1. **多元对偶数延拓**：$$\widehat{f}(a_1, a'_1, \ldots, a_n, a'_n) = (f(\vec{a}), \nabla f(\vec{a}) \cdot \vec{a}\,')$$ 同时给出函数值和方向导数。
2. **复合保持（Compositionality）**：延拓与复合可交换，这是机械化程序变换的理论保证。
3. **One-Hot 播种**：将初始扰动设为第 $$i$$ 个标准基向量 $$\vec{e}_i$$，可精确提取 $$\partial_i f$$。
4. **变换范式**：每一行 $$z = g(w_1,\ldots,w_k)$$ 追加一行 $$dz = \sum dw_j \cdot \partial_j g$$。
5. **精确计算**：前向模式AD是精准的（不依赖有限差分近似），复杂度保持在常数因子内。
6. **N-pass 瓶颈**：完整梯度需要 $$n$$ 次前向传播，对大规模参数优化不可行。
7. **反向模式的动机**：前向模式的这个缺陷自然引向反向模式AD。

### 延伸阅读

- Baydin, A. G., Pearlmutter, B. A., Radul, A. A., & Siskind, J. M. (2018). "Automatic differentiation in machine learning: a survey." *Journal of Machine Learning Research*, 18(153), 1-43. — 第3-4节对前向模式的详细讨论。
- Griewank, A., & Walther, A. (2008). *Evaluating Derivatives: Principles and Techniques of Algorithmic Differentiation* (2nd ed.). SIAM. — 第3章：前向模式的理论基础。
- Wengert, R. E. (1964). "A simple automatic derivative evaluation program." *Communications of the ACM*, 7(8), 463-464. — 前向模式AD的早期经典工作。

---

## 八、练习与思考 (Exercises)

**练习1（基本推导）**：对 $$f(x, y, z) = x^2 y + y \sin(z)$$，手动写出前向模式变换后的直线程序，分别用 one-hot 播种提取 $$\partial_x f$$、$$\partial_y f$$、$$\partial_z f$$，并与解析偏导数对比验证。

**练习2（复合保持）**：设 $$f(u, v) = u \cdot v$$，$$g_1(x) = x^2$$，$$g_2(x) = \sin(x)$$。直接计算 $$\widehat{f \circ (g_1, g_2)}$$ 和 $$\widehat{f} \circ (\widehat{g}_1, \widehat{g}_2)$$，验证二者相等。

**练习3（复杂度计算）**：对于 $$f: \mathbb{R}^n \to \mathbb{R}$$ 的一个包含 $$S$$ 条基元操作的直线程序，假设每条变换后语句额外增加 3 次浮点操作，计算用前向模式获取完整梯度所需的总浮点操作数。若 $$n = 10^6, S = 10^9$$，在现代 GPU（1 PFLOP/s）上需要多长时间？

**练习4（概念思考）**：为什么前向模式适合计算雅可比矩阵（输出维度 $$p \gg$$ 输入维度 $$n$$），而不适合计算梯度（标量输出，输入维度 $$n$$ 很大）？尝试从复杂度角度给出数学分析。

---

<!-- chapter-nav -->
<div style="display:flex; justify-content:space-between; align-items:center; padding:1em 0;">
  <div><a href="ch04_对偶数与前向模式AD.md">← 第4章 对偶数与前向模式AD</a></div>
  <div><a href="index.md">↑ 目录</a></div>
  <div><a href="ch06_任意控制流的前向AD.md">第6章 任意控制流的前向AD →</a></div>
</div>
