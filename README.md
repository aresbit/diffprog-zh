# 可微编程导论 · 中文译注扩写版

> **An Introduction to Differentiable Programming — Chinese Translation with Detailed Mathematical Derivations**
>
> Damiano Mazza, CNRS / LIPN / Université Sorbonne Paris Nord
> FoPSS 2023, Bertinoro

## 关于本项目

对 Damiano Mazza 在 FoPSS 2023 暑期学校上的 38 页讲义《An Introduction to Differentiable Programming》进行系统性中文翻译，并对所有数学公式进行了**详细的步骤展开推导**。

原讲义: https://www-lipn.univ-paris13.fr/~mazza/slides/DiffProg.pdf

## 在线阅读

GitHub Pages: `https://aresbit.github.io/diffprog-zh/`

## 内容特色

- **13 章**，从导数基础到内部AD的前沿挑战
- **~3,500 行内公式 + 500 显示公式**，全部经过 kramdown 数学渲染验证
- **每条公式展开**: 填补原幻灯片省略的中间推导步骤
- 涵盖: 对偶数、前向/反向模式AD、PCF形式语言、可靠性与不可靠性证明、拟簇理论、回传器形式化、线性否定

## 本地构建

```bash
cd docs
# 需要 Jekyll
gem install jekyll
jekyll serve
```

## 数学渲染

本站使用 MathJax 3 + kramdown (`math_engine: mathjax`)。所有公式使用 `$$...$$` 格式（零单美元符泄露、零伪表格）。

## 许可

翻译文本: CC BY-NC-SA 4.0
原始幻灯片版权归 Damiano Mazza 所有。
