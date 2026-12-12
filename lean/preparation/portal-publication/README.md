# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gaunt’s open problem on an exponentially weighted modified Bessel integral

## Original statement

    Let $I_\alpha$ denote the modified Bessel function of the first kind of real order $\alpha$. For each real $\nu>-\tfrac12$ and $0<\gamma<1$, find a positive constant $M_{\nu,\gamma}$ depending only on $\nu$ and $\gamma$ such that the following inequality holds for every real $x>0$.
    
    $$
    \int_0^x e^{-\gamma t}\frac{I_\nu(t)}{t^\nu}\,dt < M_{\nu,\gamma}\,e^{-\gamma x}\frac{I_{\nu+1}(x)}{x^\nu}.
    $$

## Source or original work

    Robert E. Gaunt. Inequalities for some integrals involving modified Bessel functions. Proceedings of the American Mathematical Society, volume 147, 2019, pages 2937–2951. The second version of the preprint poses the question in Section Two, Open Problem Two dot Ten on manuscript page Eleven.

## Definitions and assumptions

    For real order $\alpha$ and positive argument $y$, use the defining series below. Here $\Gamma$ is the gamma function.
    
    $$
    I_\alpha(y)=\sum_{k=0}^{\infty}\frac{(y/2)^{\alpha+2k}}{k!\,\Gamma(\alpha+k+1)}.
    $$

## Source attribution

Authors: Robert E. Gaunt

Location: Section Two, Open Problem Two dot Ten on manuscript page Eleven. Section One, Equation One dot Three on manuscript page Two defines the function.

Robert E. Gaunt posed the problem in the second version of the preprint, posted in 2018 and subsequently published in 2019.

Previous manuscript commit: `170912f97411c093deceff433d760eaabd0bf4ef`

## 中文题面

记 $I_\alpha$ 为实阶 $\alpha$ 的第一类修正贝塞尔函数。对每组实参数 $\nu>-\tfrac12$ 和 $0<\gamma<1$，求一个仅依赖于 $\nu$ 和 $\gamma$ 的正常数 $M_{\nu,\gamma}$，使下式对每个实数 $x>0$ 都成立。

$$
\int_0^x e^{-\gamma t}\frac{I_\nu(t)}{t^\nu}\,dt < M_{\nu,\gamma}\,e^{-\gamma x}\frac{I_{\nu+1}(x)}{x^\nu}.
$$
