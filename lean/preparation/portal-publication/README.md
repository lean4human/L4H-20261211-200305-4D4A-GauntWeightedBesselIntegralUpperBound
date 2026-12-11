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
