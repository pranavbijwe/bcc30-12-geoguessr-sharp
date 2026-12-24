# Complete Resolution of `BCC 30.12`: Sharp $`n + 1`$ Turns for Sphere-Distance Min-Oracle Geolocation

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete analytic proof, standalone Lean 4.37.1 formalization, and 100-digit verification resolving **Problem 30.12** of the *30th British Combinatorial Conference* (Álvaro Gutiérrez Cáceres, `arXiv:2409.07216`, 2024; `hal-03688514`, 2022; *Recreational Mathematics Magazine*, March 2026), proving that **$n + 1$ turns suffice for every dimension $n \ge 1$** — matching the proven lower bound and improving the quadratic $`n^2 + n + 1`$ upper bound to exact optimality.

## Main Theorem

> **Theorem.** Let $`\mathcal{C} \subset \mathbb{R}^n`$ ($`n \ge 1`$) be a known compact set contained in a ball $`B(0, D_0)`$. Suppose an unknown Euclidean sphere $`X = \{y \in \mathbb{R}^n : \|y - c\|_2 = r\}`$ lies in $`B(0, D)`$ (taking $`D = D_0`$ when $`X \subset \mathcal{C}`$, or $`D = 3D_0`$ under the GeoGuessr Voronoi-game model $`X = S(x, \|b - x\|_2)`$ with $`x, b \in \mathcal{C}`$). Then the **$n + 1$ fixed non-adaptive query points**
>
> ```math
> a_i = \big(10(n + 1)D + 3(n + 1 - i)D\big)\,u_i \qquad (i = 1, \dots, n + 1),
> ```
>
> where $`(u_1, \dots, u_n, u_{n+1}) = (e_1, \dots, e_n, -e_1)`$, guarantee strictly decreasing distances $`d(a_1, X) > \dots > d(a_{n+1}, X)`$ and uniquely determine $`X`$ from the min-oracle outputs $`m_k = \min_{i \le k} d(a_i, X)`$.

## Verification Architecture

1. **Computer-Free Analytic Proof ([`PROOF.md`](PROOF.md)):**
   - **Lemma 1:** Cauchy–Schwarz gives $`\|a_i - y\|_2^2 - \|a_{i+1} - y\|_2^2 \ge (R_i + R_{i+1})D > 0`$ uniformly on $`B(0, D)`$, forcing the min-oracle to reveal every exact distance $`m_i = \|a_i - c\|_2 - r`$.
   - **Lemma 2:** Explicit inversion of $`B = [u_i, 1]`$ ($`\|B^{-1}\|_F^2 = (3n - 1)/2`$) plus an induced directional Jacobian Lipschitz bound gives global coercivity $`\|F(q) - F(p)\|_2 \ge \frac{\sigma}{4}\|q - p\|_2`$ on $`\Omega = \{(c, r) : r \ge 0,\; \|c\|_2 + r \le D\}`$ for all $`n \ge 1`$.
2. **Zero-Mathlib Lean 4.37.1 Formalization ([`lean/GeoguessrSharp.lean`](lean/GeoguessrSharp.lean)):**
   - Formally proves the probe radius step & strict-decrease gap positivity, exact left/right matrix inversion of $`B`$ for all $`n \ge 1`$, exact scaled Frobenius norm $`4\|B^{-1}\|_F^2 = 2(3n - 1)`$, both global polynomial margins ($`76n^2 + 164n + 89 \ge 329`$ and $`70n^2 + 160n + 91 \ge 321`$), and the $`3D_0`$ GeoGuessr containment bound.
   - Compiled with `set_option autoImplicit false`, **`0 sorry`**, **`0 native_decide`**, **`0 custom axioms`**, **`0 compiler warnings`**, and a non-degenerate inhabiting `example` for `ProbeConfig`.
3. **100-Digit Apollonius & Red-Beam Calibration Suite ([`verify/verify_bcc30_12.py`](verify/verify_bcc30_12.py)):**
   - Symbolic SymPy verification + dense random strict-decrease checks + 100-digit `mpmath` recovery across 5 adversarial boundary/degenerate cases for $`n \in \{1, 2, 3, 5, 10, 20, 40, 80, 180\}`$ (including the linear fallback near $`n \approx 176`$ and confirmation of external Apollonius roots outside $`B(0, D)`$ at $`n = 180`$).
   - Includes 3 planted-error ("Red-Beam") tests confirming violations of $`\Delta`$, $`u_{n+1}`$, and $`R_{\min}`$ are immediately caught.

## Quick Independent Replay

```bash
bash verify/replay.sh
```

## Author & AI Assistance Disclosure

- **Author:** Pranav Bijwe
- **AI Assistance Disclosure:** This proof, Lean 4 formalization, numerical verification suite, and independent adversarial refereeing were developed with the assistance of AI research agents (**Gemini 4 Neon** and **DeepSeek**). All claims are backed by the self-contained analytic proof, pure-kernel Lean 4 formalization, and runnable replay script.

## License

Released under the [MIT License](LICENSE).
