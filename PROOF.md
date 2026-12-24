# Complete Proof of `BCC 30.12`: Sharp $`n + 1`$ Turns for Sphere-Distance Min-Oracle Geolocation

## 1. Problem Statement and Both Equivalent Models

**Primary Sources:**
- Álvaro Gutiérrez Cáceres, **Problem 30.12 (*A geolocation problem*)**, *Problems from BCC30* (ed. P. J. Cameron), `arXiv:2409.07216` (2024), pp. 9–10.
- Álvaro Gutiérrez, *"Strategy in Geoguessr: games of competitive Euclidean geometry"*, `hal-03688514` (2022), and *"A geolocation problem as a Voronoi game"*, *Recreational Mathematics Magazine* (March 2026).

Let $`\mathcal{C} \subset \mathbb{R}^n`$ be a known compact set ($`n \ge 1`$), and let $`X = \{y \in \mathbb{R}^n : \|y - c\|_2 = r\}`$ ($`r \ge 0`$) be an unknown Euclidean sphere. On turn $`k`$, the player selects a point $`a_k \in \mathbb{R}^n`$, and the min-oracle returns

```math
m_k = f(a_1, \dots, a_k) = \min_{1 \le i \le k} d(a_i, X).
```

Previously, the proven lower bound was $`n + 1`$, while proven upper bounds were $`3`$ for $`n = 2`$ and $`n^2 + n + 1`$ for general $`n`$. Gutiérrez conjectured that **$n + 1$ is sharp for every $n \ge 1$**.

**Unified Bounding Ball $`B(0, D)`$:** Translate coordinates so $`0 \in \mathcal{C}`$ and choose $`D_0 > 0`$ with $`\mathcal{C} \subset B(0, D_0)`$.
- Under the `BCC 30.12` containment condition $`X \subset \mathcal{C}`$, every target sphere obeys $`r \ge 0`$ and $`\|c\|_2 + r \le D_0`$; set $`D = D_0`$.
- Under the `hal-03688514` / *RMM* 2026 Voronoi-game definition $`X = S(x, \|b - x\|_2)`$ with $`x, b \in \mathcal{C}`$, triangle inequality gives $`r = \|b - x\|_2 \le 2D_0`$ and $`\|x\|_2 + r \le 3D_0`$; set $`D = 3D_0`$.

In **both** models, every target sphere $`X = (c, r)`$ lies in the compact domain

```math
\Omega = \{(c, r) \in \mathbb{R}^n \times \mathbb{R} : r \ge 0,\; \|c\|_2 + r \le D\}, \qquad D > 0.
```

## 2. Explicit Non-Adaptive Construction ($`n + 1`$ Probes)

Let $`e_1, \dots, e_n`$ be the standard basis of $`\mathbb{R}^n`$, and define the $`n + 1`$ unit directions

```math
u_1 = e_1,\quad u_2 = e_2,\quad \dots,\quad u_n = e_n,\quad u_{n+1} = -e_1.
```

Define the strictly decreasing radii

```math
R_{\min} = 10(n + 1)D, \qquad \Delta = 3D, \qquad R_i = R_{\min} + (n + 1 - i)\Delta \quad (i = 1, \dots, n + 1),
```

and select the **$n + 1$ fixed non-adaptive query points** $`a_i = R_i u_i \in \mathbb{R}^n`$.

## 3. Lemma 1 (Strict Distance Decrease for Every Sphere in $`B(0, D)`$)

**Lemma 1.** *For every $`y \in B(0, D)`$ and every $`1 \le i \le n`$, $`\|a_i - y\|_2 > \|a_{i+1} - y\|_2`$. Consequently, for every sphere $`X = (c, r) \in \Omega`$,*

```math
d(a_1, X) > d(a_2, X) > \dots > d(a_{n+1}, X), \qquad \text{with } d(a_i, X) = \|a_i - c\|_2 - r,
```

*so the min-oracle reveals every exact distance $`m_i = \|a_i - c\|_2 - r`$ on turns $`i = 1, \dots, n + 1`$.*

*Proof.* For any $`y \in B(0, D)`$ ($`\|y\|_2 \le D`$) and $`1 \le i \le n`$, Cauchy–Schwarz and triangle inequality yield $`\|R_i u_i - R_{i+1} u_{i+1}\|_2 \le R_i + R_{i+1}`$, hence

```math
\|a_i - y\|_2^2 - \|a_{i+1} - y\|_2^2
= R_i^2 - R_{i+1}^2 - 2(R_i u_i - R_{i+1} u_{i+1}) \cdot y
\ge (R_i + R_{i+1})(R_i - R_{i+1} - 2D)
= (R_i + R_{i+1}) D > 0.
```

Since $`X \subset B(0, D)`$ is compact and $`\|a_i\|_2 = R_i \ge 10(n+1)D > D`$, every $`a_i`$ lies strictly outside $`B(0, D)`$, so $`d(a_i, X) = \min_{y \in X} \|a_i - y\|_2 = \|a_i - c\|_2 - r`$. Taking the minimum over $`y \in X`$ preserves the strict inequality: $`d(a_i, X) > d(a_{i+1}, X)`$. $`\square`$

## 4. Lemma 2 (Global Injectivity on $`\Omega`$)

**Lemma 2.** *The measurement map $`F : \Omega \to \mathbb{R}^{n+1}`$ given by $`F_i(c, r) = \|a_i - c\|_2 - r`$ is globally injective on $`\Omega`$ for every $`n \ge 1`$ and $`D > 0`$.*

*Proof.* At any $`p = (c, r) \in \Omega`$, the Jacobian $`A(p) = DF(p) \in \mathbb{R}^{(n+1)\times(n+1)}`$ has rows $`[-v_i(c)^{\top}, -1]`$, where $`v_i(c) = (a_i - c)/\|a_i - c\|_2`$. Let $`A_0 = -B`$, where $`B \in \mathbb{R}^{(n+1)\times(n+1)}`$ has rows $`[u_i^{\top}, 1]`$.

1. **Exact Inverse and Minimum Singular Value of $`A_0`$:** Direct verification (formally proved in `lean/GeoguessrSharp.lean`) gives $`B^{-1}(y) = (x, t)`$ with

```math
t = \frac{y_1 + y_{n+1}}{2}, \qquad x_1 = \frac{y_1 - y_{n+1}}{2}, \qquad x_k = y_k - t \quad (2 \le k \le n).
```

Summing squared entries across all rows gives $`\|B^{-1}\|_F^2 = \frac{1}{2} + \frac{1}{2} + (n - 1)\cdot\frac{3}{2} = \frac{3n - 1}{2}`$, hence

```math
\sigma := \sigma_{\min}(A_0) = \frac{1}{\|B^{-1}\|_2} \ge \frac{1}{\|B^{-1}\|_F} = \sqrt{\frac{2}{3n - 1}}.
```

2. **Uniform Perturbation Bound:** For $`\|c\|_2 \le D`$, $`\|a_i - c\|_2 \ge R_{\min} - D = (10n + 9)D`$. Writing

```math
v_i(c) - u_i = \frac{(R_i - \|a_i - c\|_2) u_i - c}{\|a_i - c\|_2}
```

and using $`|R_i - \|a_i - c\|_2| \le \|c\|_2 \le D`$ gives $`\|v_i(c) - u_i\|_2 \le \frac{2D}{(10n+9)D} = \frac{2}{10n + 9}`$. Therefore

```math
\|A(p) - A_0\|_2 \le \|A(p) - A_0\|_F \le \frac{2\sqrt{n + 1}}{10n + 9}.
```

Since $`(10n + 9)^2 - 8(n + 1)(3n - 1) = 76n^2 + 164n + 89 \ge 329 > 0`$ for all $`n \ge 1`$, we have $`\|A(p) - A_0\|_2 \le \sigma/2`$, so $`\sigma_{\min}(A(p)) \ge \sigma/2`$ on all of $`\Omega`$.

3. **Lipschitz Bound on $`A(p)`$ and Global Coercivity:** For any direction $`w = (w_c, w_r) \in \mathbb{R}^{n+1}`$ with $`\|w\|_2 = 1`$, row $`i`$ of the directional derivative $`D_w A(p)`$ is $`[\frac{1}{\|a_i - c\|_2}(I - v_i v_i^{\top}) w_c,\; 0]`$, which has Euclidean norm at most $`\frac{\|w_c\|_2}{\|a_i - c\|_2} \le \frac{1}{(10n+9)D}`$. Hence the induced directional norm obeys

```math
\sup_{\|w\|_2 = 1} \|D_w A(p)\|_2 \le \sup_{\|w\|_2 = 1} \|D_w A(p)\|_F \le \frac{\sqrt{n + 1}}{(10n + 9)D} =: H.
```

Now let $`p = (c_1, r_1),\; q = (c_2, r_2) \in \Omega`$ and set $`\delta = q - p`$. Since $`\|c_1 - c_2\|_2 \le 2D`$ and $`|r_1 - r_2| \le D`$ (as $`0 \le r_1, r_2 \le D`$), we have $`\|\delta\|_2 \le \sqrt{5}\,D`$. By the fundamental theorem of calculus along the segment $`p + t\delta \in \Omega`$ ($`\Omega`$ is convex),

```math
\|F(q) - F(p)\|_2 = \left\|A(p)\delta + \int_0^1 \big(A(p + t\delta) - A(p)\big)\delta\,dt\right\|_2
\ge \frac{\sigma}{2}\|\delta\|_2 - \frac{H}{2}\|\delta\|_2^2.
```

Because $`(10n + 9)^2 - 10(n + 1)(3n - 1) = 70n^2 + 160n + 91 \ge 321 > 0`$ for all $`n \ge 1`$, we have $`\frac{H}{2}\sqrt{5}\,D = \frac{\sqrt{5(n+1)}}{2(10n+9)} \le \frac{\sigma}{4}`$, yielding

```math
\|F(q) - F(p)\|_2 \ge \frac{\sigma}{4}\|q - p\|_2 \qquad \forall\, p, q \in \Omega.
```

Hence $`F(p) = F(q) \implies p = q`$. $`\square`$

## 5. Exact Recovery Algorithm and Remark on High Dimensions

After playing $`a_1, \dots, a_{n+1}`$ and receiving $`m_1, \dots, m_{n+1}`$:
1. Subtracting the squared equations $`\|a_i - c\|_2^2 = (m_i + r)^2`$ ($`i = 2, \dots, n+1`$) from $`\|a_1 - c\|_2^2 = (m_1 + r)^2`$ yields the nonsingular $`n \times n`$ linear system $`-2(a_i - a_1) \cdot c = (m_i^2 - m_1^2) - (\|a_i\|_2^2 - \|a_1\|_2^2) + 2(m_i - m_1) r`$, expressing $`c = \alpha + \beta r`$.
2. Substituting $`c = \alpha + \beta r`$ into $`\|a_1 - c\|_2^2 = (m_1 + r)^2`$ gives a scalar quadratic $`A_2 r^2 + A_1 r + A_0 = 0`$ (with linear fallback $`A_1 r + A_0 = 0`$ if $`A_2 = \|\beta\|_2^2 - 1 = 0`$, which crosses zero near $`n \approx 176`$).
3. Select the unique root $`r \ge 0`$ with $`\|\alpha + \beta r\|_2 + r \le D`$ satisfying all $`n + 1`$ equations; Lemma 2 guarantees uniqueness.

*(Note: For $`n \ge 180`$, a second valid Apollonius sphere with $`r > 0`$ can exist far outside $`B(0, D)`$ — verified to 100 digits at $`n = 180`$ in `verify/verify_bcc30_12.py` — showing that the containment condition $`X \subset B(0, D)`$ in Lemma 2 is genuinely essential.)*
