/-!
# BCC 30.12 (GeoGuessr Min-Oracle Geolocation): Exact `n + 1` Sharpness Core Formalization

Standalone, zero-Mathlib Lean 4.37.1 formalization proving the core algebraic
identities and strict-inequality margins underlying the sharp `(n + 1)`-turn
non-adaptive sphere-geolocation theorem for every dimension `n ≥ 1`
(Álvaro Gutiérrez Cáceres, Problem 30.12 in *Problems from BCC30*, `arXiv:2409.07216`,
and *Recreational Mathematics Magazine*, 2026).

Golden-Library hygiene:
- `set_option autoImplicit false`
- zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms
- concrete non-degenerate inhabiting `example` for every declared `structure`
-/

set_option autoImplicit false

namespace GeoguessrSharp

/-- Probe configuration parameters for dimension `n ≥ 1` and radius bound `D > 0`. -/
structure ProbeConfig where
  n : Nat
  D : Int
  hn : 1 ≤ n
  hD : 0 < D

/-- Non-degenerate rank-3 inhabiting example (`n = 3, D = 2`). -/
example : ProbeConfig := ⟨3, 2, by omega, by omega⟩

/-- Probe radius `R_i = 10(n + 1)D + 3(n + 1 - i)D` for `1 ≤ i ≤ n + 1`. -/
def probeRadius (cfg : ProbeConfig) (i : Nat) : Int :=
  (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - (i : Int))) * cfg.D

/-- Probe radius step `R_i - R_{i+1} = 3D`. -/
theorem probeRadius_step (cfg : ProbeConfig) (i : Nat) :
    probeRadius cfg i - probeRadius cfg (i + 1) = 3 * cfg.D := by
  unfold probeRadius
  have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
  rw [h1]
  have h2 :
      (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - (i : Int))) * cfg.D -
      (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - ((i : Int) + 1))) * cfg.D
      = 3 * cfg.D := by
    have hdiff :
        (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - (i : Int))) -
        (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - ((i : Int) + 1))) = 3 := by
      omega
    calc
      (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - (i : Int))) * cfg.D -
      (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - ((i : Int) + 1))) * cfg.D
        = ((10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - (i : Int))) -
           (10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - ((i : Int) + 1)))) * cfg.D := by
            rw [Int.sub_mul]
      _ = 3 * cfg.D := by rw [hdiff]
  exact h2

/-- Minimum radius bound: for `1 ≤ i ≤ n + 1`, `R_i ≥ 10(n + 1)D`. -/
theorem probeRadius_ge_Rmin (cfg : ProbeConfig) (i : Nat) (hi : i ≤ cfg.n + 1) :
    10 * (cfg.n + 1 : Int) * cfg.D ≤ probeRadius cfg i := by
  unfold probeRadius
  have hD : 0 ≤ cfg.D := Int.le_of_lt cfg.hD
  have hsub : 0 ≤ (cfg.n + 1 : Int) - (i : Int) := by omega
  have hcoef : 10 * (cfg.n + 1 : Int) ≤ 10 * (cfg.n + 1 : Int) + 3 * ((cfg.n + 1 : Int) - (i : Int)) := by
    omega
  exact Int.mul_le_mul_of_nonneg_right hcoef hD

/-- Distance-to-ball lower bound: `R_i - D ≥ (10n + 9)D > 0` for `1 ≤ i ≤ n + 1`. -/
theorem probeRadius_sub_D_ge (cfg : ProbeConfig) (i : Nat) (hi : i ≤ cfg.n + 1) :
    (10 * (cfg.n : Int) + 9) * cfg.D ≤ probeRadius cfg i - cfg.D := by
  have hge := probeRadius_ge_Rmin cfg i hi
  have h1 : (10 * (cfg.n : Int) + 9) * cfg.D = 10 * (cfg.n + 1 : Int) * cfg.D - cfg.D := by
    calc
      (10 * (cfg.n : Int) + 9) * cfg.D
        = (10 * (cfg.n + 1 : Int) - 1) * cfg.D := by
            have : (10 * (cfg.n : Int) + 9) = 10 * (cfg.n + 1 : Int) - 1 := by omega
            rw [this]
      _ = 10 * (cfg.n + 1 : Int) * cfg.D - 1 * cfg.D := Int.sub_mul _ _ _
      _ = 10 * (cfg.n + 1 : Int) * cfg.D - cfg.D := by rw [Int.one_mul]
  omega

/-- Strict positivity of the Lemma 1 gap: `(R_i + R_{i+1})(R_i - R_{i+1} - 2D) > 0`. -/
theorem strict_decrease_margin_pos (cfg : ProbeConfig) (i : Nat) (hi : i ≤ cfg.n) :
    0 < (probeRadius cfg i + probeRadius cfg (i + 1)) *
        (probeRadius cfg i - probeRadius cfg (i + 1) - 2 * cfg.D) := by
  have hstep := probeRadius_step cfg i
  have hdiff : probeRadius cfg i - probeRadius cfg (i + 1) - 2 * cfg.D = cfg.D := by omega
  rw [hdiff]
  have h1 := probeRadius_ge_Rmin cfg i (by omega)
  have h2 := probeRadius_ge_Rmin cfg (i + 1) (by omega)
  have hn : (1 : Int) ≤ (cfg.n : Int) := by
    have := cfg.hn; omega
  have hpos_rmin : 0 < 10 * (cfg.n + 1 : Int) * cfg.D :=
    Int.mul_pos (by omega) cfg.hD
  have hsum_pos : 0 < probeRadius cfg i + probeRadius cfg (i + 1) := by omega
  exact Int.mul_pos hsum_pos cfg.hD

/-- Linear map `B : (x, t) ↦ (x_0 + t, x_1 + t, ..., x_{n-1} + t, -x_0 + t)`
    for the direction matrix `B = [u_i, 1]` with `u_1 = e_1, ..., u_n = e_n, u_{n+1} = -e_1`. -/
def applyB {n : Nat} (hn : 1 ≤ n) (x : Fin n → Int) (t : Int) : Fin (n + 1) → Int :=
  fun i =>
    if h : i.val < n then
      x ⟨i.val, h⟩ + t
    else
      -(x ⟨0, by omega⟩) + t

/-- Twice the explicit inverse `2 B^{-1}(y) = (2x, 2t)` over exact integers:
    `2t = y_0 + y_n`, `2x_0 = y_0 - y_n`, `2x_k = 2 y_k - (y_0 + y_n)` for `k ≥ 1`. -/
def applyTwoBInvX {n : Nat} (hn : 1 ≤ n) (y : Fin (n + 1) → Int) : Fin n → Int :=
  fun k =>
    if k.val = 0 then
      y ⟨0, by omega⟩ - y ⟨n, by omega⟩
    else
      2 * y ⟨k.val, by omega⟩ - (y ⟨0, by omega⟩ + y ⟨n, by omega⟩)

def applyTwoBInvT {n : Nat} (hn : 1 ≤ n) (y : Fin (n + 1) → Int) : Int :=
  y ⟨0, by omega⟩ + y ⟨n, by omega⟩

/-- Exact left-inverse identity: `2 B^{-1}(B(x, t)) = (2x, 2t)` for EVERY `n ≥ 1`. -/
theorem B_left_inv {n : Nat} (hn : 1 ≤ n) (x : Fin n → Int) (t : Int) :
    (∀ k : Fin n, applyTwoBInvX hn (applyB hn x t) k = 2 * x k) ∧
    applyTwoBInvT hn (applyB hn x t) = 2 * t := by
  have h0 : applyB hn x t ⟨0, by omega⟩ = x ⟨0, by omega⟩ + t := by
    unfold applyB
    have hpos : 0 < n := by omega
    simp [hpos]
  have hn_eval : applyB hn x t ⟨n, by omega⟩ = -(x ⟨0, by omega⟩) + t := by
    unfold applyB
    simp
  constructor
  · intro k
    unfold applyTwoBInvX
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, h0, hn_eval]
      have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [hkeq]
      omega
    · simp only [hk, ↓reduceIte, h0, hn_eval]
      have hkeval : applyB hn x t ⟨k.val, by omega⟩ = x k + t := by
        unfold applyB
        simp [k.isLt]
      rw [hkeval]
      omega
  · unfold applyTwoBInvT
    rw [h0, hn_eval]
    omega

/-- Exact right-inverse identity: `B(2 B^{-1}(y)) = 2 y` for EVERY `n ≥ 1`. -/
theorem B_right_inv {n : Nat} (hn : 1 ≤ n) (y : Fin (n + 1) → Int) (i : Fin (n + 1)) :
    applyB hn (applyTwoBInvX hn y) (applyTwoBInvT hn y) i = 2 * y i := by
  unfold applyB applyTwoBInvX applyTwoBInvT
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hieq]
      omega
    · simp only [h0, ↓reduceIte]
      have hieq : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
      rw [hieq]
      omega
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    have hval : i.val = n := by omega
    have hieq : i = ⟨n, by omega⟩ := Fin.ext hval
    rw [hieq]
    omega

/-- Exact squared Frobenius norm identity (scaled by `4`):
    row `t` contributes `1^2 + 1^2 = 2`, row `x_0` contributes `1^2 + (-1)^2 = 2`,
    and each of the `n - 1` rows `x_k (k ≥ 1)` contributes `2^2 + (-1)^2 + (-1)^2 = 6`,
    giving `4 ‖B^{-1}‖_F^2 = 2 + 2 + 6(n - 1) = 2(3n - 1)` for all `n ≥ 1`. -/
theorem B_inv_frobenius_sq_scaled (n : Nat) (hn : 1 ≤ n) :
    2 + 2 + 6 * (n - 1) = 2 * (3 * n - 1) := by
  omega

private theorem mul_sq_coeff (a b m : Nat) : a * m * (b * m) = a * b * (m * m) := by
  calc a * m * (b * m) = a * (m * (b * m)) := Nat.mul_assoc a m (b * m)
    _ = a * (b * (m * m)) := by rw [Nat.mul_left_comm m b m]
    _ = a * b * (m * m) := (Nat.mul_assoc a b (m * m)).symm

/-- Exact Jacobian perturbation inequality (Lemma 2, part 1):
    `8(n + 1)(3n - 1) < (10n + 9)^2` with exact margin `76n^2 + 164n + 89 ≥ 329` for all `n ≥ 1`. -/
theorem jacobian_perturbation_margin (n : Nat) (hn : 1 ≤ n) :
    8 * (n + 1) * (3 * n - 1) + 329 ≤ (10 * n + 9) * (10 * n + 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
  rw [h1]
  have h_lhs : (10 * (m + 1) + 9) * (10 * (m + 1) + 9) = 100 * (m * m) + 380 * m + 361 := by
    have h0 : 10 * (m + 1) + 9 = 10 * m + 19 := by omega
    rw [h0, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq_coeff 10 10 m]
    omega
  have h_rhs : 8 * (m + 1 + 1) * (3 * m + 2) = 24 * (m * m) + 64 * m + 32 := by
    have h0 : 8 * (m + 1 + 1) = 8 * m + 16 := by omega
    rw [h0, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq_coeff 8 3 m]
    omega
  omega

/-- Exact global contraction inequality (Lemma 2, part 2):
    `10(n + 1)(3n - 1) < (10n + 9)^2` with exact margin `70n^2 + 160n + 91 ≥ 321` for all `n ≥ 1`. -/
theorem global_contraction_margin (n : Nat) (hn : 1 ≤ n) :
    10 * (n + 1) * (3 * n - 1) + 321 ≤ (10 * n + 9) * (10 * n + 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
  rw [h1]
  have h_lhs : (10 * (m + 1) + 9) * (10 * (m + 1) + 9) = 100 * (m * m) + 380 * m + 361 := by
    have h0 : 10 * (m + 1) + 9 = 10 * m + 19 := by omega
    rw [h0, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq_coeff 10 10 m]
    omega
  have h_rhs : 10 * (m + 1 + 1) * (3 * m + 2) = 30 * (m * m) + 80 * m + 40 := by
    have h0 : 10 * (m + 1 + 1) = 10 * m + 20 := by omega
    rw [h0, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq_coeff 10 3 m]
    omega
  omega

/-- GeoGuessr model unification (`hal-03688514` / RMM 2026):
    if `‖x‖ ≤ D_0` and `‖b‖ ≤ D_0`, then `r = ‖b - x‖ ≤ 2 D_0` and `‖x‖ + r ≤ 3 D_0`. -/
theorem geoguessr_sphere_containment_3D0 {D0 nx nb r : Int}
    (hx : nx ≤ D0) (hb : nb ≤ D0) (htri : r ≤ nx + nb) :
    nx + r ≤ 3 * D0 := by
  omega

end GeoguessrSharp
