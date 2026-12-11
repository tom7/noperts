module

public import Minimality.TailK2Facts

@[expose] public section

namespace Minimality.TailK1Facts

open Matrix Minimality.T24.ResidueRows Minimality.TailK2Facts

/-! Tail K1 depth facts at view `u = x4 - x0` (REPORT425 sec 5, REPORT426 I1/I2, REPORT417 rows).
Frame `x1 = 0, x0 = e0, x2 = e2, x6 = e6`; variable points `P3, P4, P5 : Fin 3 → ℝ` (= `Y 3, Y 4, Y 5`);
`z_a = (G *ᵥ (P4 - e0)) ⬝ᵥ x_a`. -/

def dt (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

abbrev e0 : Fin 3 → ℝ := ![1, 0, 0]
abbrev e2 : Fin 3 → ℝ := ![0, 1, 0]
abbrev e6 : Fin 3 → ℝ := ![0, 0, 1]

/-- `W = q + r - 1`. -/
def Wf (P3 : Fin 3 → ℝ) : ℝ := P3 1 + P3 2 - 1
/-- `vA = (p, W, 0)`. -/
def vAf (P3 : Fin 3 → ℝ) : Fin 3 → ℝ := ![P3 0, Wf P3, 0]
/-- `d4 = a W - p (b + c - 1)`. -/
def d4f (P3 P4 : Fin 3 → ℝ) : ℝ := P4 0 * Wf P3 - P3 0 * (P4 1 + P4 2 - 1)
/-- `lam = p + W - d4`. -/
def lamf (P3 P4 : Fin 3 → ℝ) : ℝ := P3 0 + Wf P3 - d4f P3 P4
/-- `kW - b p = (a + c - 1) W - b p`. -/
def kWf (P3 P4 : Fin 3 → ℝ) : ℝ := (P4 0 + P4 2 - 1) * Wf P3 - P4 1 * P3 0
/-- `w = -t d4 (x5 - x0) + lam (s - 1) (x4 - x6)`. -/
def wf (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : Fin 3 → ℝ :=
  (-(t * d4f P3 P4)) • (P5 - e0) + (lamf P3 P4 * (s - 1)) • (P4 - e6)
/-- `S = det(vA, x4 - x6, x5 - x0)`. -/
def Sf (P3 P4 P5 : Fin 3 → ℝ) : ℝ := dt (vAf P3) (P4 - e6) (P5 - e0)
/-- `A1 = det(vA, x5 - x0, x4 - x0) = P a1 - W a2`. -/
def A1f (P3 P4 P5 : Fin 3 → ℝ) : ℝ := dt (vAf P3) (P5 - e0) (P4 - e0)
/-- `D0 = det(vA, w, u)`. -/
def D0f (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : ℝ := dt (vAf P3) (wf P3 P4 P5 s t) (P4 - e0)
/-- `a6 = det(u, m, x6 - x0)` (Facts `a6`). -/
def a6f (P4 P5 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (P5 - e0) (e6 - e0)
/-- `a2 = det(u, m, x2 - x0)` (Facts `a2`). -/
def a2f (P4 P5 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (P5 - e0) (e2 - e0)
/-- `b2 = det(u, x6 - x0, x2 - x0)` (Facts `b2`, negative). -/
def b2f (P4 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (e6 - e0) (e2 - e0)
/-- `g = det(u, x6 - x0, x3 - x2)` (negative on the tail). -/
def gf (P3 P4 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (e6 - e0) (P3 - e2)
/-- `d0 = det(x3 - x2, x6 - x2, x0 - x2)` (Facts `d0`). -/
def d0f (P3 : Fin 3 → ℝ) : ℝ := dt (P3 - e2) (e6 - e2) (e0 - e2)
def rho4f (P3 P4 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P3 0 * (P4 0 + P4 1 + P4 2 - 1), P4 1 * (P3 0 + Wf P3), Wf P3 * (P4 0 + P4 2 - 1) - P3 0 * P4 1]
/-- `Lam = p (r b - c (1 - r)) - r (a - 1) W` (REPORT426 I2). -/
def Lamf (P3 P4 : Fin 3 → ℝ) : ℝ :=
  P3 0 * (P3 2 * P4 1 - P4 2 * (1 - P3 2)) - P3 2 * (P4 0 - 1) * Wf P3

/-- the `x3 = x0 + s u + t m` relation, as in `Facts.hx3`. -/
def Hx3 (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : Prop :=
  P3 - e0 = s • (P4 - e0) + t • (P5 - e0)

/-- row `R3A = <u, vA>`. -/
def R3Af (G : Matrix (Fin 3) (Fin 3) ℝ) (P3 P4 : Fin 3 → ℝ) : ℝ := (G *ᵥ (P4 - e0)) ⬝ᵥ vAf P3
/-- row `R3Q = <x0 - x5, rho4>`. -/
def R3Qf (G : Matrix (Fin 3) (Fin 3) ℝ) (P3 P4 P5 : Fin 3 → ℝ) : ℝ :=
  (G *ᵥ (e0 - P5)) ⬝ᵥ rho4f P3 P4
/-- row `E1 = <x4 - x6, x3 - x4>`. -/
def E1f (G : Matrix (Fin 3) (Fin 3) ℝ) (P3 P4 : Fin 3 → ℝ) : ℝ := (G *ᵥ (P4 - e6)) ⬝ᵥ (P3 - P4)

macro "fe" : tactic => `(tactic| simp only [dt, wf, lamf, d4f, Wf, vAf, kWf, Sf, A1f, D0f, a6f, a2f, b2f, gf, d0f,
  rho4f, Lamf, e0, e2, e6, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val])

theorem hx3_coords {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    P3 0 = 1 + s * (P4 0 - 1) + t * (P5 0 - 1) ∧ P3 1 = s * P4 1 + t * P5 1 ∧
      P3 2 = s * P4 2 + t * P5 2 := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp only [e0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val] at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- the Cramer identity in basis `(vA, w, u)`, for arbitrary vectors. -/
theorem cramer_dot (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (vA w u v : Fin 3 → ℝ) :
    dt vA w u * ((G *ᵥ u) ⬝ᵥ v) = dt v w u * ((G *ᵥ u) ⬝ᵥ vA) + dt vA v u * ((G *ᵥ u) ⬝ᵥ w) +
      dt vA w v * ((G *ᵥ u) ⬝ᵥ u) := by
  simp only [mulDot G hGs, bil, dt]
  ring

/-- `t R3Q + lam E1 = <w, u>` (w417). -/
theorem tailK1_tw (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) :
    t * R3Qf G P3 P4 P5 + lamf P3 P4 * E1f G P3 P4 = (G *ᵥ (P4 - e0)) ⬝ᵥ wf P3 P4 P5 s t := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  simp only [R3Qf, E1f, mulDot G hGs, bil]
  fe
  simp only [hp, hq, hr]
  ring

/-- (D0 identity, EXACT) `D0 = -(d4 (kW - bp) + t lam S)`. -/
theorem tailK1_D0 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    D0f P3 P4 P5 s t = -(d4f P3 P4 * kWf P3 P4 + t * lamf P3 P4 * Sf P3 P4 P5) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe
  simp only [hp, hq, hr]
  ring

/-- (basis) for every `v`: `D0 <u,v> = N_al R3A + N_ka (t R3Q + lam E1) + N_c0 |u|^2`. -/
theorem tailK1_basis (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (v : Fin 3 → ℝ) :
    D0f P3 P4 P5 s t * ((G *ᵥ (P4 - e0)) ⬝ᵥ v) =
      dt v (wf P3 P4 P5 s t) (P4 - e0) * R3Af G P3 P4 +
      dt (vAf P3) v (P4 - e0) * (t * R3Qf G P3 P4 P5 + lamf P3 P4 * E1f G P3 P4) +
      dt (vAf P3) (wf P3 P4 P5 s t) v * ((G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) := by
  rw [tailK1_tw G hGs hx]
  exact cramer_dot G hGs _ _ _ v

theorem k1_core (D0 nal nka nc0 R T U Δ : ℝ) (hD0 : D0 < 0)
    (hid : D0 * Δ = nal * R + nka * T + nc0 * U) (hal : nal ≤ 0) (hka : nka ≤ 0) (hc0 : nc0 < 0)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hU : 0 < U) : 0 < Δ := by
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (neg_nonneg.2 hal) hR, mul_nonneg (neg_nonneg.2 hka) hT,
    mul_pos (neg_pos.2 hc0) hU, mul_nonneg (neg_nonneg.2 hD0.le) (neg_nonneg.2 h)]

/-- cone lemma: sign-definite numerators give `0 < <u, v>_G`. -/
theorem tailK1_cone (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (v : Fin 3 → ℝ) (hD0 : D0f P3 P4 P5 s t < 0) (ht : 0 ≤ t)
    (hlam : 0 ≤ lamf P3 P4)
    (hal : dt v (wf P3 P4 P5 s t) (P4 - e0) ≤ 0) (hka : dt (vAf P3) v (P4 - e0) ≤ 0)
    (hc0 : dt (vAf P3) (wf P3 P4 P5 s t) v < 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ v :=
  k1_core _ _ _ _ _ _ _ _ hD0 (tailK1_basis G hGs hx v) hal hka hc0 hR3A
    (add_nonneg (mul_nonneg ht hR3Q) (mul_nonneg hlam hE1)) hpd

/-- `D0 < 0` from `d4 > 0`, `kW - bp > 0`, `t > 0`, `lam > 0`, `S > 0`. -/
theorem tailK1_D0_neg {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t)
    (hd4 : 0 < d4f P3 P4) (hkW : 0 < kWf P3 P4) (ht : 0 < t) (hlam : 0 < lamf P3 P4)
    (hS : 0 < Sf P3 P4 P5) : D0f P3 P4 P5 s t < 0 := by
  rw [tailK1_D0 hx]
  nlinarith [mul_pos hd4 hkW, mul_pos (mul_pos ht hlam) hS]

/-! Numerators (EXACT ring identities, each from `Hx3`). -/

theorem Nal_34 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (P4 - P3) (wf P3 P4 P5 s t) (P4 - e0) = a6f P4 P5 * t * (s - 1) * lamf P3 P4 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring
theorem Nka_34 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (P4 - P3) (P4 - e0) = -(t * A1f P3 P4 P5) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring
theorem Nc0_34 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (wf P3 P4 P5 s t) (P4 - P3) = d4f P3 P4 * (s - 1) * kWf P3 P4 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

theorem Nka_23 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (P3 - e2) (P4 - e0) = -(P3 2 * lamf P3 P4) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring
theorem Nc0_23 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (wf P3 P4 P5 s t) (P3 - e2) = -(P3 2 * d4f P3 P4 ^ 2) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring
/-- the competition numerator of `z2 < z3`. -/
theorem Nal_23 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (P3 - e2) (wf P3 P4 P5 s t) (P4 - e0) =
      -(t * d4f P3 P4 * a2f P4 P5) + lamf P3 P4 * (1 - s) * (-gf P3 P4) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

theorem Nka_24 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (P4 - e2) (P4 - e0) = -(P4 2 * d0f P3) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring
theorem Nal_24 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (P4 - e2) (wf P3 P4 P5 s t) (P4 - e0) =
      -(t * d4f P3 P4 * a2f P4 P5 + lamf P3 P4 * (1 - s) * (-b2f P4)) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

theorem Nal_54 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (P4 - P5) (wf P3 P4 P5 s t) (P4 - e0) = a6f P4 P5 * (s - 1) * lamf P3 P4 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring
theorem Nka_54 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (P4 - P5) (P4 - e0) = -A1f P3 P4 P5 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

theorem Nal_53 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (P3 - P5) (wf P3 P4 P5 s t) (P4 - e0) = a6f P4 P5 * (1 - s) * lamf P3 P4 * (t - 1) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring
theorem Nka_53 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (P3 - P5) (P4 - e0) = (t - 1) * A1f P3 P4 P5 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

/-! The five facts (frame level, vectors `P3 P4 P5`, `G` symmetric). -/

/-- `z3 < z4`: all three numerators are products. -/
theorem tailK1_z34 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (hs1 : s < 1) (ha6 : 0 < a6f P4 P5)
    (hlam : 0 < lamf P3 P4) (hA1 : 0 < A1f P3 P4 P5) (hkW : 0 < kWf P3 P4)
    (hd4 : 0 < d4f P3 P4) (hS : 0 < Sf P3 P4 P5)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    (G *ᵥ (P4 - e0)) ⬝ᵥ P3 < (G *ᵥ (P4 - e0)) ⬝ᵥ P4 := by
  have h := tailK1_cone G hGs hx (P4 - P3) (tailK1_D0_neg hx hd4 hkW ht hlam hS) ht.le hlam.le
    (by rw [Nal_34 hx]; nlinarith [mul_pos (mul_pos (mul_pos ha6 ht) (sub_pos.2 hs1)) hlam])
    (by rw [Nka_34 hx]; nlinarith [mul_pos ht hA1])
    (by rw [Nc0_34 hx]; nlinarith [mul_pos (mul_pos hd4 (sub_pos.2 hs1)) hkW])
    hR3A hR3Q hE1 hpd
  rw [dotProduct_sub] at h
  linarith

/-- `z2 < z3`; the numerator `N_al` (= `-t d4 a2 + lam (1-s)(-g)`, a competition) is a hypothesis. -/
theorem tailK1_z23 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (hr0 : 0 < P3 2)
    (hlam : 0 < lamf P3 P4) (hkW : 0 < kWf P3 P4)
    (hd4 : 0 < d4f P3 P4) (hS : 0 < Sf P3 P4 P5)
    (hN_al : dt (P3 - e2) (wf P3 P4 P5 s t) (P4 - e0) ≤ 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    (G *ᵥ (P4 - e0)) ⬝ᵥ e2 < (G *ᵥ (P4 - e0)) ⬝ᵥ P3 := by
  have h := tailK1_cone G hGs hx (P3 - e2) (tailK1_D0_neg hx hd4 hkW ht hlam hS) ht.le hlam.le
    hN_al
    (by rw [Nka_23 hx]; nlinarith [mul_pos hr0 hlam])
    (by rw [Nc0_23 hx]; nlinarith [mul_pos hr0 (pow_pos hd4 2)])
    hR3A hR3Q hE1 hpd
  rw [dotProduct_sub] at h
  linarith

/-- `z2 < z4`; the numerator `N_c0` (`d4 *` a 21-term quintic, a competition) is a hypothesis. -/
theorem tailK1_z24 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (hs1 : s < 1) (hc : 0 < P4 2) (hd0 : 0 < d0f P3)
    (ha2 : 0 < a2f P4 P5) (hb2 : b2f P4 < 0)
    (hlam : 0 < lamf P3 P4) (hkW : 0 < kWf P3 P4)
    (hd4 : 0 < d4f P3 P4) (hS : 0 < Sf P3 P4 P5)
    (hN_c0 : dt (vAf P3) (wf P3 P4 P5 s t) (P4 - e2) < 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    (G *ᵥ (P4 - e0)) ⬝ᵥ e2 < (G *ᵥ (P4 - e0)) ⬝ᵥ P4 := by
  have h := tailK1_cone G hGs hx (P4 - e2) (tailK1_D0_neg hx hd4 hkW ht hlam hS) ht.le hlam.le
    (by
      rw [Nal_24 hx]
      nlinarith [mul_pos (mul_pos ht hd4) ha2,
        mul_pos (mul_pos hlam (sub_pos.2 hs1)) (neg_pos.2 hb2)])
    (by rw [Nka_24 hx]; nlinarith [mul_pos hc hd0])
    hN_c0 hR3A hR3Q hE1 hpd
  rw [dotProduct_sub] at h
  linarith

/-- `z5 < z4`; `N_c0` (528 terms, a competition) is a hypothesis. -/
theorem tailK1_z54 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (hs1 : s < 1) (ha6 : 0 < a6f P4 P5)
    (hlam : 0 < lamf P3 P4) (hA1 : 0 < A1f P3 P4 P5) (hkW : 0 < kWf P3 P4)
    (hd4 : 0 < d4f P3 P4) (hS : 0 < Sf P3 P4 P5)
    (hN_c0 : dt (vAf P3) (wf P3 P4 P5 s t) (P4 - P5) < 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    (G *ᵥ (P4 - e0)) ⬝ᵥ P5 < (G *ᵥ (P4 - e0)) ⬝ᵥ P4 := by
  have h := tailK1_cone G hGs hx (P4 - P5) (tailK1_D0_neg hx hd4 hkW ht hlam hS) ht.le hlam.le
    (by rw [Nal_54 hx]; nlinarith [mul_pos (mul_pos ha6 (sub_pos.2 hs1)) hlam])
    (by rw [Nka_54 hx]; linarith)
    hN_c0 hR3A hR3Q hE1 hpd
  rw [dotProduct_sub] at h
  linarith

/-- `z5 < z3` on the cell `t < 1` (bonus); `N_c0` (592 terms) is a hypothesis. -/
theorem tailK1_z53 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (ht1 : t < 1) (hs1 : s < 1) (ha6 : 0 < a6f P4 P5)
    (hlam : 0 < lamf P3 P4) (hA1 : 0 < A1f P3 P4 P5) (hkW : 0 < kWf P3 P4)
    (hd4 : 0 < d4f P3 P4) (hS : 0 < Sf P3 P4 P5)
    (hN_c0 : dt (vAf P3) (wf P3 P4 P5 s t) (P3 - P5) < 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    (G *ᵥ (P4 - e0)) ⬝ᵥ P5 < (G *ᵥ (P4 - e0)) ⬝ᵥ P3 := by
  have h := tailK1_cone G hGs hx (P3 - P5) (tailK1_D0_neg hx hd4 hkW ht hlam hS) ht.le hlam.le
    (by
      rw [Nal_53 hx]
      nlinarith [mul_pos (mul_pos (mul_pos ha6 (sub_pos.2 hs1)) hlam) (sub_pos.2 ht1)])
    (by rw [Nka_53 hx]; nlinarith [mul_pos (sub_pos.2 ht1) hA1])
    hN_c0 hR3A hR3Q hE1 hpd
  rw [dotProduct_sub] at h
  linarith

/-! I1, I2 (REPORT426): `z0 < z1` and `z1 < z3` with `x1 = 0`, so `z1 = 0`. -/

theorem dot_zero_vec (v : Fin 3 → ℝ) : v ⬝ᵥ (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- (I1) `z1 - z0 = (1-a) g00 + b (-g01) + c (-g02)`. -/
theorem tailK1_I1 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (P4 : Fin 3 → ℝ)
    (ha : P4 0 < 1) (hb : 0 < P4 1) (hc : 0 < P4 2) (hg00 : 0 < G 0 0)
    (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0) :
    (G *ᵥ (P4 - e0)) ⬝ᵥ e0 < 0 := by
  have e : (G *ᵥ (P4 - e0)) ⬝ᵥ e0 = -((1 - P4 0) * G 0 0 + P4 1 * (-G 0 1) + P4 2 * (-G 0 2)) := by
    rw [mulDot G hGs]
    simp only [bil, e0, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e]
  nlinarith [mul_pos (sub_pos.2 ha) hg00, mul_nonneg hb.le (neg_nonneg.2 h01),
    mul_nonneg hc.le (neg_nonneg.2 h02)]

/-- (I2) `c W z3 = (qc - rb) R3A + r W |u|^2 + (a-1) Lam g00 + (-b Lam)(-g01) + (-c Lam)(-g02)`. -/
theorem tailK1_I2_id (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (P3 P4 : Fin 3 → ℝ) :
    P4 2 * Wf P3 * ((G *ᵥ (P4 - e0)) ⬝ᵥ P3) =
      (P3 1 * P4 2 - P3 2 * P4 1) * R3Af G P3 P4 +
      P3 2 * Wf P3 * ((G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) +
      (P4 0 - 1) * Lamf P3 P4 * G 0 0 + (-(P4 1 * Lamf P3 P4)) * (-G 0 1) +
      (-(P4 2 * Lamf P3 P4)) * (-G 0 2) := by
  simp only [R3Af, mulDot G hGs, bil]
  fe
  ring

theorem tailK1_I2 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (P3 P4 : Fin 3 → ℝ)
    (ha : P4 0 < 1) (hb : 0 < P4 1) (hc : 0 < P4 2) (hr : 0 < P3 2) (hW : 0 < Wf P3)
    (hqc : 0 < P3 1 * P4 2 - P3 2 * P4 1) (hLam : Lamf P3 P4 < 0)
    (hg00 : 0 < G 0 0) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    0 < (G *ᵥ (P4 - e0)) ⬝ᵥ P3 := by
  have hid := tailK1_I2_id G hGs P3 P4
  have hcW : 0 < P4 2 * Wf P3 := mul_pos hc hW
  have h1 : 0 ≤ (P3 1 * P4 2 - P3 2 * P4 1) * R3Af G P3 P4 := mul_nonneg hqc.le hR3A
  have h2 : 0 < P3 2 * Wf P3 * ((G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) := mul_pos (mul_pos hr hW) hpd
  have h3 : 0 ≤ (P4 0 - 1) * Lamf P3 P4 * G 0 0 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hLam.le) hg00.le
  have h4 : 0 ≤ (-(P4 1 * Lamf P3 P4)) * (-G 0 1) :=
    mul_nonneg (by nlinarith [mul_pos hb (neg_pos.2 hLam)]) (neg_nonneg.2 h01)
  have h5 : 0 ≤ (-(P4 2 * Lamf P3 P4)) * (-G 0 2) :=
    mul_nonneg (by nlinarith [mul_pos hc (neg_pos.2 hLam)]) (neg_nonneg.2 h02)
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hcW.le (neg_nonneg.2 hn)]

/-! ## x level: `Y : Fin 7 → Fin 3 → ℝ` with `Facts Y s t`.  Rows in landed form. -/

theorem det_eq_dt (x y z : Fin 3 → ℝ) : (Matrix.of ![x, y, z]).det = dt x y z := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val, dt]
  ring

theorem d4_eq (P3 P4 : Fin 3 → ℝ) : dt (P3 - e2) (e6 - e2) (P4 - e2) = d4f P3 P4 := by
  fe; ring

theorem facts_hxx {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Hx3 (Y 3) (Y 4) (Y 5) s t := by
  have h := H.hx3
  rw [H.hY0] at h
  exact h

theorem facts_a6x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : 0 < a6f (Y 4) (Y 5) := by
  have h := H.a6
  rw [det_eq_dt, H.hY0, H.hY6] at h
  exact h

theorem facts_a2x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : 0 < a2f (Y 4) (Y 5) := by
  have h := H.a2
  rw [det_eq_dt, H.hY0, H.hY2] at h
  exact h

theorem facts_b2x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : b2f (Y 4) < 0 := by
  have h := H.b2
  rw [det_eq_dt, H.hY0, H.hY2, H.hY6] at h
  exact h

theorem facts_d0x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : 0 < d0f (Y 3) := by
  have h := H.d0
  rw [det_eq_dt, H.hY0, H.hY2, H.hY6] at h
  exact h

theorem facts_d4x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : 0 < d4f (Y 3) (Y 4) := by
  have h := H.d4
  rw [det_eq_dt, H.hY2, H.hY6, d4_eq] at h
  exact h

theorem tailK1_D0_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    D0f (Y 3) (Y 4) (Y 5) s t =
      -(d4f (Y 3) (Y 4) * kWf (Y 3) (Y 4) + t * lamf (Y 3) (Y 4) * Sf (Y 3) (Y 4) (Y 5)) :=
  tailK1_D0 (facts_hxx H)

theorem tailK1_basis_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (v : Fin 3 → ℝ) :
    D0f (Y 3) (Y 4) (Y 5) s t * ((G *ᵥ (Y 4 - Y 0)) ⬝ᵥ v) =
      dt v (wf (Y 3) (Y 4) (Y 5) s t) (Y 4 - Y 0) * R3Af G (Y 3) (Y 4) +
      dt (vAf (Y 3)) v (Y 4 - Y 0) * (t * R3Qf G (Y 3) (Y 4) (Y 5) + lamf (Y 3) (Y 4) * E1f G (Y 3) (Y 4)) +
      dt (vAf (Y 3)) (wf (Y 3) (Y 4) (Y 5) s t) v * ((G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) := by
  rw [H.hY0]
  exact tailK1_basis G hGs (facts_hxx H) v

/-- (x level) `z3 < z4`.  Hypotheses beyond `Facts`: `s < 1`, `lam > 0`, `A1 > 0`, `kW - bp > 0`,
`S > 0`, rows `R3A, R3Q, E1 >= 0`, `|u|_G^2 > 0`. -/
theorem tailK1_z34_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (hs1 : s < 1)
    (hlam : 0 < lamf (Y 3) (Y 4)) (hA1 : 0 < A1f (Y 3) (Y 4) (Y 5)) (hkW : 0 < kWf (Y 3) (Y 4))
    (hS : 0 < Sf (Y 3) (Y 4) (Y 5))
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hR3Q : 0 ≤ (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4))
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) :
    (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 3 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 4 := by
  rw [H.hY0] at hR3A hR3Q hpd
  rw [H.hY6] at hE1
  rw [H.hY0]
  exact tailK1_z34 G hGs (facts_hxx H) H.ht hs1 (facts_a6x H) hlam hA1 hkW (facts_d4x H) hS hR3A hR3Q hE1 hpd

/-- (x level) `z2 < z3`; `hN_al` is the competition numerator
`-t d4 a2 + lam (1-s)(-g) <= 0`. -/
theorem tailK1_z23_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G)
    (hlam : 0 < lamf (Y 3) (Y 4)) (hkW : 0 < kWf (Y 3) (Y 4)) (hS : 0 < Sf (Y 3) (Y 4) (Y 5))
    (hN_al : dt (Y 3 - Y 2) (wf (Y 3) (Y 4) (Y 5) s t) (Y 4 - Y 0) ≤ 0)
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hR3Q : 0 ≤ (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4))
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) :
    (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 2 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 3 := by
  rw [H.hY0] at hR3A hR3Q hpd hN_al
  rw [H.hY6] at hE1
  rw [H.hY0, H.hY2] at *
  exact tailK1_z23 G hGs (facts_hxx H) H.ht H.p32 hlam hkW (facts_d4x H) hS hN_al hR3A hR3Q hE1 hpd

/-- (x level) `z2 < z4`; `hN_c0 : N_c0 < 0` is the competition numerator. -/
theorem tailK1_z24_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (hs1 : s < 1)
    (hlam : 0 < lamf (Y 3) (Y 4)) (hkW : 0 < kWf (Y 3) (Y 4)) (hS : 0 < Sf (Y 3) (Y 4) (Y 5))
    (hN_c0 : dt (vAf (Y 3)) (wf (Y 3) (Y 4) (Y 5) s t) (Y 4 - Y 2) < 0)
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hR3Q : 0 ≤ (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4))
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) :
    (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 2 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 4 := by
  rw [H.hY0] at hR3A hR3Q hpd
  rw [H.hY6] at hE1
  rw [H.hY2] at hN_c0
  rw [H.hY0, H.hY2]
  exact tailK1_z24 G hGs (facts_hxx H) H.ht hs1 H.p42 (facts_d0x H) (facts_a2x H) (facts_b2x H) hlam hkW (facts_d4x H) hS hN_c0 hR3A hR3Q hE1 hpd

/-- (x level) `z5 < z4`; `hN_c0 : N_c0 < 0` is the competition numerator. -/
theorem tailK1_z54_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (hs1 : s < 1)
    (hlam : 0 < lamf (Y 3) (Y 4)) (hA1 : 0 < A1f (Y 3) (Y 4) (Y 5)) (hkW : 0 < kWf (Y 3) (Y 4))
    (hS : 0 < Sf (Y 3) (Y 4) (Y 5))
    (hN_c0 : dt (vAf (Y 3)) (wf (Y 3) (Y 4) (Y 5) s t) (Y 4 - Y 5) < 0)
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hR3Q : 0 ≤ (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4))
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) :
    (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 5 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 4 := by
  rw [H.hY0] at hR3A hR3Q hpd
  rw [H.hY6] at hE1
  rw [H.hY0]
  exact tailK1_z54 G hGs (facts_hxx H) H.ht hs1 (facts_a6x H) hlam hA1 hkW (facts_d4x H) hS hN_c0 hR3A hR3Q hE1 hpd

/-- (x level, bonus) `z5 < z3` on the cell `t < 1`. -/
theorem tailK1_z53_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (ht1 : t < 1) (hs1 : s < 1)
    (hlam : 0 < lamf (Y 3) (Y 4)) (hA1 : 0 < A1f (Y 3) (Y 4) (Y 5)) (hkW : 0 < kWf (Y 3) (Y 4))
    (hS : 0 < Sf (Y 3) (Y 4) (Y 5))
    (hN_c0 : dt (vAf (Y 3)) (wf (Y 3) (Y 4) (Y 5) s t) (Y 3 - Y 5) < 0)
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hR3Q : 0 ≤ (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4))
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) :
    (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 5 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 3 := by
  rw [H.hY0] at hR3A hR3Q hpd
  rw [H.hY6] at hE1
  rw [H.hY0]
  exact tailK1_z53 G hGs (facts_hxx H) H.ht ht1 hs1 (facts_a6x H) hlam hA1 hkW (facts_d4x H) hS hN_c0 hR3A hR3Q hE1 hpd

/-- (x level, I1) `z0 < z1` from `a < 1` and OB01, OB02, `g00 > 0`; no row needed. -/
theorem tailK1_I1_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (ha : Y 4 0 < 1) (hg00 : 0 < G 0 0)
    (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0) :
    (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 1 := by
  rw [H.hY0, H.hY1, dot_zero_vec]
  exact tailK1_I1 G hGs (Y 4) ha H.p41 H.p42 hg00 h01 h02

/-- (x level, I2) `z1 < z3` from `a < 1`, `W > 0`, `qc > rb`, `Lam < 0`, OB01, OB02, `g00 > 0`,
row `R3A >= 0`, `|u|^2 > 0`. -/
theorem tailK1_I2_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (ha : Y 4 0 < 1)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hqc : 0 < Y 3 1 * Y 4 2 - Y 3 2 * Y 4 1)
    (hLam : Lamf (Y 3) (Y 4) < 0) (hg00 : 0 < G 0 0) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0)
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) :
    (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 1 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ Y 3 := by
  rw [H.hY0] at hR3A hpd
  rw [H.hY0, H.hY1, dot_zero_vec]
  exact tailK1_I2 G hGs (Y 3) (Y 4) ha H.p41 H.p42 H.p32 hW hqc hLam hg00 h01 h02 hR3A hpd

/-! ## Satisfiability: K1 shape `s208tailP3023_001203` (a < 1, t > 1) and an exact PD `G`. -/

noncomputable def YK1 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![21986397317/25000000000, 5449922157/5000000000, 27806460581/125000000000],
    ![966911/1000000, 18257/1000000, 445307/500000],
    ![906641/1000000, 896257/1000000, 18487/1000000], ![0, 0, 1]]

lemma facts_K1 : Facts YK1 (14039/62500) (151447/125000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [YK1] <;> (try norm_num))
  | (simp [YK1, Matrix.det_fin_three]; try norm_num)

noncomputable def GK1 : Matrix (Fin 3) (Fin 3) ℝ := !![6/5, -3/20, 0; -3/20, 8, 0; 0, 0, 9/5]

theorem GK1_symm : GK1ᵀ = GK1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [GK1]

macro "ex" : tactic => `(tactic| ((try simp [GK1, YK1, lamf, d4f, Wf, A1f, kWf, Sf, Lamf, dt, vAf, wf, e0, e2, e6,
  Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> norm_num))

theorem tailK1_z34_ex :
    (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 3 < (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 4 := by
  refine tailK1_z34_x facts_K1 GK1 GK1_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ex

theorem tailK1_z23_ex :
    (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 2 < (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 3 := by
  refine tailK1_z23_x facts_K1 GK1 GK1_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ex

theorem tailK1_z24_ex :
    (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 2 < (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 4 := by
  refine tailK1_z24_x facts_K1 GK1 GK1_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ex

theorem tailK1_z54_ex :
    (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 5 < (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 4 := by
  refine tailK1_z54_x facts_K1 GK1 GK1_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ex

theorem tailK1_I1_ex :
    (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 0 < (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 1 := by
  refine tailK1_I1_x facts_K1 GK1 GK1_symm ?_ ?_ ?_ ?_ <;> ex

theorem tailK1_I2_ex :
    (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 1 < (GK1 *ᵥ (YK1 4 - YK1 0)) ⬝ᵥ YK1 3 := by
  refine tailK1_I2_x facts_K1 GK1 GK1_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ex

end Minimality.TailK1Facts
