module

public import Minimality.Type29Extent

/-!
# Type 29: one certificate from the three 4-rims 0143, 1235, 1435
`RimCertL`: twelve views (one per row of the three rims), each in its closed sign cone; for each cone a strict member or
four zero views; the sum of the twelve rows (in the corner frame `U, B, C`) has diagonal coefficients `>= 0` (one `> 0`)
and off-diagonal coefficients `<= 0`.  `rim_cert_false`: a Nopert with OB6 has no such certificate.
One view per row is enough: the rows are linear in the view and the cones are convex, so several rows of one kind add up to one.
The statement is satisfiable: nopert229 tools/stage29/RimCertExample.lean has explicit witnesses (kept out of the build, about a minute).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.ArcView
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp

namespace Minimality.H29.RimCerts

/-- Signs of the facings `f0..f8` on the cones 0143, 1235, 1435 (V-sense; these are the Lean views `Y`). -/
def rimSgn : Fin 3 → Fin 9 → ℝ :=
  ![![-1, 1, -1, 1, -1, 1, -1, 1, 1], ![-1, -1, -1, -1, 1, 1, 1, 1, 1], ![-1, -1, -1, -1, -1, 1, -1, 1, 1]]

/-- The closed cone: `sigma_i * f_i(v) >= 0`. -/
def ConeW (σ : Fin 9 → ℝ) (a b h c e k s t : ℝ) (v : Fin 3 → ℝ) : Prop :=
  ∀ i, 0 ≤ σ i * ffp a b h c e k s t (v 0) (v 1) (v 2) i
/-- The open cone. -/
def ConeS (σ : Fin 9 → ℝ) (a b h c e k s t : ℝ) (v : Fin 3 → ℝ) : Prop :=
  ∀ i, 0 < σ i * ffp a b h c e k s t (v 0) (v 1) (v 2) i

/-- The four rows `z_i <= z_j` of each rim, as pairs `(i, j)`: `<x_i, Y> <= <x_j, Y>`. -/
def rimPair : Fin 3 → Fin 4 → Fin 7 × Fin 7 :=
  ![![(1, 0), (1, 4), (3, 0), (3, 4)], ![(2, 1), (2, 3), (5, 1), (5, 3)], ![(1, 4), (1, 5), (3, 4), (3, 5)]]

/-- Coordinates of `x_k - x_1` in `P = x4 - x1`, `Q = x5 - x1`, `R = x3 - x1`. -/
def rimCpt (a b h c e k s t : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![-a, b, h], ![0, 0, 0], ![-c, -e, k], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![s, t, 0]]

/-- Coordinates in `P, Q, R` of `x_j - x_i`. -/
def diffv (a b h c e k s t : ℝ) (pr : Fin 7 × Fin 7) : Fin 3 → ℝ :=
  fun m => rimCpt a b h c e k s t pr.2 m - rimCpt a b h c e k s t pr.1 m

/-- `S (p P + q Q + r R) = fU U + fB B + fC C` for `S = s + t - 1`, `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`. -/
def fU (s t : ℝ) (w : Fin 3 → ℝ) : ℝ := (s + t - 1) * w 2
def fB (s t : ℝ) (w : Fin 3 → ℝ) : ℝ := -((1 - t) * w 0 + s * w 1 + s * w 2)
def fC (s t : ℝ) (w : Fin 3 → ℝ) : ℝ := -(t * w 0 + (1 - s) * w 1 + t * w 2)

/-- The coefficients (on `UU, BB, CC, UB, UC, BC`) of the row `(i, j)` at the view `v`. -/
def rimRowC (a b h c e k s t : ℝ) (pr : Fin 7 × Fin 7) (v : Fin 3 → ℝ) : Fin 6 → ℝ :=
  lfc (fU s t (diffv a b h c e k s t pr)) (fB s t (diffv a b h c e k s t pr)) (fC s t (diffv a b h c e k s t pr))
    (fU s t v) (fB s t v) (fC s t v)

/-- The total coefficient `k` of the twelve rows. -/
def rimSum (a b h c e k s t : ℝ) (V : Fin 3 → Fin 4 → Fin 3 → ℝ) (j : Fin 6) : ℝ :=
  ∑ m : Fin 3, ∑ i : Fin 4, rimRowC a b h c e k s t (rimPair m i) (V m i) j

/-- **The certificate.** -/
def RimCertL (a b h c e k s t : ℝ) : Prop :=
  ∃ (V : Fin 3 → Fin 4 → Fin 3 → ℝ) (I : Fin 3 → Fin 3 → ℝ),
    (∀ m i, ConeW (rimSgn m) a b h c e k s t (V m i)) ∧
    (∀ m, ConeS (rimSgn m) a b h c e k s t (I m) ∨ ∀ i, V m i = 0) ∧
    0 ≤ rimSum a b h c e k s t V 0 ∧ 0 ≤ rimSum a b h c e k s t V 1 ∧ 0 ≤ rimSum a b h c e k s t V 2 ∧
    (0 < rimSum a b h c e k s t V 0 ∨ 0 < rimSum a b h c e k s t V 1 ∨ 0 < rimSum a b h c e k s t V 2) ∧
    rimSum a b h c e k s t V 3 ≤ 0 ∧ rimSum a b h c e k s t V 4 ≤ 0 ∧ rimSum a b h c e k s t V 5 ≤ 0

section geom
variable {x : Fin 7 → ℝ³}

theorem coord (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (j : Fin 7) :
    x j - x 1 = rimCpt a b h c e k s t j 0 • (x 4 - x 1) + rimCpt a b h c e k s t j 1 • (x 5 - x 1)
      + rimCpt a b h c e k s t j 2 • (x 3 - x 1) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L
  fin_cases j
  · have key : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by nf29_vec N
    simpa [rimCpt] using key
  · simp [rimCpt]
  · have key : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by nf29_vec N
    simpa [rimCpt] using key
  · simp [rimCpt]
  · simp [rimCpt]
  · simp [rimCpt]
  · have key : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
    simpa [rimCpt] using key

theorem row_lin (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {i j : Fin 7} {v : Fin 3 → ℝ}
    (hz : ⟪x i, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x j, Y N (v 0) (v 1) (v 2)⟫) :
    lin6 (rimRowC a b h c e k s t (i, j) v) ⟪x 3 - x 6, x 3 - x 6⟫ ⟪x 4 - x 6, x 4 - x 6⟫ ⟪x 5 - x 6, x 5 - x 6⟫
      ⟪x 3 - x 6, x 4 - x 6⟫ ⟪x 3 - x 6, x 5 - x 6⟫ ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := by
  have ci := coord N L i
  have cj := coord N L j
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by
    rw [L.hs, L.ht]; nf29_vec N
  have hU : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have hB : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have hC : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  have := row_frame N (m := s + t - 1) (i := i) (j := j) (v1 := v 0) (v2 := v 1) (v3 := v 2)
    (α := fU s t (diffv a b h c e k s t (i, j))) (β := fB s t (diffv a b h c e k s t (i, j)))
    (γ := fC s t (diffv a b h c e k s t (i, j))) (u := fU s t v) (q := fB s t v) (r := fC s t v)
    (by rw [L.hs, L.ht]; exact hS) hz
    (by
      have e0 : x j - x i = (x j - x 1) - (x i - x 1) := by abel
      rw [← L.hs, ← L.ht, e0, ci, cj, hU, hB, hC]
      simp only [diffv, fU, fB, fC]
      module)
    (by
      unfold Y
      rw [hU, hB, hC]
      simp only [fU, fB, fC]
      module)
  unfold lin6 rimRowC lfc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

lemma sgnNeg {σ f : ℝ} (h : σ = -1) (hv : 0 < σ * f) : f < 0 := by subst h; linarith
lemma sgnPos {σ f : ℝ} (h : σ = 1) (hv : 0 < σ * f) : 0 < f := by subst h; linarith

lemma le_of_pert (A B : ℝ) (h : ∀ ε : ℝ, 0 < ε → A + ε * B ≤ 0) : A ≤ 0 := by
  by_contra hn
  push Not at hn
  have hB : 0 < 2 * (|B| + 1) := by positivity
  have hε : 0 < A / (2 * (|B| + 1)) := div_pos hn hB
  have e : A / (2 * (|B| + 1)) * (2 * (|B| + 1)) = A := by field_simp
  have h1 := h _ hε
  have h2 : A / (2 * (|B| + 1)) * (-|B|) ≤ A / (2 * (|B| + 1)) * B :=
    mul_le_mul_of_nonneg_left (neg_abs_le B) hε.le
  nlinarith [abs_nonneg B]

theorem strict0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn 0) a b h c e k s t v) :
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ := by
  have f0 := sgnNeg (by simp [rimSgn]) (hv 0)
  have f1 := sgnPos (by simp [rimSgn]) (hv 1)
  have f2 := sgnNeg (by simp [rimSgn]) (hv 2)
  have f3 := sgnPos (by simp [rimSgn]) (hv 3)
  have f4 := sgnNeg (by simp [rimSgn]) (hv 4)
  have f5 := sgnPos (by simp [rimSgn]) (hv 5)
  have f6 := sgnNeg (by simp [rimSgn]) (hv 6)
  have f7 := sgnPos (by simp [rimSgn]) (hv 7)
  have f8 := sgnPos (by simp [rimSgn]) (hv 8)
  rw [ffp_5] at f5
  exact rows0143 N hN hb0 0 f5 (Dn_of_p L (Or.inl f0)) (Up_of_p L (Or.inl f1)) (Dn_of_p L (Or.inl f2))
    (Up_of_p L (Or.inl f3)) (Dn_of_p L (Or.inl f4)) (Dn_of_p L (Or.inl f6)) (Up_of_p L (Or.inl f7))
    (Up_of_p L (Or.inl f8))

theorem strict1 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn 1) a b h c e k s t v) :
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ := by
  have f0 := sgnNeg (by simp [rimSgn]) (hv 0)
  have f1 := sgnNeg (by simp [rimSgn]) (hv 1)
  have f2 := sgnNeg (by simp [rimSgn]) (hv 2)
  have f3 := sgnNeg (by simp [rimSgn]) (hv 3)
  have f4 := sgnPos (by simp [rimSgn]) (hv 4)
  have f5 := sgnPos (by simp [rimSgn]) (hv 5)
  have f6 := sgnPos (by simp [rimSgn]) (hv 6)
  have f7 := sgnPos (by simp [rimSgn]) (hv 7)
  have f8 := sgnPos (by simp [rimSgn]) (hv 8)
  rw [ffp_5] at f5
  exact rows1235 N hN ha2 0 f5 (Dn_of_p L (Or.inl f0)) (Dn_of_p L (Or.inl f1)) (Dn_of_p L (Or.inl f2))
    (Dn_of_p L (Or.inl f3)) (Up_of_p L (Or.inl f4)) (Up_of_p L (Or.inl f6)) (Up_of_p L (Or.inl f7))
    (Up_of_p L (Or.inl f8))

theorem strict2 (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn 2) a b h c e k s t v) :
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ := by
  have f0 := sgnNeg (by simp [rimSgn]) (hv 0)
  have f1 := sgnNeg (by simp [rimSgn]) (hv 1)
  have f2 := sgnNeg (by simp [rimSgn]) (hv 2)
  have f3 := sgnNeg (by simp [rimSgn]) (hv 3)
  have f4 := sgnNeg (by simp [rimSgn]) (hv 4)
  have f5 := sgnPos (by simp [rimSgn]) (hv 5)
  have f6 := sgnNeg (by simp [rimSgn]) (hv 6)
  have f7 := sgnPos (by simp [rimSgn]) (hv 7)
  have f8 := sgnPos (by simp [rimSgn]) (hv 8)
  rw [ffp_5] at f5
  exact rows1435 N hN 0 f5 (Dn_of_p L (Or.inl f0)) (Dn_of_p L (Or.inl f1)) (Dn_of_p L (Or.inl f2))
    (Dn_of_p L (Or.inl f3)) (Dn_of_p L (Or.inl f4)) (Dn_of_p L (Or.inl f6)) (Up_of_p L (Or.inl f7))
    (Up_of_p L (Or.inl f8))

theorem strict_rows (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (m : Fin 3) {v : Fin 3 → ℝ}
    (hv : ConeS (rimSgn m) a b h c e k s t v) (i : Fin 4) :
    ⟪x (rimPair m i).1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x (rimPair m i).2, Y N (v 0) (v 1) (v 2)⟫ := by
  fin_cases m
  · obtain ⟨r1, r2, r3, r4⟩ := strict0 N hN hb0 L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict1 N hN ha2 L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict2 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]

lemma ffp_lin (a b h c e k s t : ℝ) (v I : Fin 3 → ℝ) (ε : ℝ) (i : Fin 9) :
    ffp a b h c e k s t (v 0 + ε * I 0) (v 1 + ε * I 1) (v 2 + ε * I 2) i =
      ffp a b h c e k s t (v 0) (v 1) (v 2) i + ε * ffp a b h c e k s t (I 0) (I 1) (I 2) i := by
  fin_cases i <;> simp [ffp] <;> ring

lemma Y_lin (N : NF29 x) (v I : Fin 3 → ℝ) (ε : ℝ) (p : Fin 7) :
    ⟪x p, Y N (v 0 + ε * I 0) (v 1 + ε * I 1) (v 2 + ε * I 2)⟫ =
      ⟪x p, Y N (v 0) (v 1) (v 2)⟫ + ε * ⟪x p, Y N (I 0) (I 1) (I 2)⟫ := by
  simp only [Y, inner_neg_right, inner_add_right, real_inner_smul_right]; ring

theorem weak_rows (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (m : Fin 3) {v I : Fin 3 → ℝ}
    (hI : ConeS (rimSgn m) a b h c e k s t I) (hv : ConeW (rimSgn m) a b h c e k s t v) (i : Fin 4) :
    ⟪x (rimPair m i).1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x (rimPair m i).2, Y N (v 0) (v 1) (v 2)⟫ := by
  have key : ∀ ε : ℝ, 0 < ε →
      (⟪x (rimPair m i).1, Y N (v 0) (v 1) (v 2)⟫ - ⟪x (rimPair m i).2, Y N (v 0) (v 1) (v 2)⟫) +
      ε * (⟪x (rimPair m i).1, Y N (I 0) (I 1) (I 2)⟫ - ⟪x (rimPair m i).2, Y N (I 0) (I 1) (I 2)⟫) ≤ 0 := by
    intro ε hε
    have hS : ConeS (rimSgn m) a b h c e k s t (fun n => v n + ε * I n) := by
      intro j
      have h1 := hv j
      have h2 := hI j
      show 0 < rimSgn m j * ffp a b h c e k s t (v 0 + ε * I 0) (v 1 + ε * I 1) (v 2 + ε * I 2) j
      rw [ffp_lin]
      nlinarith [mul_pos hε h2]
    have := strict_rows N hN ha2 hb0 L m hS i
    simp only [Y_lin] at this
    linarith
  have := le_of_pert _ _ key
  linarith

end geom

/-- The certificate of `RimCertL` for a solid. -/
def RimCert {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  RimCertL (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

section geom2
variable {x : Fin 7 → ℝ³}

/-- **rim_cert_false**: a Nopert with OB6 has no sign certificate from the rims 0143, 1235, 1435. -/
theorem rim_cert_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (R : RimCertL a b h c e k s t) : False := by
  obtain ⟨V, I, hVc, hI, d0, d1, d2, hd, o3, o4, o5⟩ := R
  have hrow : ∀ m i, lin6 (rimRowC a b h c e k s t (rimPair m i) (V m i)) ⟪x 3 - x 6, x 3 - x 6⟫
      ⟪x 4 - x 6, x 4 - x 6⟫ ⟪x 5 - x 6, x 5 - x 6⟫ ⟪x 3 - x 6, x 4 - x 6⟫ ⟪x 3 - x 6, x 5 - x 6⟫
      ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := by
    intro m i
    have hz : ⟪x (rimPair m i).1, Y N (V m i 0) (V m i 1) (V m i 2)⟫ ≤
        ⟪x (rimPair m i).2, Y N (V m i 0) (V m i 1) (V m i 2)⟫ := by
      rcases hI m with hs | h0
      · exact weak_rows N hN ha2 hb0 L m hs (hVc m i) i
      · have : V m i = 0 := h0 i
        rw [this]
        simp [Y]
    exact row_lin N L hz
  have inj : ∀ p : Fin 7, p ≠ 6 → 0 < ⟪x p - x 6, x p - x 6⟫ := fun p hp =>
    real_inner_self_pos.2 (sub_ne_zero.2 (fun h => hp (N.inj h)))
  obtain ⟨o1, o2, o3'⟩ := hOB
  refine cert_general_le (univ : Finset (Fin 3 × Fin 4))
    (fun z => rimRowC a b h c e k s t (rimPair z.1 z.2) (V z.1 z.2)) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun z _ => hrow z.1 z.2) (inj 3 (by decide)) (inj 4 (by decide))
    (inj 5 (by decide)) o1 o2 o3' ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp only [one_mul, Fintype.sum_prod_type] <;> assumption

end geom2


/-! ### Wiring -/

open Minimality.H29.Extent in
/-- The open statement `StageGOpen29N` with the extra hypothesis `¬ RimCert N`. -/
def StageGOpen29O : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ RimCert N → False

open Minimality.H29.Extent in
theorem stageGOpen29N_of_O (hO : StageGOpen29O) : StageGOpen29N := by
  intro x N hI hS hA hW hC hT ht ha hR hE
  by_cases hX : RimCert N
  · have hD := hS.1.1.stageGDomain
    exact rim_cert_false N hI hD.ha2 hD.hb0 hD.hOB (a := -N.a0) (b := N.b0) (h := N.h0) (c := -N.a2)
      (e := -N.b2) (k := N.h2) (s := N.s) (t := N.t) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hX
  · exact hO hI hS hA hW hC hT ht ha hR hE hX

end Minimality.H29.RimCerts
