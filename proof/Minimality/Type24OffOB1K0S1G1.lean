module

public import Minimality.Type24OffOB1K0S1Split

/-!
# Type24OffOB1K0S1G1

K0 tie stratum s = 1 at vmGa x = 1: frame coordinates of x1 (k0s1g1_x1: 0 < q < r <= 1, 1 - (r - q) < p < 1) and three Split letters, H (cycle 0 1 2 3 4, region A <= B, 2 A d <= C (s - d)), K (cycle 0 1 6 3 5, B <= A, B (s + d) <= C (s - d)), Q (quadrilateral 0 2 3 4, the rest; explicit view in two cases, four anchors), with s = r - q, d = 1 - p (RISK-OFFOB1-1201 K0 TIE s = 1, g = 1).  k0s1_closeAll closes the whole tie stratum t = 1, k0DK = 0, s = 1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec

/-! K0 tie s = 1, g = 1.  Frame at x4: x0 = (1,0,0), x3 = (0,1,0), x6 = (0,0,1), x5 = (1,1,0), x2 = (1,1,1), x1 = (p,q,r).
Notation (s = r - q, d = 1 - p): region of x1 0 < q < r <= 1, 1 - s < p < 1 (so 0 < d < s).  Facet covectors (u-coordinates):
f0 (s,-d,d), f1 (q,-(p+r-1),q), f5 ((1-r),-(1-r),(p-q)), others as in k0s1_f*. -/

section G1
variable {x : Fin 7 → ℝ³}

/-- Facet covectors of the three facets at vertex 1, in terms of the frame coordinates `(p, q, r)` of `x 1`. -/
def G1Fac (F : S0xFac 9 s0x_S24 x) (p q r : ℝ) : Prop :=
  ∃ l0 l1 l5 : ℝ, 0 < l0 ∧ 0 < l1 ∧ 0 < l5 ∧
    (∀ u0 u1 u2 : ℝ, ⟪F.N 0, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ =
        l0 * ((r - q) * u0 - (1 - p) * u1 + (1 - p) * u2)) ∧
    (∀ u0 u1 u2 : ℝ, ⟪F.N 1, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ =
        l1 * (q * u0 - (p + r - 1) * u1 + q * u2)) ∧
    (∀ u0 u1 u2 : ℝ, ⟪F.N 5, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ =
        l5 * ((1 - r) * u0 - (1 - r) * u1 + (p - q) * u2))

/-- The three regions of the cover (`s = r - q`, `d = 1 - p`). -/
def G1RegH (p q r A B C : ℝ) : Prop := A ≤ B ∧ 2 * A * (1 - p) ≤ C * ((r - q) - (1 - p))
def G1RegK (p q r A B C : ℝ) : Prop := B ≤ A ∧ B * ((r - q) + (1 - p)) ≤ C * ((r - q) - (1 - p))
def G1RegQ (p q r A B C : ℝ) : Prop :=
  ¬ G1RegH p q r A B C ∧ ¬ G1RegK p q r A B C

/-- The three regions cover everything (`G1RegQ` is the complement of the other two; the content is that `G1RegQ` is exactly
`C (s - d) < max (2 A d, B (s + d))` up to the order of `A, B`). -/
private theorem k0s1g1_Q_iff (p q r A B C : ℝ) :
    G1RegQ p q r A B C ↔
      ((A < B ∧ C * ((r - q) - (1 - p)) < 2 * A * (1 - p)) ∨
       (B < A ∧ C * ((r - q) - (1 - p)) < B * ((r - q) + (1 - p))) ∨
       (A = B ∧ C * ((r - q) - (1 - p)) < 2 * A * (1 - p) ∧
          C * ((r - q) - (1 - p)) < B * ((r - q) + (1 - p)))) := by
  unfold G1RegQ G1RegH G1RegK
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy A B with h | h | h
    · left; refine ⟨h, ?_⟩; by_contra hc; exact h1 ⟨h.le, not_lt.1 hc⟩
    · right; right
      refine ⟨h, ?_, ?_⟩
      · by_contra hc; exact h1 ⟨h.le, not_lt.1 hc⟩
      · by_contra hc; exact h2 ⟨h.ge, not_lt.1 hc⟩
    · right; left; refine ⟨h, ?_⟩; by_contra hc; exact h2 ⟨h.le, not_lt.1 hc⟩
  · rintro (⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc, hc'⟩)
    · exact ⟨fun ⟨_, h2⟩ => absurd hc (not_lt.2 h2), fun ⟨h2, _⟩ => absurd h (not_lt.2 h2)⟩
    · exact ⟨fun ⟨h2, _⟩ => absurd h (not_lt.2 h2), fun ⟨_, h2⟩ => absurd hc (not_lt.2 h2)⟩
    · exact ⟨fun ⟨_, h2⟩ => absurd hc (not_lt.2 h2), fun ⟨_, h2⟩ => absurd hc' (not_lt.2 h2)⟩

/-! Frame helpers for the `g = 1` cells. -/

private theorem g1_div (a b : ℝ) (hb : 0 < b) : ∃ l : ℝ, l * b = a := ⟨a / b, div_mul_cancel₀ a hb.ne'⟩

private theorem g1_kappa (e a s8 s : ℝ) (he : 0 < e) (ha : 0 < a) (h8 : 0 < s8) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ κ < e ∧ a * κ < s8 ∧ a * κ < s := by
  have hW : 0 < 1 / e + a / s8 + a / s := by positivity
  have h1 : e * (1 / e) = 1 := by field_simp
  have h2 : s8 * (a / s8) = a := by field_simp
  have h3 : s * (a / s) = a := by field_simp
  have p1 : 0 < e * (a / s8) := mul_pos he (div_pos ha h8)
  have p2 : 0 < e * (a / s) := mul_pos he (div_pos ha hs)
  have p3 : 0 < s8 * (1 / e) := mul_pos h8 (by positivity)
  have p4 : 0 < s8 * (a / s) := mul_pos h8 (div_pos ha hs)
  have p5 : 0 < s * (1 / e) := mul_pos hs (by positivity)
  have p6 : 0 < s * (a / s8) := mul_pos hs (div_pos ha h8)
  refine ⟨1 / (1 / e + a / s8 + a / s), by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hW]; linarith only [h1, p1, p2]
  · rw [mul_one_div, div_lt_iff₀ hW]; linarith only [h2, p3, p4]
  · rw [mul_one_div, div_lt_iff₀ hW]; linarith only [h3, p5, p6]

def g1V0 (p : ℝ) : Fin 7 → ℝ := ![1, p, 1, 0, 0, 1, 0]
def g1V1 (q : ℝ) : Fin 7 → ℝ := ![0, q, 1, 1, 0, 1, 0]
def g1V2 (r : ℝ) : Fin 7 → ℝ := ![0, r, 1, 0, 0, 0, 1]
def g1cH : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def g1cK : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def g1PatH : Fin 9 → Bool := fun t => decide (t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 6)
def g1PatK : Fin 9 → Bool := fun t => decide (t = 0 ∨ t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 7)

private theorem g1_zm5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
private theorem g1_fin7 : ∀ v : Fin 7, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by decide
private theorem g1_fin9 : ∀ t : Fin 9, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
  decide
private theorem g1_s1 : (1 : ZMod 5) + 1 = 2 := rfl
private theorem g1_s2 : (2 : ZMod 5) + 1 = 3 := rfl
private theorem g1_s3 : (3 : ZMod 5) + 1 = 4 := rfl
private theorem g1_s4 : (4 : ZMod 5) + 1 = 0 := rfl

/-- Sign pattern of a facet value. -/
abbrev G1Sg (b : Bool) (E : ℝ) : Prop := (b = true → 0 < E) ∧ (b = false → E < 0)

private theorem g1_sg {b : Bool} {k E v : ℝ} (hk : 0 < k) (hv : v = k * E) (h : G1Sg b E) :
    (b = true → 0 < v) ∧ (b = false → v < 0) :=
  ⟨fun hb => hv ▸ mul_pos hk (h.1 hb), fun hb => hv ▸ mul_neg_of_pos_of_neg hk (h.2 hb)⟩

/-- The Split rows of a cycle `c` on the vertices of the frame `x4 = 0`, `(p, q, r)` for `x1`. -/
def G1Rows (A B C p q r : ℝ) (c : ZMod 5 → Fin 7) (u0 u1 u2 : ℝ) (a cc : ZMod 5) (σ' : ℝ) : Prop :=
  ∀ i j : ZMod 5, i ≠ a → (j = i ∨ j = i + 1) → j ≠ cc →
    0 < σ' * ((A * (g1V0 p (c j) - g1V0 p (c cc)) * u0 + B * (g1V1 q (c j) - g1V1 q (c cc)) * u1 +
        C * (g1V2 r (c j) - g1V2 r (c cc)) * u2) *
      ((g1V0 p (c (i + 1)) - g1V0 p (c i)) *
          ((g1V1 q (c (a + 1)) - g1V1 q (c a)) * u2 - (g1V2 r (c (a + 1)) - g1V2 r (c a)) * u1) -
        (g1V1 q (c (i + 1)) - g1V1 q (c i)) *
          ((g1V0 p (c (a + 1)) - g1V0 p (c a)) * u2 - (g1V2 r (c (a + 1)) - g1V2 r (c a)) * u0) +
        (g1V2 r (c (i + 1)) - g1V2 r (c i)) *
          ((g1V0 p (c (a + 1)) - g1V0 p (c a)) * u1 - (g1V1 q (c (a + 1)) - g1V1 q (c a)) * u0)))

/-- The generic `g = 1` cell: a cycle, a pattern, a view, rows and facet signs give an open-cell split. -/
private theorem g1_core (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hDK0 : k0DK x = 0)
    (hg1 : vmGa x = 1)
    (p q r : ℝ) (hx1 : x 1 = x 4 + (p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4)))
    (hf : G1Fac F p q r) (A B C : ℝ) (hAd : vmA x = A) (hBd : vmB x = B) (hCd : vmC x = C)
    (c : ZMod 5 → Fin 7) (pat : Fin 9 → Bool) (hcinj : Function.Injective c)
    (hcyc : S0xCycOK s0x_S24 c pat) (u0 u1 u2 : ℝ) (a cc : ZMod 5) (σ' : ℝ)
    (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (hrows : G1Rows A B C p q r c u0 u1 u2 a cc σ')
    (hs0 : G1Sg (pat 0) ((r - q) * u0 - (1 - p) * u1 + (1 - p) * u2))
    (hs1 : G1Sg (pat 1) (q * u0 - (p + r - 1) * u1 + q * u2))
    (hs2 : G1Sg (pat 2) u0) (hs3 : G1Sg (pat 3) (-u2)) (hs4 : G1Sg (pat 4) (-u1))
    (hs5 : G1Sg (pat 5) ((1 - r) * u0 - (1 - r) * u1 + (p - q) * u2))
    (hs6 : G1Sg (pat 6) u1) (hs7 : G1Sg (pat 7) (-u0 + u1 + u2)) (hs8 : G1Sg (pat 8) (-u0)) :
    OpenCellSplit F := by
  obtain ⟨hbe, hal, hg0, v5, v2⟩ := k0s1_pre F hkJ hc hRA hdec hB3 hDK0
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  obtain ⟨l0, l1, l5, hl0, hl1, hl5, f0, f1, f5⟩ := hf
  obtain ⟨P2, hP2, f2⟩ := k0s1_f2 F hc hRA hdec hbe hal hg0
  obtain ⟨c3, hc3, f3⟩ := k0s1_f3 F
  obtain ⟨b4, hb4, f4⟩ := k0s1_f4 F
  obtain ⟨P6, hP6, f6⟩ := k0s1_f6 F hc hRA hdec hbe hal hg0
  obtain ⟨P7, hP7, f7⟩ := k0s1_f7 F hc hRA hdec hbe hal
  obtain ⟨c8, hc8, f8⟩ := k0s1_f8 F
  rw [hg1] at v2
  have hXv : ∀ v : Fin 7, x v = x 4 + (g1V0 p v • (x 0 - x 4) + g1V1 q v • (x 3 - x 4) +
      g1V2 r v • (x 6 - x 4)) := by
    intro v
    rcases g1_fin7 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show g1V0 p 0 = 1 from rfl, show g1V1 q 0 = 0 from rfl, show g1V2 r 0 = 0 from rfl]; module
    · rw [show g1V0 p 1 = p from rfl, show g1V1 q 1 = q from rfl, show g1V2 r 1 = r from rfl]; exact hx1
    · rw [show g1V0 p 2 = 1 from rfl, show g1V1 q 2 = 1 from rfl, show g1V2 r 2 = 1 from rfl]
      linear_combination (norm := module) v2
    · rw [show g1V0 p 3 = 0 from rfl, show g1V1 q 3 = 1 from rfl, show g1V2 r 3 = 0 from rfl]; module
    · rw [show g1V0 p 4 = 0 from rfl, show g1V1 q 4 = 0 from rfl, show g1V2 r 4 = 0 from rfl]; module
    · rw [show g1V0 p 5 = 1 from rfl, show g1V1 q 5 = 1 from rfl, show g1V2 r 5 = 0 from rfl]
      linear_combination (norm := module) v5
    · rw [show g1V0 p 6 = 0 from rfl, show g1V1 q 6 = 0 from rfl, show g1V2 r 6 = 1 from rfl]; module
  have hAd' : ⟪x 0 - x 4, x 0 - x 4⟫ = A := hAd
  have hBd' : ⟪x 3 - x 4, x 3 - x 4⟫ = B := hBd
  have hCd' : ⟪x 6 - x 4, x 6 - x 4⟫ = C := hCd
  rw [hAd] at hA; rw [hBd] at hB; rw [hCd] at hC
  have hA' : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := hAd' ▸ hA
  have hB' : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := hBd' ▸ hB
  have hC' : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := hCd' ▸ hC
  have hrows' := k0s1_rows_frame (fun i => x (c i)) (x 4) (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) hRA hAC
    hBC hA' hB' hC' (fun i => g1V0 p (c i)) (fun i => g1V1 q (c i)) (fun i => g1V2 r (c i))
    (fun i => hXv (c i)) u0 u1 u2 a cc σ'
    (by
      intro i j hia hj hjc
      rw [hAd', hBd', hCd']
      exact hrows i j hia hj hjc)
  refine ⟨5, inferInstance, c, pat, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4), a, cc,
    σ' * Split.det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), by norm_num, hcinj, hcyc, ?_, hca, hca1, hrows'⟩
  intro t
  rcases g1_fin9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_sg hl0 (f0 u0 u1 u2) hs0
  · exact g1_sg hl1 (f1 u0 u1 u2) hs1
  · exact g1_sg hP2 (f2 u0 u1 u2) hs2
  · exact g1_sg hc3 (by rw [f3 u0 u1 u2]; ring) hs3
  · exact g1_sg hb4 (by rw [f4 u0 u1 u2]; ring) hs4
  · exact g1_sg hl5 (f5 u0 u1 u2) hs5
  · exact g1_sg hP6 (f6 u0 u1 u2) hs6
  · exact g1_sg hP7 (by rw [f7 u0 u1 u2, hg1]; ring) hs7
  · exact g1_sg hc8 (by rw [f8 u0 u1 u2]; ring) hs8

/-! Vertex 1. -/

private theorem g1_x1_aux (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (hDK0 : k0DK x = 0) (hg1 : vmGa x = 1)
    (p q r : ℝ) (hspan : x 1 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4)) :
    0 < q ∧ q < r ∧ r ≤ 1 ∧ 1 - (r - q) < p ∧ p < 1 ∧ G1Fac F p q r := by
  obtain ⟨hbe, hal, hg0, v5, v2⟩ := k0s1_pre F hkJ hc hRA hdec hB3 hDK0
  obtain ⟨P0, c0, hc0, hcP, f0⟩ := k0s1_f0 F hc hRA hdec hbe hal hg0
  obtain ⟨m1, n1, hm1, hmn, f1⟩ := k0s1_f1 F hc hRA hdec hbe hal
  obtain ⟨P2, hP2, f2⟩ := k0s1_f2 F hc hRA hdec hbe hal hg0
  obtain ⟨b4, hb4, f4⟩ := k0s1_f4 F
  obtain ⟨a5, b5, c5, ha5, hb5, hc5, hab5, f5⟩ := k0s1_f5 F hc hRA hdec hbe hal h4 h5
  obtain ⟨P7, hP7, f7⟩ := k0s1_f7 F hc hRA hdec hbe hal
  simp only [hg1] at hcP hmn hab5 f0 f7
  have hb5a : a5 = b5 := by linarith
  subst hb5a
  have ex0 : x 0 - x 4 = (1 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by module
  have ex3 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by module
  have ex6 : x 6 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by module
  -- facet 0: vertices 0 and 1
  have e0 := f0 p q r
  have e0A := f0 1 0 0
  rw [← hspan] at e0
  rw [← ex0] at e0A
  have i01 := F.inner_sub 0 1 4
  have i00 := F.inner_sub 0 0 4
  have z01 : F.f 0 (x 1) = 0 := F.zero 0 1 (by decide)
  have z00 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
  have h0 : P0 * p - c0 * q + c0 * r = P0 := by linarith only [e0, e0A, i01, i00, z01, z00]
  -- facet 1
  have e1 := f1 p q r
  have e1A := f1 1 0 0
  rw [← hspan] at e1
  rw [← ex0] at e1A
  have j01 := F.inner_sub 1 1 4
  have j00 := F.inner_sub 1 0 4
  have z11 : F.f 1 (x 1) = 0 := F.zero 1 1 (by decide)
  have z10 : F.f 1 (x 0) = 0 := F.zero 1 0 (by decide)
  have h1 : m1 * p - n1 * q + m1 * r = m1 := by linarith only [e1, e1A, j01, j00, z11, z10]
  -- facet 2: vertex 0, vertex 1 below
  have e2 := f2 p q r
  have e2A := f2 1 0 0
  rw [← hspan] at e2
  rw [← ex0] at e2A
  have k21 := F.inner_sub 2 1 4
  have k20 := F.inner_sub 2 0 4
  have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have z20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have hp2 : p < 1 := by
    have : P2 * p < P2 * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hP2.le
  -- facet 4: vertex 1 strictly below
  have e4 := f4 p q r
  rw [← hspan] at e4
  have k41 := F.inner_sub 4 1 4
  have n41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have z44 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
  have hq : 0 < q := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg hb4.le (neg_nonneg.2 h), e4, k41, n41, z44, hb4, h]
  -- facet 5
  have e5 := f5 p q r
  have e5C := f5 0 0 1
  rw [← hspan] at e5
  rw [← ex6] at e5C
  have l51 := F.inner_sub 5 1 4
  have l56 := F.inner_sub 5 6 4
  have z51 : F.f 5 (x 1) = 0 := F.zero 5 1 (by decide)
  have z56 : F.f 5 (x 6) = 0 := F.zero 5 6 (by decide)
  have h5' : a5 * p - a5 * q + c5 * r = c5 := by linarith
  -- facet 7
  have e7 := f7 p q r
  have e7B := f7 0 1 0
  rw [← hspan] at e7
  rw [← ex3] at e7B
  have m71 := F.inner_sub 7 1 4
  have m73 := F.inner_sub 7 3 4
  have n71 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have z73 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have h7 : q + r - p < 1 := by
    have : P7 * (q + r - p) < P7 * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hP7.le
  have hd : 0 < 1 - p := by linarith
  have hsd : 1 - p < r - q := by
    by_contra h
    push Not at h
    linarith [mul_pos (sub_pos.2 hcP) hd, mul_nonneg hc0.le (sub_nonneg.2 h)]
  have hqr : q < r := by linarith
  have hp1 : 1 - (r - q) < p := by
    by_contra h
    push Not at h
    linarith [mul_pos (sub_pos.2 hmn) hq, mul_nonneg hm1.le (sub_nonneg.2 h)]
  have hr : r ≤ 1 := by
    by_contra h
    push Not at h
    have hpq : p < q := by
      by_contra h'
      push Not at h'
      linarith [mul_nonneg ha5 (sub_nonneg.2 h'), mul_pos hc5 (sub_pos.2 h)]
    linarith
  have hpq : 0 < p - q := by linarith
  refine ⟨hq, hqr, hr, hp1, hp2, c0 / (1 - p), m1 / q, c5 / (p - q), by positivity, by positivity,
    by positivity, ?_, ?_, ?_⟩
  · intro u0 u1 u2
    have hla : c0 / (1 - p) * (1 - p) = c0 := div_mul_cancel₀ c0 hd.ne'
    have hlb : c0 / (1 - p) * (r - q) = P0 :=
      mul_right_cancel₀ hd.ne' (by linear_combination (r - q) * hla + h0)
    rw [f0 u0 u1 u2]
    linear_combination (-u0) * hlb + (u1 - u2) * hla
  · intro u0 u1 u2
    have hla : m1 / q * q = m1 := div_mul_cancel₀ m1 hq.ne'
    have hlb : m1 / q * (p + r - 1) = n1 :=
      mul_right_cancel₀ hq.ne' (by linear_combination (p + r - 1) * hla + h1)
    rw [f1 u0 u1 u2]
    linear_combination (-(u0 + u2)) * hla + u1 * hlb
  · intro u0 u1 u2
    have hla : c5 / (p - q) * (p - q) = c5 := div_mul_cancel₀ c5 hpq.ne'
    have hlb : c5 / (p - q) * (1 - r) = a5 :=
      mul_right_cancel₀ hpq.ne' (by linear_combination (1 - r) * hla - h5')
    rw [f5 u0 u1 u2]
    linear_combination (-u0 + u1) * hlb + (-u2) * hla

private theorem k0s1g1_x1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (hDK0 : k0DK x = 0) (hg1 : vmGa x = 1) :
    ∃ p q r : ℝ, x 1 = x 4 + (p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4)) ∧
      0 < q ∧ q < r ∧ r ≤ 1 ∧ 1 - (r - q) < p ∧ p < 1 ∧ G1Fac F p q r := by
  have hspan := vm_span F hc hRA hdec (x 1 - x 4)
  generalize ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x = p at hspan
  generalize ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x = q at hspan
  generalize ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x = r at hspan
  obtain ⟨hq, hqr, hr, hp1, hp2, hf⟩ := g1_x1_aux F hkJ hc hRA hdec hB3 h4 h5 hDK0 hg1 p q r hspan
  exact ⟨p, q, r, by linear_combination (norm := module) hspan, hq, hqr, hr, hp1, hp2, hf⟩

/-! Windows. -/

private theorem g1H_window (A B C p q r : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hq : 0 < q)
    (hr : r ≤ 1) (hp1 : 1 - (r - q) < p) (hp2 : p < 1) (hAB : A ≤ B)
    (hreg : 2 * A * (1 - p) ≤ C * ((r - q) - (1 - p))) :
    ∃ T ε : ℝ, 0 < ε ∧ 0 < T ∧ 1 - ε < T ∧ (1 - p) * (1 + ε) < (r - q) * T ∧
      q * (T - ε) < p + r - 1 ∧ (1 - r) * (T - 1) < (p - q) * ε ∧ A * T < B ∧
      p * A * T < (1 - q) * B + r * (C * ε) ∧ C * ε < A * T ∧ T < 1 := by
  have hAC : 0 < A + C := by linarith
  obtain ⟨ε, hε⟩ := g1_div A (A + C) hAC
  have hε0 : 0 < ε := by
    by_contra h; push Not at h; nlinarith only [hε, hA, hq, hr, hp1, hp2, h, hC]
  have hε1 : ε < 1 := by
    by_contra h; push Not at h; nlinarith only [hε, hA, h, hC, hε0]
  have hCe : C * ε = A * (1 - ε) := by linear_combination hε
  have hp0 : 0 < p := by linarith
  have hpq : 0 < p - q := by linarith
  have hS8 : 0 < B - A * (1 - ε) := by linarith only [mul_pos hA hε0, hAB, hA, hε0]
  have hS : 0 < (1 - q) * B + (r - p) * (A * (1 - ε)) := by
    by_cases h : 0 ≤ r - p
    · linarith only [mul_nonneg (mul_nonneg h hA.le) (sub_nonneg.2 hε1.le), mul_pos (by linarith : (0:ℝ) < 1 - q) hB, hr, hp1, hp2, h, hA, hε1, hB]
    · push Not at h
      nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ p - r) (mul_nonneg hA.le hε0.le),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - q) (sub_nonneg.2 hAB),
        mul_pos hA (by linarith : (0:ℝ) < 1 - q + (r - p)), h, hA, hε0, hp1, hp2, hAB]
  obtain ⟨κ, hκ, hκε, hκ8, hκS⟩ := g1_kappa ε A _ _ hε0 hA hS8 hS
  refine ⟨1 - ε + κ, ε, hε0, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · have key : ((r - q) * (1 - ε + κ) - (1 - p) * (1 + ε)) * (A + C) =
        C * ((r - q) - (1 - p)) - 2 * A * (1 - p) + (r - q) * κ * (A + C) := by
      linear_combination (-(r - q) - (1 - p)) * hε
    have : 0 < ((r - q) * (1 - ε + κ) - (1 - p) * (1 + ε)) * (A + C) := by
      rw [key]; linarith only [mul_pos (mul_pos (by linarith : (0:ℝ) < r - q) hκ) hAC, hp1, hp2, hreg, hκ, hAC]
    have := (mul_pos_iff_of_pos_right hAC).1 this
    linarith
  · linarith only [mul_pos hq hε0, mul_pos hq (sub_pos.2 hκε), hp1, hq, hε0, hκε]
  · linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - r) (sub_nonneg.2 hκε.le), mul_pos hpq hε0, hr, hκε, hpq, hε0]
  · linarith only [hκ8]
  · rw [hCe]; linarith only [mul_pos (sub_pos.2 hp2) (mul_pos hA hκ), hκS, hp2, hA, hκ]
  · rw [hCe]; linarith only [mul_pos hA hκ, hA, hκ]

private theorem g1K_window (A B C p q r : ℝ) (hB : 0 < B) (hC : 0 < C) (hq : 0 < q)
    (hqr : q < r) (hr : r ≤ 1) (hp1 : 1 - (r - q) < p) (hp2 : p < 1) (hBA : B ≤ A)
    (hreg : B * ((r - q) + (1 - p)) ≤ C * ((r - q) - (1 - p))) :
    ∃ T ε : ℝ, 0 < ε ∧ 1 < T ∧ 0 < (r - q) * T - (1 - p) + (1 - p) * ε ∧ q * (T + ε) < p + r - 1 ∧
      0 < (1 - r) * (T - 1) + (p - q) * ε ∧ T < 1 + ε ∧ B < A * T ∧
      (1 - q) * B < p * A * T + r * (C * ε) ∧ C * ε < B ∧ 0 < (1 - r - q) * T + p * (1 + ε) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = q + s := ⟨r - q, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, p = 1 - d := ⟨1 - p, by ring⟩
  have hs : 0 < s := by linarith
  have hd : 0 < d := by linarith
  have hsd : d < s := by linarith
  have hDq : 0 < q + s + d := by linarith
  have hDq2 : 0 < 2 * q + s + d := by linarith
  obtain ⟨lam, hlam⟩ := g1_div (s + d) (q + s + d) hDq
  obtain ⟨θ, hθ⟩ := g1_div (s + d) (2 * q + s + d) hDq2
  have hlam0 : 0 < lam := by by_contra h; push Not at h; nlinarith only [hp2, hlam, hq, hp1, h, hqr, hr]
  have hlam1 : lam < 1 := by by_contra h; push Not at h; nlinarith only [hlam, hq, hr, hp2, hp1, h, hqr]
  have hθ0 : 0 < θ := by by_contra h; push Not at h; nlinarith only [hp2, hθ, hq, hp1, h, hqr, hr]
  have hθ1 : θ < 1 := by by_contra h; push Not at h; nlinarith only [hθ, hq, hr, hp2, hp1, h, hqr]
  obtain ⟨ε, hε⟩ := g1_div (lam * B) C hC
  have hε0 : 0 < ε := by by_contra h; push Not at h; nlinarith only [mul_pos hlam0 hB, hε, hlam0, hB, hC, h]
  have hCe : C * ε = lam * B := by linarith
  have e1 : C * ε * (q + s + d) = (s + d) * B := by linear_combination (q + s + d) * hε + B * hlam
  have hεb : ε * (q + s + d) ≤ s - d := by
    by_contra h; push Not at h
    linarith only [mul_pos hC (sub_pos.2 h), hreg, e1, hC, h]
  have hqθ : q * θ < s + d := by nlinarith only [hp2, hθ, hq, hp1, hqr, hr, hθ0]
  have hθε : 0 < θ * ε := mul_pos hθ0 hε0
  have hT1 : 1 < 1 + θ * ε := by linarith
  have hlam' : 0 < q - d + (q + s) * lam := by
    have e : (q - d + (q + s) * lam) * (q + s + d) = (q - d) * (q + s + d) + (q + s) * (s + d) := by
      linear_combination (q + s) * hlam
    by_contra h; push Not at h
    nlinarith only [mul_nonneg (neg_nonneg.2 h) hDq.le, e, h, hDq, hq, hp2, hp1, hqr]
  refine ⟨1 + θ * ε, ε, hε0, hT1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [mul_pos (mul_pos hs hθ0) hε0, mul_pos hd hε0, hp1, hs, hθ0, hε0, hd]
  · linarith only [mul_pos hε0 (sub_pos.2 hqθ), mul_pos hq hε0, hεb, hε0, hqθ]
  · linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (q + s)) hθε.le, mul_pos (by linarith : (0:ℝ) < 1 - d - q) hε0, hr, hp1, hθε, hε0]
  · nlinarith only [hq, hθε, hqr, hp2, hθ, hε0]
  · linarith only [mul_nonneg (sub_nonneg.2 hBA) (by linarith : (0:ℝ) ≤ 1 + θ * ε), mul_pos hB hθε, hq, hr, hp2, hp1, hθε, hBA, hB]
  · rw [hCe]
    linarith only [mul_pos (by linarith : (0:ℝ) < 1 - d) (by nlinarith [mul_nonneg (sub_nonneg.2 hBA) (by linarith : (0:ℝ) ≤ 1 + θ * ε), mul_pos hB hθε] : (0:ℝ) < A * (1 + θ * ε) - B),
      mul_pos hB hlam', hq, hr, hp1, hp2, hθε, hBA, hB, hlam']
  · rw [hCe]; nlinarith only [mul_pos hlam0 hB, hB, hlam1]
  · have hc1 : 0 < (1 - (q + s) - q) + (1 - d) := by linarith
    have hc2 : 0 < (1 - (q + s) - q) * θ + (1 - d) := by
      by_cases h : 0 ≤ 1 - (q + s) - q
      · have := mul_nonneg h hθ0.le
        linarith
      · push Not at h
        have := mul_nonneg (neg_nonneg.2 h.le) (sub_nonneg.2 hθ1.le)
        linarith
    have := mul_pos hc2 hε0
    linarith

/-! Rows. -/

private theorem g1H_rows (A B C p q r T ε : ℝ) (hB : 0 < B)
    (pW0 : 0 < (r - q) * T - (1 - p) * (1 + ε)) (pD0 : 0 < B - A * T)
    (pD1 : 0 < (1 - q) * B + r * (C * ε) - p * A * T) (pD2 : 0 < A * T - C * ε)
    (pR2 : 0 < (1 - q) * (T + ε) + p - r) (pR3 : 0 < (1 - r) * T + (1 - p) * ε)
    (pR4 : 0 < (1 - q) * ε + (1 - r)) :
    G1Rows A B C p q r g1cH T 1 (-ε) 1 3 1 := by
  intro i j hia hj hjc
  rcases g1_zm5 i with rfl | rfl | rfl | rfl | rfl <;> rcases g1_zm5 j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [g1_s1, g1_s2, g1_s3, g1_s4, g1cH, g1V0, g1V1, g1V2]
       linarith only [mul_pos pD0 pW0, mul_pos pD1 pW0, mul_pos pD2 pR2, mul_pos hB pR3,
         mul_pos hB pR4, mul_pos pD0 pR4, pD0, pW0, pD1, pD2, pR2, hB, pR3, pR4])

private theorem g1K_rows (A B C p q r T ε : ℝ)
    (pW1 : 0 < (p + r - 1) - q * (T + ε)) (pD0 : 0 < A * T - B)
    (pD1 : 0 < p * A * T - (1 - q) * B + r * (C * ε)) (pD2 : 0 < B - C * ε) (pD4 : 0 < A * T)
    (pR2 : 0 < (1 - r - q) * T + p * (1 + ε)) (pR3 : 0 < q * ε + (1 - r))
    (pR4 : 0 < (1 - r) * T + p * ε) :
    G1Rows A B C p q r g1cK T 1 ε 1 3 (-1) := by
  intro i j hia hj hjc
  rcases g1_zm5 i with rfl | rfl | rfl | rfl | rfl <;> rcases g1_zm5 j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [g1_s1, g1_s2, g1_s3, g1_s4, g1cK, g1V0, g1V1, g1V2]
       linarith only [mul_pos pD0 pW1, mul_pos pD1 pW1, mul_pos pD2 pR2, mul_pos pD4 pR3,
         mul_pos pD4 pR4, mul_pos pD0 pR4, pD0, pW1, pD1, pD2, pR2, pD4, pR3, pR4])

/-! The cells. -/

private theorem k0s1g1_H_cell (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hDK0 : k0DK x = 0) (hg1 : vmGa x = 1)
    (p q r : ℝ) (hx1 : x 1 = x 4 + (p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4)))
    (hq : 0 < q) (hqr : q < r) (hr : r ≤ 1) (hp1 : 1 - (r - q) < p) (hp2 : p < 1) (hf : G1Fac F p q r)
    (hreg : G1RegH p q r (vmA x) (vmB x) (vmC x)) : OpenCellSplit F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨h1, h2⟩ := hreg
  generalize hAg : vmA x = A at hA h1 h2
  generalize hBg : vmB x = B at hB h1
  generalize hCg : vmC x = C at hC h2
  obtain ⟨T, ε, hε, hT, hT1, w0, w1, w5, w8, wD1, wD2, wT⟩ :=
    g1H_window A B C p q r hA hB hC hq hr hp1 hp2 h1 h2
  have hd1 : 0 < 1 - p := by linarith
  have hpq : 0 < p - q := by linarith
  refine g1_core F hkJ hc hRA hdec hB3 hDK0 hg1 p q r hx1 hf A B C hAg hBg hCg g1cH g1PatH
    (by decide) (by decide) T 1 (-ε) 1 3 1 (by decide) (by decide)
    (g1H_rows A B C p q r T ε hB (by linarith only [w0, w8, wD1, wD2]) (by linarith only [w0, w8, wD1, wD2]) (by linarith only [w0, w8, wD1, wD2]) (by linarith only [w0, w8, wD1, wD2])
      (by nlinarith only [mul_pos hq hε, hr, hp1, hqr, hT1, hε, hT, hd1]) (by nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - r) hT.le, mul_pos hd1 hε, hr, hp1, hqr, hT1, hε, hT, hd1])
      (by linarith only [mul_pos (by linarith : (0:ℝ) < 1 - q) hε, hr, hp1, hp2, hε]))
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
    ⟨fun _ => hT, fun h => absurd h (by decide)⟩
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩

private theorem k0s1g1_K_cell (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hDK0 : k0DK x = 0) (hg1 : vmGa x = 1)
    (p q r : ℝ) (hx1 : x 1 = x 4 + (p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4)))
    (hq : 0 < q) (hqr : q < r) (hr : r ≤ 1) (hp1 : 1 - (r - q) < p) (hp2 : p < 1) (hf : G1Fac F p q r)
    (hreg : G1RegK p q r (vmA x) (vmB x) (vmC x)) : OpenCellSplit F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨h1, h2⟩ := hreg
  generalize hAg : vmA x = A at hA h1
  generalize hBg : vmB x = B at hB h1 h2
  generalize hCg : vmC x = C at hC h2
  obtain ⟨T, ε, hε, hT1, w0, w1, w5, w7, wD0, wD1, wD2, wR2⟩ :=
    g1K_window A B C p q r hB hC hq hqr hr hp1 hp2 h1 h2
  have hd1 : 0 < 1 - p := by linarith
  have hpq : 0 < p - q := by linarith
  have hp0 : 0 < p := by linarith
  refine g1_core F hkJ hc hRA hdec hB3 hDK0 hg1 p q r hx1 hf A B C hAg hBg hCg g1cK g1PatK
    (by decide) (by decide) T 1 ε 1 3 (-1) (by decide) (by decide)
    (g1K_rows A B C p q r T ε (by linarith only [w1, wD0, wD1, wD2]) (by linarith only [w1, wD0, wD1, wD2]) (by linarith only [w1, wD0, wD1, wD2]) (by linarith only [w1, wD0, wD1, wD2])
      (by linarith only [mul_pos hA (by linarith : (0:ℝ) < T), hq, hr, hp1, hp2, hT1, hB, wD0]) wR2
      (by linarith only [mul_pos hq hε, hr, hq, hε, hp1, hp2, hT1, hp0]) (by linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - r) (by linarith : (0:ℝ) ≤ T), mul_pos hp0 hε, hr, hq, hε, hp1, hp2, hT1, hp0]))
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by linarith⟩

/-- Choice of `t` in an open window `(lo, T)`: the anchor order of `A t`, `B`, `e` is strict (four anchors). -/
private theorem g1q_pick (A B e lo T : ℝ) (hA : 0 < A) (hlT : lo < T)
    (h : e < B ∨ (B < e ∧ e < A * T)) :
    ∃ t, lo < t ∧ t < T ∧
      ((e < A * t ∧ A * t < B) ∨ (e < B ∧ B < A * t) ∨ (A * t < e ∧ e < B) ∨ (B < e ∧ e < A * t)) := by
  have key : ∀ b : ℝ, b < A * T → ∃ t, lo < t ∧ t < T ∧ b < A * t := by
    intro b hb
    have hbT : b / A < T := (div_lt_iff₀ hA).2 (by linarith)
    have hm : max lo (b / A) < T := max_lt hlT hbT
    refine ⟨(max lo (b / A) + T) / 2, ?_, by linarith, ?_⟩
    · linarith [le_max_left lo (b / A)]
    · have h1 : b / A < (max lo (b / A) + T) / 2 := by linarith [le_max_right lo (b / A)]
      have := (div_lt_iff₀ hA).1 h1
      linarith
  rcases h with h | ⟨h1, h2⟩
  · rcases le_or_gt (A * T) e with hAT | hAT
    · refine ⟨(lo + T) / 2, by linarith, by linarith, Or.inr (Or.inr (Or.inl ⟨?_, h⟩))⟩
      nlinarith
    · rcases le_or_gt (A * T) B with hB | hB
      · obtain ⟨t, h1, h2, h3⟩ := key e hAT
        exact ⟨t, h1, h2, Or.inl ⟨h3, by nlinarith⟩⟩
      · obtain ⟨t, h1, h2, h3⟩ := key B hB
        exact ⟨t, h1, h2, Or.inr (Or.inl ⟨h, h3⟩)⟩
  · obtain ⟨t, h3, h4, h5⟩ := key e h2
    exact ⟨t, h3, h4, Or.inr (Or.inr (Or.inr ⟨h1, h5⟩))⟩

/-- Explicit window for Q: `eps`, `t` with `eps > 0`, `t > 0`, `1 - eps < t`, `s t < d (1 + eps)` and a strict anchor order. -/
private theorem g1q_exists (s d A B C : ℝ) (hd : 0 < d) (hds : d < s) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hreg : C * (s - d) < 2 * A * d ∨ C * (s - d) < B * (s + d)) :
    ∃ eps t : ℝ, 0 < eps ∧ 0 < t ∧ 1 - eps < t ∧ s * t < d * (1 + eps) ∧
      ((C * eps < A * t ∧ A * t < B) ∨ (C * eps < B ∧ B < A * t) ∨
        (A * t < C * eps ∧ C * eps < B) ∨ (B < C * eps ∧ C * eps < A * t)) := by
  have hs : 0 < s := hd.trans hds
  have hsd : 0 < s - d := by linarith
  have hsp : 0 < s + d := by linarith
  -- common finish: given `eps` with the window facts, pick `t`
  have fin : ∀ eps : ℝ, 0 < eps → s - d < (s + d) * eps →
      (C * eps < B ∨ (B < C * eps ∧ C * eps < A * (d * (1 + eps) / s))) →
      ∃ eps t : ℝ, 0 < eps ∧ 0 < t ∧ 1 - eps < t ∧ s * t < d * (1 + eps) ∧
      ((C * eps < A * t ∧ A * t < B) ∨ (C * eps < B ∧ B < A * t) ∨
        (A * t < C * eps ∧ C * eps < B) ∨ (B < C * eps ∧ C * eps < A * t)) := by
    intro eps he h1 h2
    have hT : max 0 (1 - eps) < d * (1 + eps) / s := by
      refine max_lt (by positivity) ?_
      rw [lt_div_iff₀ hs]; linarith only [h1]
    obtain ⟨t, ht1, ht2, ht3⟩ := g1q_pick A B (C * eps) (max 0 (1 - eps)) (d * (1 + eps) / s) hA hT h2
    refine ⟨eps, t, he, lt_of_le_of_lt (le_max_left _ _) ht1, lt_of_le_of_lt (le_max_right _ _) ht1, ?_, ht3⟩
    have := (lt_div_iff₀ hs).1 ht2
    linarith
  by_cases hI : C * (s - d) < B * (s + d)
  · -- eps = ((s - d) C + B (s + d)) / (2 C (s + d))
    have hD : 0 < 2 * C * (s + d) := by positivity
    set eps : ℝ := ((s - d) * C + B * (s + d)) / (2 * C * (s + d)) with heps
    have heq : 2 * (C * ((s + d) * eps)) = (s - d) * C + B * (s + d) := by
      rw [heps]; field_simp
    have hep : 0 < eps := by rw [heps]; positivity
    have h1 : s - d < (s + d) * eps := by
      have : C * (s - d) < C * ((s + d) * eps) := by linarith
      exact lt_of_mul_lt_mul_left this hC.le
    have h2 : C * eps < B := by
      have : (C * eps) * (s + d) < B * (s + d) := by linarith
      exact lt_of_mul_lt_mul_right this hsp.le
    exact fin eps hep h1 (Or.inl h2)
  · have hII : C * (s - d) < 2 * A * d := hreg.resolve_right hI
    have hI' : B * (s + d) ≤ C * (s - d) := not_lt.1 hI
    have hD : 0 < C * s * (s - d) + 2 * A * d ^ 2 := by positivity
    set eps : ℝ := 2 * A * d * (s - d) / (C * s * (s - d) + 2 * A * d ^ 2) with heps
    have heq : eps * (C * s * (s - d) + 2 * A * d ^ 2) = 2 * A * d * (s - d) := by
      rw [heps]; field_simp
    have hep : 0 < eps := by rw [heps]; positivity
    have hk : 0 < s * (2 * A * d - C * (s - d)) := mul_pos hs (by linarith)
    have h1 : s - d < (s + d) * eps := by
      have : (s - d) * (C * s * (s - d) + 2 * A * d ^ 2) <
          ((s + d) * eps) * (C * s * (s - d) + 2 * A * d ^ 2) := by
        have e2 : ((s + d) * eps) * (C * s * (s - d) + 2 * A * d ^ 2) = (s + d) * (2 * A * d * (s - d)) := by
          rw [mul_assoc, heq]
        rw [e2]; linarith only [mul_pos hsd hk, hsd, hk]
      exact lt_of_mul_lt_mul_right this hD.le
    have h3 : B < C * eps := by
      have : B * (s + d) < (C * eps) * (s + d) := by linarith only [mul_pos hC (sub_pos.2 h1), hI, hC, h1]
      exact lt_of_mul_lt_mul_right this hsp.le
    have h4 : C * eps < A * (d * (1 + eps) / s) := by
      have e4 : A * (d * (1 + eps) / s) = A * d * (1 + eps) / s := by ring
      rw [e4, lt_div_iff₀ hs]
      have : (s * C * eps - A * d * (1 + eps)) * (C * s * (s - d) + 2 * A * d ^ 2) < 0 := by
        have e3 : (s * C * eps - A * d * (1 + eps)) * (C * s * (s - d) + 2 * A * d ^ 2) =
            (s * C - A * d) * (2 * A * d * (s - d)) - A * d * (C * s * (s - d) + 2 * A * d ^ 2) := by
          linear_combination (s * C - A * d) * heq
        rw [e3]
        have hAd : 0 < A * d := mul_pos hA hd
        linarith only [mul_pos hAd hk, hAd, hk]
      have := (mul_neg_iff.1 this)
      rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · linarith
    exact fin eps hep h1 (Or.inr ⟨h3, h4⟩)

/-- Frame coordinates of the cycle `(0, 2, 3, 4)` (columns eA, eB, eC; `g = 1`). -/
def g1qY0 : ZMod 4 → ℝ := ![1, 1, 0, 0]
def g1qY1 : ZMod 4 → ℝ := ![0, 1, 1, 0]
def g1qY2 : ZMod 4 → ℝ := ![0, 1, 0, 0]
def g1qC : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def g1qPat : Fin 9 → Bool := fun t => decide (t = 2 ∨ t = 3 ∨ t = 6)

private theorem zm4_cases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
private theorem zm4_s1 : (1 : ZMod 4) + 1 = 2 := rfl
private theorem zm4_s2 : (2 : ZMod 4) + 1 = 3 := rfl
private theorem zm4_s3 : (3 : ZMod 4) + 1 = 0 := rfl
private theorem g1qC_0 : g1qC 0 = 0 := rfl
private theorem g1qC_1 : g1qC 1 = 2 := rfl
private theorem g1qC_2 : g1qC 2 = 3 := rfl
private theorem g1qC_3 : g1qC 3 = 4 := rfl
private theorem g1qY0_0 : g1qY0 0 = 1 := rfl
private theorem g1qY0_1 : g1qY0 1 = 1 := rfl
private theorem g1qY0_2 : g1qY0 2 = 0 := rfl
private theorem g1qY0_3 : g1qY0 3 = 0 := rfl
private theorem g1qY1_0 : g1qY1 0 = 0 := rfl
private theorem g1qY1_1 : g1qY1 1 = 1 := rfl
private theorem g1qY1_2 : g1qY1 2 = 1 := rfl
private theorem g1qY1_3 : g1qY1 3 = 0 := rfl
private theorem g1qY2_0 : g1qY2 0 = 0 := rfl
private theorem g1qY2_1 : g1qY2 1 = 1 := rfl
private theorem g1qY2_2 : g1qY2 2 = 0 := rfl
private theorem g1qY2_3 : g1qY2 3 = 0 := rfl
private theorem fin9_cases' : ∀ t : Fin 9, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by decide

private theorem g1q_rowsQ0 (A B C u0 u1 u2 z0 z1 e : ℝ) (hz0 : A * u0 = z0) (hz1 : B * u1 = z1) (hz2 : C * u2 = -e)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : u2 < 0) (p0 : 0 < z0)
    (hord : e < z0 ∧ z0 < z1) :
    ∀ i j : ZMod 4, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
      0 < (1 : ℝ) * ((A * (g1qY0 j - g1qY0 2) * u0 + B * (g1qY1 j - g1qY1 2) * u1 +
          C * (g1qY2 j - g1qY2 2) * u2) *
        ((g1qY0 (i + 1) - g1qY0 i) * ((g1qY1 (0 + 1) - g1qY1 0) * u2 - (g1qY2 (0 + 1) - g1qY2 0) * u1) -
          (g1qY1 (i + 1) - g1qY1 i) * ((g1qY0 (0 + 1) - g1qY0 0) * u2 - (g1qY2 (0 + 1) - g1qY2 0) * u0) +
          (g1qY2 (i + 1) - g1qY2 i) * ((g1qY0 (0 + 1) - g1qY0 0) * u1 - (g1qY1 (0 + 1) - g1qY1 0) * u0))) := by
  have e0 : ∀ d : ℝ, A * d * u0 = d * z0 := fun d => by linear_combination d * hz0
  have e1 : ∀ d : ℝ, B * d * u1 = d * z1 := fun d => by linear_combination d * hz1
  have e2 : ∀ d : ℝ, C * d * u2 = -(d * e) := fun d => by linear_combination d * hz2
  have hu2' : 0 < -u2 := by linarith
  have q1 : 0 < z0 - e := by linarith [hord.1, hord.2]
  have q2 : 0 < z1 - z0 := by linarith [hord.1, hord.2]
  have q3 : 0 < z1 - e := by linarith [hord.1, hord.2]
  intro i j hia hj hjc
  simp only [e0, e1, e2]
  rcases zm4_cases i with rfl | rfl | rfl | rfl <;> rcases zm4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [zm4_s1, zm4_s2, zm4_s3, g1qY0_0, g1qY0_1, g1qY0_2, g1qY0_3, g1qY1_0, g1qY1_1,
        g1qY1_2, g1qY1_3, g1qY2_0, g1qY2_1, g1qY2_2, g1qY2_3]
       linarith only [mul_pos q1 hu0, mul_pos q1 hu1, mul_pos q1 hu2', mul_pos q2 hu0,
         mul_pos q2 hu1, mul_pos q2 hu2', mul_pos q3 hu0, mul_pos q3 hu1, mul_pos q3 hu2',
         mul_pos p0 hu0, mul_pos p0 hu1, mul_pos p0 hu2', q1, hu0, hu1, hu2', q2, p0])

private theorem g1q_rowsQ1 (A B C u0 u1 u2 z0 z1 e : ℝ) (hz0 : A * u0 = z0) (hz1 : B * u1 = z1) (hz2 : C * u2 = -e)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : u2 < 0) (p0 : 0 < z0)
    (hord : e < z1 ∧ z1 < z0) :
    ∀ i j : ZMod 4, i ≠ 1 → (j = i ∨ j = i + 1) → j ≠ 0 →
      0 < ((-1) : ℝ) * ((A * (g1qY0 j - g1qY0 0) * u0 + B * (g1qY1 j - g1qY1 0) * u1 +
          C * (g1qY2 j - g1qY2 0) * u2) *
        ((g1qY0 (i + 1) - g1qY0 i) * ((g1qY1 (1 + 1) - g1qY1 1) * u2 - (g1qY2 (1 + 1) - g1qY2 1) * u1) -
          (g1qY1 (i + 1) - g1qY1 i) * ((g1qY0 (1 + 1) - g1qY0 1) * u2 - (g1qY2 (1 + 1) - g1qY2 1) * u0) +
          (g1qY2 (i + 1) - g1qY2 i) * ((g1qY0 (1 + 1) - g1qY0 1) * u1 - (g1qY1 (1 + 1) - g1qY1 1) * u0))) := by
  have e0 : ∀ d : ℝ, A * d * u0 = d * z0 := fun d => by linear_combination d * hz0
  have e1 : ∀ d : ℝ, B * d * u1 = d * z1 := fun d => by linear_combination d * hz1
  have e2 : ∀ d : ℝ, C * d * u2 = -(d * e) := fun d => by linear_combination d * hz2
  have hu2' : 0 < -u2 := by linarith
  have q1 : 0 < z1 - e := by linarith [hord.1, hord.2]
  have q2 : 0 < z0 - z1 := by linarith [hord.1, hord.2]
  have q3 : 0 < z0 - e := by linarith [hord.1, hord.2]
  intro i j hia hj hjc
  simp only [e0, e1, e2]
  rcases zm4_cases i with rfl | rfl | rfl | rfl <;> rcases zm4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [zm4_s1, zm4_s2, zm4_s3, g1qY0_0, g1qY0_1, g1qY0_2, g1qY0_3, g1qY1_0, g1qY1_1,
        g1qY1_2, g1qY1_3, g1qY2_0, g1qY2_1, g1qY2_2, g1qY2_3]
       linarith only [mul_pos q1 hu0, mul_pos q1 hu1, mul_pos q1 hu2', mul_pos q2 hu0,
         mul_pos q2 hu1, mul_pos q2 hu2', mul_pos q3 hu0, mul_pos q3 hu1, mul_pos q3 hu2',
         mul_pos p0 hu0, mul_pos p0 hu1, mul_pos p0 hu2', q1, hu0, hu1, hu2', q2, p0])

private theorem g1q_rowsQ2 (A B C u0 u1 u2 z0 z1 e : ℝ) (hz0 : A * u0 = z0) (hz1 : B * u1 = z1) (hz2 : C * u2 = -e)
    (hu0 : 0 < u0) (hu2 : u2 < 0) (p0 : 0 < z0)
    (hord : z0 < e ∧ e < z1) :
    ∀ i j : ZMod 4, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 1 →
      0 < ((-1) : ℝ) * ((A * (g1qY0 j - g1qY0 1) * u0 + B * (g1qY1 j - g1qY1 1) * u1 +
          C * (g1qY2 j - g1qY2 1) * u2) *
        ((g1qY0 (i + 1) - g1qY0 i) * ((g1qY1 (2 + 1) - g1qY1 2) * u2 - (g1qY2 (2 + 1) - g1qY2 2) * u1) -
          (g1qY1 (i + 1) - g1qY1 i) * ((g1qY0 (2 + 1) - g1qY0 2) * u2 - (g1qY2 (2 + 1) - g1qY2 2) * u0) +
          (g1qY2 (i + 1) - g1qY2 i) * ((g1qY0 (2 + 1) - g1qY0 2) * u1 - (g1qY1 (2 + 1) - g1qY1 2) * u0))) := by
  have e0 : ∀ d : ℝ, A * d * u0 = d * z0 := fun d => by linear_combination d * hz0
  have e1 : ∀ d : ℝ, B * d * u1 = d * z1 := fun d => by linear_combination d * hz1
  have e2 : ∀ d : ℝ, C * d * u2 = -(d * e) := fun d => by linear_combination d * hz2
  have hu2' : 0 < -u2 := by linarith
  have q1 : 0 < e - z0 := by linarith [hord.1, hord.2]
  have q2 : 0 < z1 - e := by linarith [hord.1, hord.2]
  have q3 : 0 < z1 - z0 := by linarith [hord.1, hord.2]
  intro i j hia hj hjc
  simp only [e0, e1, e2]
  rcases zm4_cases i with rfl | rfl | rfl | rfl <;> rcases zm4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [zm4_s1, zm4_s2, zm4_s3, g1qY0_0, g1qY0_1, g1qY0_2, g1qY0_3, g1qY1_0, g1qY1_1,
        g1qY1_2, g1qY1_3, g1qY2_0, g1qY2_1, g1qY2_2, g1qY2_3]
       linarith only [mul_pos q1 hu0, mul_pos q1 hu2', mul_pos q2 hu0, mul_pos q2 hu2',
         mul_pos q3 hu0, mul_pos q3 hu2', mul_pos p0 hu0, mul_pos p0 hu2', q2, hu0, q1, hu2', p0])

private theorem g1q_rowsQ3 (A B C u0 u1 u2 z0 z1 e : ℝ) (hz0 : A * u0 = z0) (hz1 : B * u1 = z1) (hz2 : C * u2 = -e)
    (hu1 : 0 < u1) (hu2 : u2 < 0) (p1 : 0 < z1)
    (hord : z1 < e ∧ e < z0) :
    ∀ i j : ZMod 4, i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 1 →
      0 < (1 : ℝ) * ((A * (g1qY0 j - g1qY0 1) * u0 + B * (g1qY1 j - g1qY1 1) * u1 +
          C * (g1qY2 j - g1qY2 1) * u2) *
        ((g1qY0 (i + 1) - g1qY0 i) * ((g1qY1 (3 + 1) - g1qY1 3) * u2 - (g1qY2 (3 + 1) - g1qY2 3) * u1) -
          (g1qY1 (i + 1) - g1qY1 i) * ((g1qY0 (3 + 1) - g1qY0 3) * u2 - (g1qY2 (3 + 1) - g1qY2 3) * u0) +
          (g1qY2 (i + 1) - g1qY2 i) * ((g1qY0 (3 + 1) - g1qY0 3) * u1 - (g1qY1 (3 + 1) - g1qY1 3) * u0))) := by
  have e0 : ∀ d : ℝ, A * d * u0 = d * z0 := fun d => by linear_combination d * hz0
  have e1 : ∀ d : ℝ, B * d * u1 = d * z1 := fun d => by linear_combination d * hz1
  have e2 : ∀ d : ℝ, C * d * u2 = -(d * e) := fun d => by linear_combination d * hz2
  have hu2' : 0 < -u2 := by linarith
  have q1 : 0 < e - z1 := by linarith [hord.1, hord.2]
  have q2 : 0 < z0 - e := by linarith [hord.1, hord.2]
  have q3 : 0 < z0 - z1 := by linarith [hord.1, hord.2]
  intro i j hia hj hjc
  simp only [e0, e1, e2]
  rcases zm4_cases i with rfl | rfl | rfl | rfl <;> rcases zm4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [zm4_s1, zm4_s2, zm4_s3, g1qY0_0, g1qY0_1, g1qY0_2, g1qY0_3, g1qY1_0, g1qY1_1,
        g1qY1_2, g1qY1_3, g1qY2_0, g1qY2_1, g1qY2_2, g1qY2_3]
       linarith only [mul_pos q1 hu1, mul_pos q1 hu2', mul_pos q2 hu1, mul_pos q2 hu2',
         mul_pos q3 hu1, mul_pos q3 hu2', mul_pos p1 hu1, mul_pos p1 hu2', q1, hu1, hu2', q2, p1])

private theorem g1q_rows_ex (A B C u0 u1 u2 z0 z1 e : ℝ) (hz0 : A * u0 = z0) (hz1 : B * u1 = z1) (hz2 : C * u2 = -e)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : u2 < 0) (p0 : 0 < z0) (p1 : 0 < z1)
    (hord : (e < z0 ∧ z0 < z1) ∨ (e < z1 ∧ z1 < z0) ∨ (z0 < e ∧ e < z1) ∨ (z1 < e ∧ e < z0)) :
    ∃ (a cc : ZMod 4) (σ : ℝ), cc ≠ a ∧ cc ≠ a + 1 ∧
      ∀ i j : ZMod 4, i ≠ a → (j = i ∨ j = i + 1) → j ≠ cc →
      0 < σ * ((A * (g1qY0 j - g1qY0 cc) * u0 + B * (g1qY1 j - g1qY1 cc) * u1 +
          C * (g1qY2 j - g1qY2 cc) * u2) *
        ((g1qY0 (i + 1) - g1qY0 i) * ((g1qY1 (a + 1) - g1qY1 a) * u2 - (g1qY2 (a + 1) - g1qY2 a) * u1) -
          (g1qY1 (i + 1) - g1qY1 i) * ((g1qY0 (a + 1) - g1qY0 a) * u2 - (g1qY2 (a + 1) - g1qY2 a) * u0) +
          (g1qY2 (i + 1) - g1qY2 i) * ((g1qY0 (a + 1) - g1qY0 a) * u1 - (g1qY1 (a + 1) - g1qY1 a) * u0))) := by
  rcases hord with h | h | h | h
  · exact ⟨0, 2, 1, by decide, by decide, g1q_rowsQ0 A B C u0 u1 u2 z0 z1 e hz0 hz1 hz2 hu0 hu1 hu2 p0 h⟩
  · exact ⟨1, 0, -1, by decide, by decide, g1q_rowsQ1 A B C u0 u1 u2 z0 z1 e hz0 hz1 hz2 hu0 hu1 hu2 p0 h⟩
  · exact ⟨2, 1, -1, by decide, by decide, g1q_rowsQ2 A B C u0 u1 u2 z0 z1 e hz0 hz1 hz2 hu0 hu2 p0 h⟩
  · exact ⟨3, 1, 1, by decide, by decide, g1q_rowsQ3 A B C u0 u1 u2 z0 z1 e hz0 hz1 hz2 hu1 hu2 p1 h⟩

/-- Letter Q (pattern 76 = up {2,3,6}; quadrilateral cycle (0,2,3,4); vertex 1 is not on the rim, so only the facet covectors of
f0, f1, f5 enter).  Four anchors by the order of `z0 = A t`, `z1 = B`, `e = C eps` (`e` not the largest):
Q0 (a,cc,sigma) = (0,2,+1) for e < z0 < z1; Q1 (1,0,-1) for e < z1 < z0; Q2 (2,1,-1) for z0 < e < z1; Q3 (3,1,+1) for z1 < e < z0.
Region `G1RegQ`; the view `(t, 1, -eps)` has `eps > (s-d)/(s+d)`, `1 - eps < t < d (1 + eps)/s`. -/
private theorem k0s1g1_Q_cell (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hDK0 : k0DK x = 0) (hg1 : vmGa x = 1)
    (p q r : ℝ) (hq : 0 < q) (hqr : q < r) (hr : r ≤ 1) (hp1 : 1 - (r - q) < p) (hp2 : p < 1)
    (hf : G1Fac F p q r) (hreg : G1RegQ p q r (vmA x) (vmB x) (vmC x)) : OpenCellSplit F := by
  obtain ⟨hbe, hal, hg0, v5, v2⟩ := k0s1_pre F hkJ hc hRA hdec hB3 hDK0
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  obtain ⟨l0, l1, l5, hl0, hl1, hl5, f0, f1, f5⟩ := hf
  obtain ⟨P2, hP2, f2⟩ := k0s1_f2 F hc hRA hdec hbe hal hg0
  obtain ⟨c3, hc3, f3⟩ := k0s1_f3 F
  obtain ⟨b4, hb4, f4⟩ := k0s1_f4 F
  obtain ⟨P6, hP6, f6⟩ := k0s1_f6 F hc hRA hdec hbe hal hg0
  obtain ⟨P7, hP7, f7⟩ := k0s1_f7 F hc hRA hdec hbe hal
  obtain ⟨c8, hc8, f8⟩ := k0s1_f8 F
  rw [hg1] at v2 f7
  have hX : ∀ i, x (g1qC i) = x 4 + (g1qY0 i • (x 0 - x 4) + g1qY1 i • (x 3 - x 4) +
      g1qY2 i • (x 6 - x 4)) := by
    intro i
    rcases zm4_cases i with rfl | rfl | rfl | rfl
    · rw [g1qC_0, g1qY0_0, g1qY1_0, g1qY2_0]; module
    · rw [g1qC_1, g1qY0_1, g1qY1_1, g1qY2_1]; linear_combination (norm := module) v2
    · rw [g1qC_2, g1qY0_2, g1qY1_2, g1qY2_2]; module
    · rw [g1qC_3, g1qY0_3, g1qY1_3, g1qY2_3]; module
  have hreg' : vmC x * ((r - q) - (1 - p)) < 2 * vmA x * (1 - p) ∨
      vmC x * ((r - q) - (1 - p)) < vmB x * ((r - q) + (1 - p)) := by
    have := (k0s1g1_Q_iff p q r (vmA x) (vmB x) (vmC x)).1 hreg
    rcases this with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨eps, t, heps, ht0, hw1, hw0, hord⟩ := g1q_exists (r - q) (1 - p) (vmA x) (vmB x) (vmC x)
    (by linarith) (by linarith) hA hB hC hreg'
  have ht1 : t < 1 + eps := by nlinarith only [hp1, hq, hw0, hqr, hr, heps]
  set eA := x 0 - x 4 with heA
  set eB := x 3 - x 4 with heB
  set eC := x 6 - x 4 with heC
  have hz1 : vmB x * 1 = vmB x := mul_one _
  have hz2 : vmC x * (-eps) = -(vmC x * eps) := by ring
  obtain ⟨a, cc, σ', hca, hca1, hrowsE⟩ := g1q_rows_ex (vmA x) (vmB x) (vmC x) t 1 (-eps) (vmA x * t) (vmB x)
    (vmC x * eps) rfl hz1 hz2 ht0 one_pos (by linarith) (mul_pos hA ht0) hB hord
  have hrows := k0s1_rows_frame (fun i => x (g1qC i)) (x 4) eA eB eC hRA hAC hBC hA hB hC g1qY0 g1qY1 g1qY2 hX t 1 (-eps) a cc σ' hrowsE
  refine ⟨4, inferInstance, g1qC, g1qPat, t • eA + (1 : ℝ) • eB + (-eps) • eC, a, cc,
    σ' * Split.det3 eA eB eC, by norm_num, by decide, by decide, ?_, hca, hca1, hrows⟩
  intro k
  rcases fin9_cases' k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [f0]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hl0 (by linarith only [hw0])⟩
  · rw [f1]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hl1
      (by linarith only [mul_pos hq (sub_pos.2 ht1), hp1, hq, ht1])⟩
  · rw [f2]
    exact ⟨fun _ => mul_pos hP2 ht0, fun h => absurd h (by decide)⟩
  · rw [f3]
    exact ⟨fun _ => by linarith [mul_pos hc3 heps], fun h => absurd h (by decide)⟩
  · rw [f4]
    exact ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
  · rw [f5]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hl5
      (by linarith [mul_nonneg (sub_nonneg.2 hr) (sub_pos.2 ht1).le, mul_pos heps (sub_pos.2 (show 1 - r < p - q by linarith))])⟩
  · rw [f6]
    exact ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
  · rw [f7]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hP7 (by linarith)⟩
  · rw [f8]
    exact ⟨fun h => absurd h (by decide), fun _ => neg_lt_zero.2 (mul_pos hc8 ht0)⟩

/-- The `g = 1` letter: the three cells cover the sub-stratum. -/
private theorem k0s1g1_close (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (hDK0 : k0DK x = 0) (hg1 : vmGa x = 1) :
    Gen.SplitAny F ∨ Gen.LexAny F := by
  obtain ⟨p, q, r, hx1, hq, hqr, hr, hp1, hp2, hf⟩ := k0s1g1_x1 F hkJ hc hRA hdec hB3 h4 h5 hDK0 hg1
  refine Or.inl (splitAny_of_openCellSplit ?_)
  by_cases hH : G1RegH p q r (vmA x) (vmB x) (vmC x)
  · exact k0s1g1_H_cell F hkJ hc hRA hdec hB3 hDK0 hg1 p q r hx1 hq hqr hr hp1 hp2 hf hH
  · by_cases hK : G1RegK p q r (vmA x) (vmB x) (vmC x)
    · exact k0s1g1_K_cell F hkJ hc hRA hdec hB3 hDK0 hg1 p q r hx1 hq hqr hr hp1 hp2 hf hK
    · exact k0s1g1_Q_cell F hkJ hc hRA hdec hB3 hDK0 hg1 p q r hq hqr hr hp1 hp2 hf ⟨hH, hK⟩

/-- The whole K0 tie stratum `t = 1 ∧ k0DK x = 0 ∧ s = 1` of `K0AsmRest2` closes: Split letters off `vmGa x = 1`
(`k0s1_close`) and the letters H, K, Q at `vmGa x = 1` (`k0s1g1_close`). -/
theorem k0s1_closeAll (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (ht1 : t = 1) (hDK0 : k0DK x = 0) (hs1 : s = 1) :
    Gen.SplitAny F ∨ Gen.LexAny F := by
  by_cases hg : vmGa x = 1
  · subst ht1 hs1
    exact k0s1g1_close F hkJ hc hRA hdec hB3 h4 h5 hDK0 hg
  · exact Or.inl (k0s1_close F hkJ hc hRA hdec hB3 h4 h5 ht1 hDK0 hs1 hg)

end G1

end Minimality.T24.OSpec
