module

public import Minimality.B17S5
public import Minimality.B17F5
public import Minimality.U36g
public import Minimality.Sym24Transport

@[expose] public section

set_option autoImplicit false

/-!
# A20 first orbit: the 025/236 intersection view `(U, x2 - x6, x2 - x1)` and its mirror

`a20Lam F = f2(x3)/f2(x6)`, `a20View F = (x3 - x2) + a20Lam • (x2 - x6)` (direction of `x3` minus the point of
the edge `26` whose... ) is the point `pU`: `N2 . V = 0`, `N7 . V = 0`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Kenobi
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36
open Minimality.ChainAssembly Minimality.TailK2Close Minimality.CoverOB1

namespace Minimality.A20

variable {x : Fin 7 → ℝ³}

/-- the parameter `lambda = f2(x3)/f2(x6)` -/
noncomputable def a20Lam (F : S0xFac 9 s0x_S24 x) : ℝ := F.f 2 (x 3) / F.f 2 (x 6)

/-- the view `U` (positive multiple `p U`): `x3 - (1-lambda) x2 - lambda x6` -/
noncomputable def a20View (F : S0xFac 9 s0x_S24 x) : ℝ³ := (x 3 - x 2) + a20Lam F • (x 2 - x 6)

private theorem inner_view (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, a20View F⟫ = (F.f t (x 3) - F.f t (x 2)) + a20Lam F * (F.f t (x 2) - F.f t (x 6)) := by
  simp only [a20View, inner_add_right, real_inner_smul_right, S0xFac.inner_sub]

private theorem lam_pos (F : S0xFac 9 s0x_S24 x) : 0 < a20Lam F :=
  div_pos_of_neg_of_neg (F.neg 2 3 (by decide)) (F.neg 2 6 (by decide))

theorem lam_mul (F : S0xFac 9 s0x_S24 x) : a20Lam F * F.f 2 (x 6) = F.f 2 (x 3) := by
  have := (F.neg 2 6 (by decide)).ne
  unfold a20Lam; field_simp

/-- facing `N2 . V236 >= 0` gives `footLam <= lambda`. -/
private theorem lam_gt (F : S0xFac 9 s0x_S24 x) (h2 : 0 ≤ ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫) :
    footLam (x 2) (x 6) (x 3) ≤ a20Lam F := by
  rw [U36f.inner_V236, F.zero 2 2 (by decide)] at h2
  have h6 := F.neg 2 6 (by decide)
  have := lam_mul F
  by_contra hn
  push Not at hn
  linarith only [h2, this, mul_pos (sub_pos.2 hn) (neg_pos.2 h6)]

/-- `lambda < r`, from `omega3 > 0` (`p + q + r > 1`): the view is on the correct side of facet `012`. -/
theorem lam_lt_r (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega3 x) : a20Lam F < oblX6 x 3 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have h3 := B17.b17_frep F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h3
  have hu : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h6 := F.neg 2 6 (by decide)
  have hpos : 0 < oblX0 x 3 * (1 + omega3 x) := mul_pos hp (by linarith)
  have key : F.f 2 (x 3) - oblX6 x 3 * F.f 2 (x 6) = (-F.f 2 (x 1)) * (oblX0 x 3 * (1 + omega3 x)) := by
    linear_combination h3 + F.f 2 (x 1) * hwp
  have hpos2 : 0 < F.f 2 (x 3) - oblX6 x 3 * F.f 2 (x 6) := by
    rw [key]; exact mul_pos (neg_pos.2 hu) hpos
  have := lam_mul F
  by_contra hn
  push Not at hn
  linarith only [hpos2, this, mul_nonneg (sub_nonneg.2 hn) (neg_nonneg.2 h6.le)]

/-! ### facet values at the view -/

theorem n2_view (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, a20View F⟫ = 0 := by
  rw [inner_view, F.zero 2 2 (by decide)]; linear_combination (-1 : ℝ) * lam_mul F

private theorem n7_view (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, a20View F⟫ = 0 := by
  rw [inner_view, F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring

private theorem n0_view (F : S0xFac 9 s0x_S24 x) (h : a20Lam F < oblX6 x 3) : ⟪F.N 0, a20View F⟫ < 0 := by
  rw [inner_view]
  have h3 := B17.b17_frep F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h3
  have h6 := F.neg 0 6 (by decide)
  rw [F.zero 0 2 (by decide)]
  nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 h6)]

private theorem n1_view (F : S0xFac 9 s0x_S24 x) (hl : 1 - oblX2 x 3 < a20Lam F) : ⟪F.N 1, a20View F⟫ < 0 := by
  rw [inner_view]
  have h3 := B17.b17_frep F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h3
  have h2 := F.neg 1 2 (by decide)
  rw [F.zero 1 6 (by decide)]
  nlinarith [mul_pos (sub_pos.2 hl) (neg_pos.2 h2)]

private theorem n5_view (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, a20View F⟫ < 0 := by
  rw [inner_view]
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have h3 := B17.b17_frep F 5 3
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h3
  have h0 := F.neg 5 0 (by decide)
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  nlinarith [mul_pos hp (neg_pos.2 h0)]

private theorem n4_view (F : S0xFac 9 s0x_S24 x) (h4 : 0 ≤ ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫)
    (hl : footLam (x 2) (x 6) (x 3) ≤ a20Lam F) : ⟪F.N 4, a20View F⟫ ≤ 0 := by
  rw [U36f.inner_V236, F.zero 4 6 (by decide)] at h4
  rw [inner_view, F.zero 4 6 (by decide)]
  have h2 := F.neg 4 2 (by decide)
  linarith only [h4, mul_nonneg (sub_nonneg.2 hl) (neg_pos.2 h2).le]

private theorem n3_view (F : S0xFac 9 s0x_S24 x) (h1 : a20Lam F < 1) : 0 < ⟪F.N 3, a20View F⟫ := by
  rw [inner_view, F.zero 3 3 (by decide)]
  have h2 := F.neg 3 2 (by decide)
  have h6 := F.neg 3 6 (by decide)
  have := lam_pos F
  linarith only [mul_pos (sub_pos.2 h1) (neg_pos.2 h2), mul_pos this (neg_pos.2 h6)]

private theorem n6_view (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, a20View F⟫ := by
  rw [inner_view, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]
  have h6 := F.neg 6 6 (by decide)
  nlinarith [mul_pos (lam_pos F) (neg_pos.2 h6)]

theorem n8_view (F : S0xFac 9 s0x_S24 x) (h1 : a20Lam F < 1) : 0 < ⟪F.N 8, a20View F⟫ := by
  rw [inner_view, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
  have h2 := F.neg 8 2 (by decide)
  nlinarith [mul_pos (sub_pos.2 h1) (neg_pos.2 h2)]

private theorem n7_E1 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
  rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 1 (by decide)]

/-! ### depths -/

theorem y26_view (F : S0xFac 9 s0x_S24 x) (hl : footLam (x 2) (x 6) (x 3) ≤ a20Lam F) :
    ⟪x 6, a20View F⟫ ≤ ⟪x 2, a20View F⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hlam : footLam (x 2) (x 6) (x 3) * ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 3, x 2 - x 6⟫ := by
    unfold footLam; field_simp
  have e : ⟪x 2, a20View F⟫ - ⟪x 6, a20View F⟫ =
      (a20Lam F - footLam (x 2) (x 6) (x 3)) * ⟪x 2 - x 6, x 2 - x 6⟫ := by
    rw [← inner_sub_left]
    simp only [a20View, inner_add_right, real_inner_smul_right]
    have c : ⟪x 2 - x 6, x 3 - x 2⟫ = -⟪x 2 - x 3, x 2 - x 6⟫ := by
      rw [show x 3 - x 2 = -(x 2 - x 3) by abel, inner_neg_right, real_inner_comm]
    rw [c, ← hlam]; ring
  linarith only [e, mul_nonneg (sub_nonneg.2 hl) hd.le]

/-! ### the theorem -/

def a20Rim : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
private theorem a20Rim_inj : Function.Injective a20Rim := by decide
private theorem a20Rim_cyc : S0xCycUD s0x_S24 a20Rim {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide +kernel

/-- **A20 first orbit.**  Facings `N2, N4 >= 0` at `V236`, `omega3 > 0`, `r <= 1`, OB1 and the hole rows
(for `1 - q < lam`), and the single endpoint comparison (3) `y2 < y0` at the view give `Gen.LexAny F`
(lex view `(U, x2 - x6, x2 - x1)`, rim `0-2-6-4`).  The first tilt breaks the tie of `x2` and `x6` at `N2 = 0`
and the zero of facet 4 at `N4 = 0`. -/
theorem a20_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (hr : oblX6 x 3 ≤ 1) (hω : 0 < omega3 x)
    (h2 : 0 ≤ ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫) (h4 : 0 ≤ ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫)
    (h3 : ⟪x 2, a20View F⟫ < ⟪x 0, a20View F⟫) : Gen.LexAny F := by
  obtain ⟨c1, -⟩ := U36g.lam_bounds F hO hR
  have hg := lam_gt F h2
  have hlr := lam_lt_r F hω
  have hl1 : a20Lam F < 1 := by linarith
  have s0 := n0_view F hlr
  have s1 := n1_view F (by linarith)
  have s5 := n5_view F
  have s4 := n4_view F h4 hg
  have s3 := n3_view F hl1
  have s6 := n6_view F
  have s8 := n8_view F hl1
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have e2 : 0 < ⟪F.N 2, x 2 - x 6⟫ := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have e4 : 0 < -⟪F.N 4, x 2 - x 6⟫ := by
    rw [F.inner_sub, F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)]
  have e7 : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  refine B17.gen_closer F a20Rim (by norm_num) a20Rim_inj _ _ a20Rim_cyc (a20View F) (x 2 - x 6) (x 2 - x 1)
    ?_ ?_ [(2, 1), (1, 0)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨n2_view F, Or.inl e2⟩
    · exact Or.inl s3
    · exact Or.inl s6
    · exact Or.inr ⟨n7_view F, Or.inr ⟨e7, n7_E1 F⟩⟩
    · exact Or.inl s8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 s0)
    · exact Or.inl (neg_pos.2 s1)
    · rcases s4.lt_or_eq with h | h
      · exact Or.inl (neg_pos.2 h)
      · exact Or.inr ⟨by rw [h, neg_zero], Or.inl e4⟩
    · exact Or.inl (neg_pos.2 s5)
  · have y26 := y26_view F hg
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show B17.LL x _ _ _ 6 2
      rcases y26.lt_or_eq with h | h
      · exact B17.ll_of_lt h
      · refine B17.ll_of_eq_lt h ?_
        show ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫
        rw [inner_sub_left] at hd; linarith
    · show B17.LL x _ _ _ 2 0
      exact B17.ll_of_lt h3

/-- **Mirror (4).**  The same theorem for the `pi24`-mirror point `x ∘ pi24` (hypotheses and view of
`sym24 F`), transported by `Sym.lexAny_sym`. -/
theorem a20_lexAny_mirror (F : S0xFac 9 s0x_S24 x) (hO : OB1 (x ∘ Sym.pi24))
    (hR : LC126Red.HoleRows (x ∘ Sym.pi24)) (hr : oblX6 (x ∘ Sym.pi24) 3 ≤ 1)
    (hω : 0 < omega3 (x ∘ Sym.pi24))
    (h2 : 0 ≤ ⟪(Sym.sym24 F).N 2, footVec ((x ∘ Sym.pi24) 2) ((x ∘ Sym.pi24) 6) ((x ∘ Sym.pi24) 3)⟫)
    (h4 : 0 ≤ ⟪(Sym.sym24 F).N 4, footVec ((x ∘ Sym.pi24) 2) ((x ∘ Sym.pi24) 6) ((x ∘ Sym.pi24) 3)⟫)
    (h3 : ⟪(x ∘ Sym.pi24) 2, a20View (Sym.sym24 F)⟫ < ⟪(x ∘ Sym.pi24) 0, a20View (Sym.sym24 F)⟫) :
    Gen.LexAny F :=
  Sym.lexAny_sym F (a20_lexAny (Sym.sym24 F) hO hR hr hω h2 h4 h3)

end Minimality.A20
