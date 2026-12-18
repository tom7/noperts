module

public import Minimality.A66

@[expose] public section

set_option autoImplicit false

/-!
# A70: the shifted-edge split `R = -xs A + y B + f C` (Astra A69 sec. 3), general in `(xs, y, f)`

Frame `x1 = 0`, `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`, rim `1-2-5-3-4-6` (`A66.rim6`), base `12`, corner `4`,
up facets `5, 6, 7, 8`, down facets `0, 1, 2, 3, 4`.  Same rows as `A66.split_N`, but a single (non-lex) view.
-/

namespace Minimality.A70

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66

variable {x : Fin 7 → ℝ³}

/-- `z0 < 0` at `R` (OB1 and `xs, y, f` with `xs > 0`, `y, f ≥ 0`). -/
theorem z0_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 ≤ y) (hf : 0 ≤ f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) : ⟪x 0 - x 1, R⟫ < 0 := by
  obtain ⟨-, h00, -, -, h01, h02⟩ := A585.slice_data F hCR.1
  rw [hR, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  nlinarith [mul_pos hx h00, mul_nonneg hy (neg_nonneg.2 h01), mul_nonneg hf (neg_nonneg.2 h02)]

/-- `z3 > z4` from `z5 > z4`, `z4 > z1`, `z0 < z1`-side: Astra's identity
`z3 - z4 = t (z5 - z4) + (s + t - 1)(z4 - z0)`. -/
theorem z3_gt_z4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (R : ℝ³)
    (h0 : ⟪x 0 - x 1, R⟫ < 0) (h41 : 0 < ⟪x 4 - x 1, R⟫) (h54 : 0 < ⟪x 5 - x 4, R⟫) :
    0 < ⟪x 3 - x 4, R⟫ := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  have e : ⟪x 3 - x 0, R⟫ = s * ⟪x 4 - x 0, R⟫ + t * ⟪x 5 - x 0, R⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [inner_sub_left] at e h0 h41 h54 ⊢
  nlinarith [mul_pos ht h54, mul_pos hst (show 0 < ⟪x 4, R⟫ - ⟪x 0, R⟫ by linarith)]

/-- The four automatic facet signs. -/
theorem auto_facets (F : S0xFac 9 s0x_S24 x) {xs y f : ℝ} (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) :
    ⟪F.N 0, R⟫ < 0 ∧ ⟪F.N 1, R⟫ < 0 ∧ 0 < ⟪F.N 5, R⟫ ∧ 0 < ⟪F.N 7, R⟫ := by
  have e : ∀ k : Fin 9, ⟪F.N k, R⟫ = -xs * (F.f k (x 0) - F.f k (x 1)) + y * (F.f k (x 2) - F.f k (x 1)) +
      f * (F.f k (x 6) - F.f k (x 1)) := by
    intro k
    rw [hR, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    nlinarith [mul_pos hf (neg_pos.2 (F.neg 0 6 (by decide)))]
  · rw [e, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [mul_pos hy (neg_pos.2 (F.neg 1 2 (by decide)))]
  · rw [e, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    nlinarith [mul_pos hx (neg_pos.2 (F.neg 5 0 (by decide)))]
  · rw [e, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    rw [F.inner_sub] at hA7
    nlinarith [mul_pos hx (neg_pos.2 hA7), mul_pos (add_pos hy hf) (neg_pos.2 (F.neg 7 1 (by decide)))]

/-- The two automatic determinant rises (edges `25` and `61`), times `dd`. -/
theorem auto_dets (F : S0xFac 9 s0x_S24 x) {xs y f : ℝ} (hx : 0 < xs) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 2 - x 1) R ∧
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * -1 * det3 (x 1 - x 6) (x 2 - x 1) R := by
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hf5 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hRc : R = (-xs) • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1) := by rw [hR]
  have c5 := coord_eq F 5
  have E25 : x 5 - x 2 = oblX0 x 5 • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, c5]; module
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  constructor
  · rw [det3_cc E25 hB hRc]
    nlinarith [mul_pos (add_pos (mul_pos hd hf) (mul_pos hx hf5)) hdd0]
  · rw [det3_cc E61 hB hRc]
    nlinarith [mul_pos hx hdd0]

/-- **The shifted-edge split.**  View `R = -xs A + y B + f C` (`x1 = 0` frame), rim `1-2-5-3-4-6`, base `12`,
corner `4`.  `dd = det3 A B C` (`σ`). -/
theorem shiftSplit (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    -- non-automatic facet rows
    (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ < 0)
    (n6 : 0 < ⟪F.N 6, R⟫) (n8 : 0 < ⟪F.N 8, R⟫)
    -- determinant guards (rises `53 > 0`, `34 > 0`, `46 < 0`; `25`, `61` are automatic)
    (g53 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) R)
    (g34 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 2 - x 1) R)
    (g46 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 2 - x 1) R < 0)
    -- depth rows (`z3 > z4` is derived)
    (z6 : 0 < ⟪x 4 - x 6, R⟫) (z1 : 0 < ⟪x 4 - x 1, R⟫) (z2 : 0 < ⟪x 2 - x 4, R⟫)
    (z5 : 0 < ⟪x 5 - x 4, R⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨d25, d61⟩ := auto_dets F hx hf hR
  have h0 := z0_neg F hCR hx hy.le hf.le hR
  have z3 := z3_gt_z4 F hCR R h0 z1 z5
  have hfac : ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
  refine Gen.splitAny_of_lex3 F (by norm_num) rim6 rim6_inj patU rim6_patU R 0 0 hfac
    0 4 (by decide) (by decide) (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases rows6 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z2 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z5 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z5 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z3 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z3 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 4 - x 3) (x 2 - x 1) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z6 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 6 - x 4) (x 2 - x 1) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z6 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z1 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩

/-- **`pi24` reflection** of `shiftSplit` (`B <-> C`, `x2 <-> x6`, `x4 <-> x5`, facets `0 1`, `2 4`, `6 8` swapped).
`hCR'` is the mirror domain fact (`G13Assembly2.coreRest_mirror` gives it from `hCR` unless Rupert).
View `R = -xs A + y C + f B`, rim `1-6-4-3-5-2`. -/
theorem shiftSplit_refl (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR' : CoreRestDomain (x ∘ Sym.pi24) (Sym.sym24 F) s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 6 - x 1) + f • (x 2 - x 1))
    (n2 : ⟪F.N 4, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 2, R⟫ < 0)
    (n6 : 0 < ⟪F.N 8, R⟫) (n8 : 0 < ⟪F.N 6, R⟫)
    (g53 : 0 < det3 (x 0 - x 1) (x 6 - x 1) (x 2 - x 1) * det3 (x 3 - x 4) (x 6 - x 1) R)
    (g34 : 0 < det3 (x 0 - x 1) (x 6 - x 1) (x 2 - x 1) * det3 (x 5 - x 3) (x 6 - x 1) R)
    (g46 : det3 (x 0 - x 1) (x 6 - x 1) (x 2 - x 1) * det3 (x 2 - x 5) (x 6 - x 1) R < 0)
    (z6 : 0 < ⟪x 5 - x 2, R⟫) (z1 : 0 < ⟪x 5 - x 1, R⟫) (z2 : 0 < ⟪x 6 - x 5, R⟫)
    (z5 : 0 < ⟪x 4 - x 5, R⟫) : Gen.SplitAny F :=
  Sym.splitAny24_sym F (shiftSplit (Sym.sym24 F) hCR' hx hy hf hR n2 n3 n4 n6 n8 g53 g34 g46 z6 z1 z2 z5)

end Minimality.A70
