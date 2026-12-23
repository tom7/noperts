module

public import Minimality.O38Pencil

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.B17Bridge
open Minimality.O38Pencil
open Minimality.H38

namespace Minimality.O38SubC

variable {x : Fin 7 → ℝ³}

/-! ## linear algebra in `ℝ³` -/

/-- three pairwise orthogonal nonzero vectors give an orthogonal expansion of the inner product. -/
theorem orth3_inner (e w n m q : ℝ³) (he : e ≠ 0) (hw : w ≠ 0) (hn : n ≠ 0)
    (hew : ⟪e, w⟫ = 0) (hen : ⟪e, n⟫ = 0) (hwn : ⟪w, n⟫ = 0) :
    ⟪m, q⟫ = ⟪m, e⟫ * ⟪q, e⟫ / ⟪e, e⟫ + ⟪m, w⟫ * ⟪q, w⟫ / ⟪w, w⟫ + ⟪m, n⟫ * ⟪q, n⟫ / ⟪n, n⟫ := by
  have ne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have nw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have nn : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 hn
  let v : Fin 3 → ℝ³ := ![‖e‖⁻¹ • e, ‖w‖⁻¹ • w, ‖n‖⁻¹ • n]
  have hn1 : ∀ z : ℝ³, z ≠ 0 → ⟪‖z‖⁻¹ • z, ‖z‖⁻¹ • z⟫ = 1 := fun z hz => by
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [v] using hn1 e he
    · simp [v, real_inner_smul_left, real_inner_smul_right, hew]
    · simp [v, real_inner_smul_left, real_inner_smul_right, hen]
    · simp [v, real_inner_smul_left, real_inner_smul_right, real_inner_comm e w, hew]
    · simpa [v] using hn1 w hw
    · simp [v, real_inner_smul_left, real_inner_smul_right, hwn]
    · simp [v, real_inner_smul_left, real_inner_smul_right, real_inner_comm e n, hen]
    · simp [v, real_inner_smul_left, real_inner_smul_right, real_inner_comm w n, hwn]
    · simpa [v] using hn1 n hn
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  let bs : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by simpa using hon)
  have hb : ∀ i, bs i = v i := fun i => by simp [bs]
  have h := bs.sum_inner_mul_inner m q
  rw [← h]
  simp only [Fin.sum_univ_three, hb, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm e q, real_inner_comm w q, real_inner_comm n q]
  field_simp

theorem span_of_perp (Z a b Q : ℝ³) (hZ : Z ≠ 0) (ha : ⟪a, Z⟫ = 0) (hb : ⟪b, Z⟫ = 0)
    (hQ : ⟪Q, Z⟫ = 0) (hli : LinearIndependent ℝ ![a, b]) : ∃ u v : ℝ, Q = u • a + v • b := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
  have hP := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hZ
  have mem : ∀ y : ℝ³, ⟪y, Z⟫ = 0 → y ∈ (ℝ ∙ Z)ᗮ := fun y hy =>
    (Submodule.mem_orthogonal_singleton_iff_inner_left).2 hy
  let ab : Fin 2 → (ℝ ∙ Z)ᗮ := ![⟨a, mem a ha⟩, ⟨b, mem b hb⟩]
  have hab : LinearIndependent ℝ ab := by
    apply LinearIndependent.of_comp (ℝ ∙ Z)ᗮ.subtype
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  let bas := basisOfLinearIndependentOfCardEqFinrank hab (by simp [hP])
  have h1 := bas.sum_repr ⟨Q, mem Q hQ⟩
  have h2 := congrArg Subtype.val h1
  refine ⟨bas.repr ⟨Q, mem Q hQ⟩ 0, bas.repr ⟨Q, mem Q hQ⟩ 1, ?_⟩
  rw [Fin.sum_univ_two] at h2
  have e0 : (bas 0 : ℝ³) = a := by simp [bas, ab]
  have e1 : (bas 1 : ℝ³) = b := by simp [bas, ab]
  simp only [Submodule.coe_add, Submodule.coe_smul, e0, e1] at h2
  exact h2.symm

theorem tilt_exists_dot (a b : ℝ³) (hli : LinearIndependent ℝ ![a, b]) (e1 e2 : ℝ) :
    ∃ T : ℝ³, ⟪a, T⟫ = e1 ∧ ⟪b, T⟫ = e2 := by
  have hl := LinearIndependent.pair_iff.1 hli
  have hb0 : b ≠ 0 := by
    intro h; have := hl 0 1 (by simp [h]); simp at this
  have hbb : 0 < ⟪b, b⟫ := real_inner_self_pos.2 hb0
  have hw : ⟪b, b⟫ • a - ⟪a, b⟫ • b ≠ 0 := by
    intro h
    have := (hl (⟪b, b⟫) (-⟪a, b⟫) (by rw [← h]; module)).1
    linarith
  have hD : 0 < ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
    have h1 := real_inner_self_pos.2 hw
    have h2 : ⟪⟪b, b⟫ • a - ⟪a, b⟫ • b, ⟪b, b⟫ • a - ⟪a, b⟫ • b⟫ =
        ⟪b, b⟫ * (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm a b]
      ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 hbb.le
  set D := ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 with hDdef
  refine ⟨((e1 * ⟪b, b⟫ - e2 * ⟪a, b⟫) / D) • a + ((e2 * ⟪a, a⟫ - e1 * ⟪a, b⟫) / D) • b, ?_, ?_⟩
  · simp only [inner_add_right, real_inner_smul_right]
    field_simp
    rw [hDdef]; ring
  · simp only [inner_add_right, real_inner_smul_right, real_inner_comm a b]
    field_simp
    rw [hDdef]; ring

theorem neg_eps (u v : ℝ) (h : u < 0 ∨ v < 0) :
    ∃ e1 e2 : ℝ, 0 < e1 ∧ 0 < e2 ∧ u * e1 + v * e2 < 0 := by
  rcases h with h | h
  · refine ⟨1, -u / (2 * (|v| + 1)), one_pos, by have := abs_nonneg v; apply div_pos <;> nlinarith only [h, this], ?_⟩
    have hv := le_abs_self v
    have hv' := neg_abs_le v
    have h0 := abs_nonneg v
    have hq : -u / (2 * (|v| + 1)) * (|v| + 1) = -u / 2 := by field_simp
    have : v * (-u / (2 * (|v| + 1))) ≤ |v| * (-u / (2 * (|v| + 1))) := by
      apply mul_le_mul_of_nonneg_right hv
      apply div_nonneg <;> nlinarith only [h, hv, hv']
    nlinarith
  · refine ⟨-v / (2 * (|u| + 1)), 1, by have := abs_nonneg u; apply div_pos <;> nlinarith, one_pos, ?_⟩
    have hu := le_abs_self u
    have h0 := abs_nonneg u
    have hq : -v / (2 * (|u| + 1)) * (|u| + 1) = -v / 2 := by field_simp
    have : u * (-v / (2 * (|u| + 1))) ≤ |u| * (-v / (2 * (|u| + 1))) := by
      apply mul_le_mul_of_nonneg_right hu
      apply div_nonneg <;> nlinarith
    nlinarith

/-! ## the tilted lex view at the `256` normal -/

section tilt
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem lexT (t : Fin 9) (b d1 : ℝ³) : LP F b d1 (F.N t) t ∨ LN F b d1 (F.N t) t := by
  rcases lt_trichotomy ⟪F.N t, b⟫ 0 with h | h | h
  · exact Or.inr (ln_neg F h)
  · rcases lt_trichotomy ⟪F.N t, d1⟫ 0 with h' | h' | h'
    · exact Or.inr (ln_tie F h h')
    · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h', real_inner_self_pos.2 (N_ne_zero F t)⟩⟩)
    · exact Or.inl (lp_tie F h h')
  · exact Or.inl (lp_pos F h)

theorem tilt_false {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hI : In1 x h)
    (hH : Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2 = 1)
    (hF2 : Fv F 2 h < 0) (hF6 : 0 < Fv F 6 h) (hF3 : Fv F 3 h = 0)
    (T : ℝ³) (h1 : 0 < ⟪x 5 - x 2, T⟫) (h2 : 0 < ⟪x 2 - x 6, T⟫) (h3 : ⟪F.N 3, T⟫ < 0) : False := by
  have hnl := h38_hnl hF
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hI
  have p7 : 0 < Fv F 7 h := F7_pos F hF hI
  have hz5 : ⟪x 5 - x 1, Zv x h⟫ = 1 := by rw [zdepth F h 5]; exact hH
  have hm45 := min45 F hF hI
  have e3 : ⟪F.N 3, Zv x h⟫ = 0 := hF3
  have bas : ∀ d2 : ℝ³, LN F (Zv x h) T d2 0 ∧ LN F (Zv x h) T d2 1 ∧ LN F (Zv x h) T d2 5 ∧
      LP F (Zv x h) T d2 7 := fun d2 => basic_facets F hF hI T d2
  have n2 : ∀ d2 : ℝ³, LN F (Zv x h) T d2 2 := fun d2 => ln_neg F hF2
  have n3 : ∀ d2 : ℝ³, LN F (Zv x h) T d2 3 := fun d2 => ln_tie F e3 h3
  have u6 : ∀ d2 : ℝ³, LP F (Zv x h) T d2 6 := fun d2 => lp_pos F hF6
  have l62 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 6) (zt x (Zv x h) T d2 2) := fun d2 =>
    lt_tie h (Zv x h) T d2 rfl 6 2 (by rw [v6, v2]) h2
  have l25 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 2) (zt x (Zv x h) T d2 5) := fun d2 =>
    lt_tie h (Zv x h) T d2 rfl 2 5 (by rw [v2, hz5]) h1
  have l63 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 6) (zt x (Zv x h) T d2 3) := fun d2 =>
    lt_strict h (Zv x h) T d2 rfl 6 3 (by rw [v6]; exact z3)
  have l06 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 0) (zt x (Zv x h) T d2 6) := fun d2 =>
    lt_strict h (Zv x h) T d2 rfl 0 6 (by rw [v0, v6]; exact hI.2.2)
  have l45 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 4) (zt x (Zv x h) T d2 3) ∨
      LexLt3 (zt x (Zv x h) T d2 5) (zt x (Zv x h) T d2 3) := fun d2 => by
    rcases hm45 with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) T d2 rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) T d2 rfl 5 3 hm)
  have up4 : ∀ d2 : ℝ³, 0 ≤ Fv F 4 h → LP F (Zv x h) T d2 4 → False := by
    intro d2 h4 u4
    have h8 := F8_pos_of_F4 F hF hI h4
    exact hnl (rC F (Zv x h) T d2 u4 (u6 d2) (bas d2).2.2.2 (lp_pos F h8) (bas d2).1 (bas d2).2.1
      (n2 d2) (n3 d2) (bas d2).2.2.1 (l06 d2) (l62 d2) (l25 d2) (l45 d2))
  have dn4 : LN F (Zv x h) T (F.N 8) 4 → False := by
    intro n4
    rcases lexT F 8 (Zv x h) T with u8 | n8
    · exact hnl (rB F (Zv x h) T (F.N 8) (u6 _) (bas _).2.2.2 u8 (bas _).1 (bas _).2.1 (n2 _) (n3 _)
        n4 (bas _).2.2.1 (l62 _) (l25 _) (l45 _))
    · exact hnl (rA F (Zv x h) T (F.N 8) (u6 _) (bas _).2.2.2 (bas _).1 (bas _).2.1 (n2 _) (n3 _)
        n4 (bas _).2.2.1 n8 (l62 _) (l25 _) (l63 _))
  rcases lt_trichotomy (Fv F 4 h) 0 with h4 | h4 | h4
  · exact dn4 (ln_neg F h4)
  · have e4 : ⟪F.N 4, Zv x h⟫ = 0 := h4
    rcases lt_trichotomy ⟪F.N 4, T⟫ 0 with c | c | c
    · exact dn4 (ln_tie F e4 c)
    · exact up4 (F.N 4) h4.ge (Or.inr ⟨e4, Or.inr ⟨c, real_inner_self_pos.2 (N_ne_zero F 4)⟩⟩)
    · exact up4 (F.N 8) h4.ge (lp_tie F e4 c)
  · exact up4 (F.N 8) h4.le (lp_pos F h4)

end tilt

/-! ## `W` data -/

section wdata
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem Wn_expand (hAB : A025 x + B025 x ≠ 0) :
    Wn x = ((A025 x * o5_of x + delta012 x) / (A025 x + B025 x)) • (x 0 - x 1) +
      ((B025 x * o5_of x - delta012 x) / (A025 x + B025 x)) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by
  have hk : Yf x 5 2 ≠ 0 := (yf52_pos' F).ne'
  rw [Wn, V025, Minimality.TailR0Cells.emb_frameE_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  match_scalars <;> field_simp; ring

theorem NW_eq (hO : OB1 x) :
    ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * ⟪Wn x, Wn x⟫ := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : A025 x + B025 x ≠ 0 := by unfold A025 B025; linarith
  obtain ⟨d0, d2, d6, -, -, d5⟩ := depth_all F hO
  have hWW : ⟪Wn x, Wn x⟫ = o5_of x * P17 x + S17 x := by
    have e := Wn_expand F hAB
    nth_rewrite 2 [e]
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 0 - x 1), real_inner_comm (x 2 - x 1), real_inner_comm (x 6 - x 1), d0, d2, d6]
    field_simp
    ring
  rw [hWW, d5]
  simp only [S17]
  ring

end wdata

/-! ## `SubC` -/

section subc
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem subC_Q {s t : ℝ} (hF : H38Facts x F s t) (hI : In1 x (Hh x))
    (hH : Yf x 5 0 * Hh x + Yf x 5 1 + Yf x 5 2 = 1)
    (hF2 : Fv F 2 (Hh x) < 0) (hF6 : 0 < Fv F 6 (Hh x)) (hF3 : Fv F 3 (Hh x) = 0) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ F.N 3 = u • (x 5 - x 2) + v • (x 2 - x 6) := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  -- the plane of `Z(H)`
  have hz5 : ⟪x 5 - x 1, Zv x (Hh x)⟫ = 1 := by rw [zdepth F (Hh x) 5]; exact hH
  obtain ⟨v0, v2, v6⟩ := dz_vals F (Hh x)
  have hZ : Zv x (Hh x) ≠ 0 := by
    intro h; rw [h, inner_zero_right] at v2; exact one_ne_zero v2.symm
  have hper1 : ⟪x 5 - x 2, Zv x (Hh x)⟫ = 0 := by
    rw [zdiff (Hh x) 5 2, hz5, v2]; ring
  have hper2 : ⟪x 2 - x 6, Zv x (Hh x)⟫ = 0 := by
    rw [zdiff (Hh x) 2 6, v2, v6]; ring
  have hli : LinearIndependent ℝ ![x 5 - x 2, x 2 - x 6] := by
    rw [LinearIndependent.pair_iff]
    intro α β hαβ
    have h7 : ⟪F.N 7, α • (x 5 - x 2) + β • (x 2 - x 6)⟫ = 0 := by rw [hαβ, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h7
    have hneg := F.neg 7 5 (by decide)
    have hα : α = 0 := by
      have : α * F.f 7 (x 5) = 0 := by linear_combination h7
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hneg.ne
    subst hα
    refine ⟨rfl, ?_⟩
    simp only [zero_smul, zero_add] at hαβ
    rcases smul_eq_zero.1 hαβ with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) (hinj.ne (by decide))
  obtain ⟨u, v, hQ⟩ := span_of_perp (Zv x (Hh x)) (x 5 - x 2) (x 2 - x 6) (F.N 3) hZ hper1 hper2 hF3 hli
  have huv : 0 ≤ u ∧ 0 ≤ v := by
    by_contra hn
    have hn' : u < 0 ∨ v < 0 := by
      by_contra h'; push Not at h'; exact hn h'
    obtain ⟨e1, e2, he1, he2, hlt⟩ := neg_eps u v hn'
    obtain ⟨T, hT1, hT2⟩ := tilt_exists_dot _ _ hli e1 e2
    refine tilt_false F hF hI hH hF2 hF6 hF3 T (by rw [hT1]; exact he1) (by rw [hT2]; exact he2) ?_
    rw [hQ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hT1, hT2]
    exact hlt
  exact ⟨u, v, huv.1, huv.2, hQ⟩

theorem subC_ME {s t : ℝ} (hF : H38Facts x F s t) {u v : ℝ} (hv : 0 ≤ v)
    (hQ : F.N 3 = u • (x 5 - x 2) + v • (x 2 - x 6)) :
    ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hws : 0 < ⟪F.N 3, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0 := ⟨hF.ws3, hF.ws⟩
  have hWne : Wn x ≠ 0 := by
    intro h; have := hws.1; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hMW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := hF.mW
  have hMQ : ⟪x 4 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hQE : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; have := F.neg 3 2 (by decide); linarith
  have hMN2 : ⟪x 4 - x 0, F.N 2⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 0 (by decide)]; have := F.neg 2 4 (by decide); linarith
  have hQN2 : 0 ≤ ⟪F.N 3, F.N 2⟫ := by
    have ha : ⟪x 5 - x 2, F.N 2⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]; ring
    have hb : 0 < ⟪x 2 - x 6, F.N 2⟫ := by
      rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide)]; have := F.neg 2 6 (by decide); linarith
    rw [hQ, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha]
    linarith only [mul_nonneg hv hb.le, hv, hb]
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hNN2 : 0 < ⟪F.N 2, F.N 2⟫ := real_inner_self_pos.2 hN2ne
  have hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0 := by
    have key := orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 4 - x 0) (F.N 3) hEne hWne hN2ne hEW hEN2 hWN2
    rw [hMQ] at key
    by_contra hc
    push Not at hc
    have t1 : ⟪x 4 - x 0, x 2 - x 0⟫ * ⟪F.N 3, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hQE) hEE
    have t2 : ⟪x 4 - x 0, Wn x⟫ * ⟪F.N 3, Wn x⟫ / ⟪Wn x, Wn x⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hws.1, hMW]) hWW.le
    have t3 : ⟪x 4 - x 0, F.N 2⟫ * ⟪F.N 3, F.N 2⟫ / ⟪F.N 2, F.N 2⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hMN2, hQN2]) hNN2.le
    linarith
  have hMN : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 := by
    have key := orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 4 - x 0) (x 5 - x 0) hEne hWne hN2ne hEW hEN2 hWN2
    have nE : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact h38_hb2 hF
    have nW : 0 < ⟪x 5 - x 0, Wn x⟫ := by
      rw [NW_eq F hO]; exact mul_pos (yf52_pos' F) hWW
    have nN2 : ⟪x 5 - x 0, F.N 2⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
    rw [nN2] at key
    have t1 : ⟪x 4 - x 0, x 2 - x 0⟫ * ⟪x 5 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hME, nE]) hEE.le
    have t2 : ⟪x 4 - x 0, Wn x⟫ * ⟪x 5 - x 0, Wn x⟫ / ⟪Wn x, Wn x⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hMW, nW]) hWW.le
    rw [key]
    simp only [mul_zero, zero_div, add_zero]
    linarith
  exact ⟨hME, hMN⟩

theorem subC {s t : ℝ} (hF : H38Facts x F s t) (hOpen : Open38 x)
    (h5 : R5 x < 1) (hF2 : Fv F 2 (Hh x) < 0) (hF6 : 0 < Fv F 6 (Hh x)) (hF3 : Fv F 3 (Hh x) = 0) :
    1 ≤ t ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0 := by
  have hI := In1_Hh F hF h5
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  obtain ⟨u, v, hu, hv, hQ⟩ := subC_Q F hF hI hH hF2 hF6 hF3
  obtain ⟨hME, hMN⟩ := subC_ME F hF hv hQ
  refine ⟨?_, hME⟩
  have e : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, h38_hx3 hF]; module
  have hop := hOpen.2
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hop
  have hNN := inner_F5_pos F
  have hs := h38_hs hF
  by_contra hlt
  push Not at hlt
  linarith only [mul_nonneg hs.le (neg_nonneg.2 hMN), mul_pos hNN (sub_pos.2 hlt), hop, hs, hMN,
    hNN, hlt]

theorem subC_holds : SubC x F :=
  fun hF hOpen h5 hF2 hF6 hF3 => subC F (h38Facts_of_b17 hF) hOpen h5 hF2 hF6 hF3

/-- `open38_reduce` with `SubC` discharged. -/
private theorem open38_reduce' (sA : SubA x F) (sB : SubB x F) {s t : ℝ} (hF : B17Facts x F s t)
    (hO : Open38 x) :
    1 ≤ R5 x ∨ (chi x < 0 ∧ 0 ≤ Fv F 2 (Hh x)) ∨
      (Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x ∧ Fv F 6 (Hh x) ≤ 0) ∨
      (1 ≤ t ∧ Fv F 3 (Hh x) = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) :=
  open38_reduce F sA sB (subC_holds F) hF hO

/-- Astra A30 (10) on `ResOpen38` with all three exception lemmas discharged. -/
theorem open38_reduce_full {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x) :
    1 ≤ R5 x ∨ (chi x < 0 ∧ 0 ≤ Fv F 2 (Hh x)) ∨
      (Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x ∧ Fv F 6 (Hh x) ≤ 0) ∨
      (1 ≤ t ∧ Fv F 3 (Hh x) = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) :=
  open38_reduce' F (subA_holds F) (fun hF' h5 h6 => subB_holds' F (h38Facts_of_b17 hF') h5 h6) hF hO

end subc

end Minimality.O38SubC
