module

public import MathlibSubset
public import Minimality.A90
public import Minimality.A91

@[expose] public section

set_option autoImplicit false

/-!
# A96: `A90.Z2Nonpos` by Astra A94's common region argument (sec. 1-3a)  -- SKELETON + closers

Views `T(q) = Tp x q = -A + q.1 B + q.2 C` (`A = x0-x1`, `B = x2-x1`, `C = x6-x1`); in Astra's `T(x,y)` notation
`y = q.1`, `x = q.2`.  Region `Om96` (A94 (11)): `y > 0, x > 0, y < l, n2,n3,n4,n6 < 0, z2 < 0 < z6`.
Sign functions `f = n8(T)`, `g3 = (x3 - x2).T`.
-/

namespace Minimality.A96

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83 Minimality.A89 Minimality.A90 Minimality.A91

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- `l = (lam - m)/p` -/
noncomputable def l96 (x : Fin 7 → ℝ³) : ℝ := ((sdOf x).lam - (sdOf x).m) / (sdOf x).p

private theorem aff_fst_sub (l : ℝ) : IsAff (fun q : ℝ × ℝ => q.1 - l) := ⟨-l, 1, 0, fun q => by ring⟩

/-- the open convex region (A94 (11)) -/
noncomputable def Om96 (F : S0xFac 9 s0x_S24 x) : Set (ℝ × ℝ) :=
  Hneg (fun q => -q.1) ∩ Hneg (fun q => -q.2) ∩ Hneg (fun q => q.1 - l96 x) ∩
  Hneg (fun q => ⟪F.N 2, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 3, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 4, Tp x q⟫) ∩
  Hneg (fun q => ⟪F.N 6, Tp x q⟫) ∩ Hneg (fun q => ⟪x 2 - x 1, Tp x q⟫) ∩ Hneg (fun q => -⟪x 6 - x 1, Tp x q⟫)

private theorem Om96_open (F : S0xFac 9 s0x_S24 x) : IsOpen (Om96 F) :=
  Hneg_open aff_neg_fst |>.inter (Hneg_open aff_neg_snd) |>.inter (Hneg_open (aff_fst_sub (l96 x)))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (aff_neg_inner _ x))

private theorem Om96_convex (F : S0xFac 9 s0x_S24 x) : Convex ℝ (Om96 F) :=
  Hneg_convex aff_neg_fst |>.inter (Hneg_convex aff_neg_snd) |>.inter (Hneg_convex (aff_fst_sub (l96 x)))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (aff_neg_inner _ x))

noncomputable def f96 (F : S0xFac 9 s0x_S24 x) (q : ℝ × ℝ) : ℝ := ⟪F.N 8, Tp x q⟫
noncomputable def g96 (x : Fin 7 → ℝ³) (q : ℝ × ℝ) : ℝ := ⟪x 3 - x 2, Tp x q⟫

/-- rim 1-6-4-3-2 (rotation of `A46b.rimC`; depth chain `3 < 2 < 1 < 6` at positions `3,4,0,1`) -/
def rim16432 : ZMod 5 → Fin 7 := ![1, 6, 4, 3, 2]
private theorem rim16432_inj : Function.Injective rim16432 := by decide
/-- rim 1-6-3-2 (rotation of `A46b.rimD`; minimum `2` at position 3) -/
def rim1632 : ZMod 4 → Fin 7 := ![1, 6, 3, 2]
private theorem rim1632_inj : Function.Injective rim1632 := by decide

/-- closer (a): `f > 0`, `g3 < 0`; rim 1-6-4-3-2, up `{5,7,8}`, down `{0,1,2,3,4,6}` -/
theorem closer_a (c : Ctx x F s t) (q : ℝ × ℝ) (hq : q ∈ Om96 F) (hf : 0 < f96 F q) (hg : g96 x q < 0) :
    Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n6⟩, z2⟩, z6⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n6 z2 z6
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨5, inferInstance, rim16432, {5, 7, 8}, {0, 1, 2, 3, 4, 6}, Tp x q, 0, 0, by norm_num,
    rim16432_inj, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
    · exact Or.inl hf
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_five (fun i => ⟪x (rim16432 i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [g96, inner_sub_left] at hg
      show ⟪x 3, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 2, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z6
      show ⟪x 1, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith

/-- closer (b): `f < 0`, `g3 > 0`; rim 1-6-3-2, up `{5,7}`, down `{0,1,2,3,4,6,8}` -/
theorem closer_b (c : Ctx x F s t) (q : ℝ × ℝ) (hq : q ∈ Om96 F) (hf : f96 F q < 0) (hg : 0 < g96 x q) :
    Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n6⟩, z2⟩, z6⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n6 z2 z6
  have hf' : ⟪F.N 8, Tp x q⟫ < 0 := hf
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨4, inferInstance, rim1632, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, Tp x q, 0, 0, by norm_num,
    rim1632_inj, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_four (fun i => ⟪x (rim1632 i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at z2
      show ⟪x 2, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z6
      show ⟪x 1, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith
    · simp only [g96, inner_sub_left] at hg
      show ⟪x 2, Tp x q⟫ < ⟪x 3, Tp x q⟫
      linarith

/-- (12): `f g3 >= 0` on `Om96` when `¬LexAny` -/
theorem sign_prod96 (c : Ctx x F s t) (hL : ¬ Gen.LexAny F) : ∀ q ∈ Om96 F, 0 ≤ f96 F q * g96 x q := by
  intro q hq
  by_contra h
  push Not at h
  rcases lt_trichotomy (f96 F q) 0 with h1 | h1 | h1
  · exact hL (closer_b c q hq h1 (by nlinarith [mul_pos_of_neg_of_neg h1 h1]))
  · rw [h1] at h; simp at h
  · exact hL (closer_a c q hq h1 (by by_contra h2; push Not at h2; nlinarith))

/-- 2c: non-coincidence, given `(x3-x2).(x3-x6) = Q - lam eta < 0` -/
theorem no_coincide96 (F : S0xFac 9 s0x_S24 x) (hneg : ⟪x 3 - x 2, x 3 - x 6⟫ < 0) :
    ∀ k : ℝ, k ≠ 0 → ∃ q : ℝ × ℝ, g96 x q ≠ k * f96 F q := by
  intro k _
  by_contra hall
  push Not at hall
  have tp : ∀ (v : ℝ³) (q : ℝ × ℝ), ⟪v, Tp x q⟫ =
      -⟪v, x 0 - x 1⟫ + q.1 * ⟪v, x 2 - x 1⟫ + q.2 * ⟪v, x 6 - x 1⟫ := by
    intro v q
    simp only [Tp, inner_add_right, real_inner_smul_right, inner_neg_right]
  have l0 := hall (0, 0)
  have l1 := hall (1, 0)
  have l2 := hall (0, 1)
  simp only [g96, f96] at l0 l1 l2
  rw [tp, tp] at l0 l1 l2
  simp only [zero_mul, add_zero, one_mul] at l0 l1 l2
  have hA : ⟪x 3 - x 2, x 0 - x 1⟫ = k * ⟪F.N 8, x 0 - x 1⟫ := by linarith
  have hB : ⟪x 3 - x 2, x 2 - x 1⟫ = k * ⟪F.N 8, x 2 - x 1⟫ := by linarith
  have hC : ⟪x 3 - x 2, x 6 - x 1⟫ = k * ⟪F.N 8, x 6 - x 1⟫ := by linarith
  have hv : ∀ v : Fin 7, ⟪x 3 - x 2, x v - x 1⟫ = k * (F.f 8 (x v) - F.f 8 (x 1)) := by
    intro v
    rw [← F.inner_sub, Cell2LC.hrep x F v]
    simp only [inner_add_right, real_inner_smul_right, hA, hB, hC]; ring
  have f3 := F.zero 8 3 (by decide)
  have f6 := F.zero 8 6 (by decide)
  have h3 := hv 3
  have h6 := hv 6
  have : ⟪x 3 - x 2, x 3 - x 6⟫ = ⟪x 3 - x 2, x 3 - x 1⟫ - ⟪x 3 - x 2, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [h3, h6, f3, f6] at this
  linarith

/-! ## remaining steps -/

/-- `(x3-x2).(x3-x6) = Q - lam eta <= -lam sigma < 0` under `Q <= lam (theta - lam)`.
Needs: the Gram expansion of `(x3-x2).(x3-x6)` in `sdOf` terms (`Q - lam (1-lam)`), `scA_of`, `sc6_of`. -/
private theorem neg_prod96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    ⟪x 3 - x 2, x 3 - x 6⟫ < 0 := by
  have a := scA_of c
  have hD := DD_pos F
  have iWE : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have iEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have h5 := hT5 (x := x)
  have h4 := hT4 (x := x)
  have e : ⟪x 3 - x 2, x 3 - x 6⟫ = QQ x + WallEdges.lam x * (WallEdges.lam x - 1) * DD x := by
    rw [h5, h4]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, iWE, iEW]
    have : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
    have h2 : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
    rw [this, h2]; ring
  have hq : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hQ' : (sdOf x).Q + (sdOf x).lam * ((sdOf x).lam - 1) < 0 := by
    nlinarith [mul_pos hl (sub_pos.2 a.hθ1)]
  have hl' : WallEdges.lam x = (sdOf x).lam := rfl
  rw [e, hq, hl']
  nlinarith [mul_pos hD (neg_pos.2 hQ')]

/-- `D = h sigma - p R0` (A94 (13)) -/
noncomputable def D96 (x : Fin 7 → ℝ³) : ℝ :=
  (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).p * (sdOf x).R0

private theorem z2Tw (c : Ctx x F s t) (L : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tw x L⟫ =
      DD x * (L * ((sdOf x).Q - (sdOf x).κ * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) +
        (sdOf x).p * (sdOf x).R0 - (sdOf x).h * (1 - (sdOf x).θ)) := by
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have hD := (DD_pos F).ne'
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  rw [← real_inner_smul_left, hv, Tw_eq, gI F, dlt_zero c, hH, hQ, hcDD F]
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  have hθ : th x = (sdOf x).θ := rfl
  rw [hR0, hθ]; ring



/-- `Tp(0,1) = C - A = Tw 0` -/
private theorem Tp_01 (x : Fin 7 → ℝ³) : Tp x (0, 1) = Tw x 0 := by
  simp only [Tp, Tw]; module

/-- (13): `(p + m + h) z2(Tp(0,1)) = -DD * D` (`z2 = i - k` at Astra's `(x,y) = (1,0)`, negative iff `D > 0`) -/
private theorem z2_C96 (c : Ctx x F s t) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (0, 1)⟫ = -(DD x * D96 x) := by
  rw [Tp_01, z2Tw c 0]; unfold D96; ring

private theorem z2_C_neg96 (c : Ctx x F s t) (hD : 0 < D96 x) : ⟪x 2 - x 1, Tp x (0, 1)⟫ < 0 := by
  have a := scA_of c
  have h := z2_C96 c
  have hp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have : 0 < DD x * D96 x := mul_pos (DD_pos F) hD
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hp.le hn]

private theorem lam_pos96 (c : Ctx x F s t) : 0 < (sdOf x).lam := by
  have a := scA_of c
  linarith [a.hm, a.hmL]

private theorem l96_pos (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < l96 x := div_pos (lm_pos c hQ) (scA_of c).hp

theorem ev_lt0 {g : ℝ → ℝ} (hg : Continuous g) (h : g 0 < 0) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), g e < 0 :=
  eventually_nhdsWithin_of_eventually_nhds ((hg.tendsto 0).eventually (gt_mem_nhds h))

theorem ev_gt96 {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < g e :=
  eventually_nhdsWithin_of_eventually_nhds ((hg.tendsto 0).eventually (lt_mem_nhds h))

private theorem n2_01 (c : Ctx x F s t) : ⟪F.N 2, Tp x (0, 1)⟫ < 0 := by
  rw [Tp_01]; exact n2Tw c le_rfl
private theorem n3_01 (c : Ctx x F s t) : ⟪F.N 3, Tp x (0, 1)⟫ < 0 := by
  rw [Tp_01]; exact n3Tw c (by simp)
private theorem n4_01 (c : Ctx x F s t) : ⟪F.N 4, Tp x (0, 1)⟫ = 0 := by
  rw [Tp_01]; exact n4Tw c 0
private theorem n6_01 (c : Ctx x F s t) (h1t : 1 ≤ t) : ⟪F.N 6, Tp x (0, 1)⟫ < 0 := by
  rw [Tp_01]; exact n6Tw c h1t (by simp)
private theorem n8_01 (c : Ctx x F s t) : 0 < ⟪F.N 8, Tp x (0, 1)⟫ := by
  rw [Tp_01]; exact n8Tw c le_rfl
private theorem g3_01 (c : Ctx x F s t) : 0 < ⟪x 3 - x 2, Tp x (0, 1)⟫ := by
  rw [Tp_01, d3Tw c]
  have a := scA_of c
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have := lam_pos96 c
  exact mul_pos (DD_pos F) (by nlinarith [mul_pos this hσ])

private theorem z6_01 (c : Ctx x F s t) : 0 < ⟪x 6 - x 1, Tp x (0, 1)⟫ := by
  have a := scA_of c
  have h2 := z2Tw c 0
  have h6 := d6Tw c 0
  rw [← Tp_01] at h2 h6
  have hs : x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) := by abel
  rw [hs, inner_add_left, h6]
  have hS : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have hD := DD_pos F
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have hpm : 0 < (sdOf x).p + (sdOf x).m := by linarith [a.hp, a.hm]
  have hq1 := mul_pos hpm hσ
  have hq2 := mul_nonneg a.hp.le a.hR0
  have hpos : 0 < DD x * (((sdOf x).p + (sdOf x).m) * (1 - (sdOf x).θ) + (sdOf x).p * (sdOf x).R0) :=
    mul_pos hD (by linarith)
  have : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * (DD x * (1 + 0 * (sdOf x).κ - (sdOf x).θ) +
      ⟪x 2 - x 1, Tp x (0, 1)⟫) =
      DD x * (((sdOf x).p + (sdOf x).m) * (1 - (sdOf x).θ) + (sdOf x).p * (sdOf x).R0) := by
    rw [mul_add, h2]; ring
  exact pos_of_mul_pos_right (this ▸ hpos) hS.le

/-- `n4(B) < 0` (Astra `w4 > 0`): `n4(Tw L) = 0` for `L = 0, 1` -/
private theorem n4B_neg96 (c : Ctx x F s t) : ⟪F.N 4, x 2 - x 1⟫ < 0 := by
  have a := scA_of c
  have e0 := n4Tw c 0
  have e1 := n4Tw c 1
  rw [Tw_frame F] at e0 e1
  simp only [inner_add_right, real_inner_smul_right] at e0 e1
  have hA := n4A_pos F
  have hC : ⟪F.N 4, x 6 - x 1⟫ = ⟪F.N 4, x 0 - x 1⟫ := by linarith
  rw [hC] at e1
  by_contra hn; push Not at hn
  have hmk : 0 < (sdOf x).m - (sdOf x).κ := sub_pos.2 a.hκm
  nlinarith [mul_nonneg hmk.le hn, mul_pos (show 0 < (sdOf x).p + (sdOf x).h + (sdOf x).κ by
    linarith [a.hp, a.hh, a.hκ0]) hA]

/-- `n6(C) < 0` (Astra `J6 < 0`) from `t >= 1` -/
private theorem n6C_neg96 (c : Ctx x F s t) (h1t : 1 ≤ t) : ⟪F.N 6, x 6 - x 1⟫ < 0 := by
  have hJ : A59.J8 (Sym.sym24 F) < 0 := by
    by_contra hh; push Not at hh
    have := A59.t_lt_one' F c.N.1 c.N.2.1 c.N.2.2.1 hh; linarith
  have hneg := F.neg 6 1 (by decide)
  unfold A59.J8 at hJ
  simp only [Sym.sym24_N, Sym.sym24_f] at hJ
  have e1 : (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 1 = x 6 - x 1 := by simp [Sym.pi24]
  have e2 : (x ∘ Sym.pi24) 1 = x 1 := by simp [Sym.pi24]
  have e3 : Sym.sig24 8 = 6 := by decide
  rw [e1, e2, e3] at hJ
  have hd : 0 < -F.f 6 (x 1) := neg_pos.2 hneg
  by_contra hn; push Not at hn
  exact absurd (div_nonneg hn hd.le) (not_le.2 hJ)

/-- `n6(A) > 0` (Astra `I6 > 0`): `p n6A = (lam - m) n6B - (lam + h) n6C` -/
private theorem n6A_pos96 (c : Ctx x F s t) (h1t : 1 ≤ t) : 0 < ⟪F.N 6, x 0 - x 1⟫ := by
  have a := scA_of c
  have hC := n6C_neg96 c h1t
  have hB : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
    rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  have hW6 : ⟪F.N 6, WallEdges.Wv x⟫ = -WallEdges.lam x * ⟪F.N 6, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 6, F.inner_sub 6 3 2, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
  have eW : ⟪F.N 6, WallEdges.Wv x⟫ = oblX0 x 3 * ⟪F.N 6, x 0 - x 1⟫ + WallEdges.mm x * ⟪F.N 6, x 2 - x 1⟫ +
      WallEdges.hh x * ⟪F.N 6, x 6 - x 1⟫ := by
    rw [WallEdges.Wv_rep F]; simp only [inner_add_right, real_inner_smul_right]
  have e62 : ⟪F.N 6, x 6 - x 1⟫ = ⟪F.N 6, x 6 - x 2⟫ + ⟪F.N 6, x 2 - x 1⟫ := by
    rw [← inner_add_right]; congr 1; abel
  have hp : (sdOf x).p = oblX0 x 3 := rfl
  have hm : (sdOf x).m = WallEdges.mm x := rfl
  have hh : (sdOf x).h = WallEdges.hh x := rfl
  have hl : (sdOf x).lam = WallEdges.lam x := rfl
  have hp0 := a.hp
  have hmL := a.hmL
  have hh0 := a.hh
  rw [hp] at hp0; rw [hm, hl] at hmL; rw [hh] at hh0
  have hl0 : 0 < WallEdges.lam x := by have := lam_pos96 c; rwa [hl] at this
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hp0.le (neg_nonneg.2 hn), mul_nonneg (sub_nonneg.2 hmL) hB.le,
    mul_pos (show 0 < WallEdges.lam x + WallEdges.hh x by linarith) (neg_pos.2 hC)]

/-- affine facet sign along the segment `(0,0)-(0,1)` (`T = -A + X C`) -/
theorem facet_P96 (v : ℝ³) (x : Fin 7 → ℝ³) {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X < 1) (hA : 0 < ⟪v, x 0 - x 1⟫)
    (hI : ⟪v, Tp x (0, 1)⟫ ≤ 0) : ⟪v, Tp x (0, X)⟫ < 0 := by
  rw [tp_inner] at hI ⊢
  dsimp only at hI ⊢
  simp only [zero_mul, one_mul] at hI ⊢
  nlinarith [mul_pos (sub_pos.2 hX1) hA, mul_nonneg hX0 (show 0 ≤ ⟪v, x 0 - x 1⟫ - ⟪v, x 6 - x 1⟫ by linarith)]

/-- 2b starting point (needs `D > 0`, i.e. `k > i`): `(eps, 1)` has `f > 0`, `g3 > 0` and lies in `Om96`. -/
private theorem start96 (c : Ctx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96 x) :
    ∃ p0 ∈ Om96 F, 0 < f96 F p0 ∧ 0 < g96 x p0 := by
  have hl := l96_pos c hQ
  have hγ : Continuous fun e : ℝ => ((e:ℝ), (1:ℝ)) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e - l96 x < 0 :=
    ev_lt91 (aff_fst_sub _) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by show (0:ℝ) - l96 x < 0; linarith)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n2_01 c)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n3_01 c)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 6, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n6_01 c h1t)
  have ez2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪x 2 - x 1, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (z2_C_neg96 c hD)
  have ez6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 6 - x 1, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪x 6 - x 1, Tp x (0, 1)⟫ < 0; linarith [z6_01 c])
  have ef : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪F.N 8, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪F.N 8, Tp x (0, 1)⟫ < 0; linarith [n8_01 c])
  have eg : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 3 - x 2, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪x 3 - x 2, Tp x (0, 1)⟫ < 0; linarith [g3_01 c])
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((e:ℝ), (1:ℝ)) ∈ Om96 F ∧ 0 < f96 F (e, 1) ∧
      0 < g96 x (e, 1) := by
    filter_upwards [hpos, eL, e2, e3, e6, ez2, ez6, ef, eg] with e he hL h2 h3 h6 hz2 hz6 hf hg
    have he' : 0 < e := he
    have hn4 : ⟪F.N 4, Tp x (e, 1)⟫ < 0 := by
      have h0 := n4_01 c
      rw [tp_inner] at h0 ⊢
      show -⟪F.N 4, x 0 - x 1⟫ + e * ⟪F.N 4, x 2 - x 1⟫ + 1 * ⟪F.N 4, x 6 - x 1⟫ < 0
      have h0' : -⟪F.N 4, x 0 - x 1⟫ + 0 * ⟪F.N 4, x 2 - x 1⟫ + 1 * ⟪F.N 4, x 6 - x 1⟫ = 0 := h0
      nlinarith [mul_neg_of_pos_of_neg he' (n4B_neg96 c)]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, hn4⟩, h6⟩, hz2⟩, hz6⟩, ?_, ?_⟩
    · show -e < 0; linarith
    · show -(1:ℝ) < 0; norm_num
    · show 0 < ⟪F.N 8, Tp x (e, 1)⟫; linarith
    · show 0 < ⟪x 3 - x 2, Tp x (e, 1)⟫; linarith
  obtain ⟨e, he⟩ := hev.exists
  exact ⟨(e, 1), he⟩

/-- the limit point `P0 = (0, i/k)` lies in `closure (Om96 F)` (curve `(eps^2, i/k + eps)`). -/
theorem limit_mem96 (c : Ctx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96 x) :
    (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫) ∈ closure (Om96 F) := by
  obtain ⟨-, -, hAB, hAC, hBC0, -, -, hCC⟩ := gm_pos83 c
  have hl := l96_pos c hQ
  have hz := z2_C_neg96 c hD
  rw [z2_gram] at hz
  dsimp only at hz
  have hBC : q83BC x < 0 := by linarith
  have hAB' : ⟪x 2 - x 1, x 0 - x 1⟫ = q83AB x := (real_inner_comm _ _).symm
  have hBC' : ⟪x 2 - x 1, x 6 - x 1⟫ = q83BC x := rfl
  rw [hAB', hBC']
  set X := q83AB x / q83BC x with hXdef
  have hX0 : 0 ≤ X := div_nonneg_of_nonpos hAB hBC.le
  have hX1 : X < 1 := (div_lt_one_of_neg hBC).2 (by linarith)
  have hXBC : X * q83BC x = q83AB x := div_mul_cancel₀ _ hBC.ne
  have s2 : ⟪F.N 2, Tp x (0, X)⟫ < 0 := facet_P96 _ x hX0 hX1 (n2A_pos F) (n2_01 c).le
  have s3 : ⟪F.N 3, Tp x (0, X)⟫ < 0 := facet_P96 _ x hX0 hX1 (n3A_pos91 F) (n3_01 c).le
  have s4 : ⟪F.N 4, Tp x (0, X)⟫ < 0 := facet_P96 _ x hX0 hX1 (n4A_pos F) (n4_01 c).le
  have s6 : ⟪F.N 6, Tp x (0, X)⟫ < 0 := facet_P96 _ x hX0 hX1 (n6A_pos96 c h1t) (n6_01 c h1t).le
  have hγ : Continuous fun e : ℝ => ((e ^ 2 : ℝ), X + e) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ^ 2 - l96 x < 0 :=
    ev_lt0 (g := fun e : ℝ => e ^ 2 - l96 x) (by fun_prop) (by norm_num; exact hl)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s2)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s3)
  have e4 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 4, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s4)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 6, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s6)
  have g1 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), q83B x * e + q83BC x < 0 :=
    ev_lt0 (g := fun e : ℝ => q83B x * e + q83BC x) (by fun_prop) (by simpa using hBC)
  have g2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < q83BC x * e + q83C x :=
    ev_gt96 (g := fun e : ℝ => q83BC x * e + q83C x) (by fun_prop) (by simpa using hCC)
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((e ^ 2 : ℝ), X + e) ∈ Om96 F := by
    filter_upwards [hpos, eL, e2, e3, e4, e6, g1, g2] with e he hL h2 h3 h4 h6 hg1 hg2
    have he' : 0 < e := he
    have hz2 : ⟪x 2 - x 1, Tp x (e ^ 2, X + e)⟫ < 0 := by
      rw [z2_gram]
      show -q83AB x + e ^ 2 * q83B x + (X + e) * q83BC x < 0
      nlinarith [mul_neg_of_pos_of_neg he' hg1]
    have hz6 : -⟪x 6 - x 1, Tp x (e ^ 2, X + e)⟫ < 0 := by
      rw [z6_gram]
      show -(-q83AC x + e ^ 2 * q83BC x + (X + e) * q83C x) < 0
      nlinarith [mul_pos he' hg2, mul_nonneg hX0 hCC.le]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, h4⟩, h6⟩, hz2⟩, hz6⟩
    · show -e ^ 2 < 0; nlinarith [pow_pos he' 2]
    · show -(X + e) < 0; linarith
  refine mem_closure_of_tendsto (b := nhdsWithin (0:ℝ) (Set.Ioi 0)) (f := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) ?_ hev
  have := (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa using this

/-- 2c finish: `g3(P0) >= 0` -/
private theorem limit96 (c : Ctx x F s t) (h1t : 1 ≤ t) (hL : ¬ Gen.LexAny F)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96 x) :
    0 ≤ g96 x (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫) := by
  obtain ⟨p0, hp0, hf0, hg0⟩ := start96 c h1t hQ hD
  have hnn := g_nonneg (Om96_open F) (Om96_convex F) (inner_Tp_aff (F.N 8) x) (inner_Tp_aff (x 3 - x 2) x)
    (sign_prod96 c hL) hp0 hf0 hg0 (no_coincide96 F (neg_prod96 c hQ))
  have hcl : closure (Om96 F) ⊆ {q | 0 ≤ g96 x q} :=
    closure_minimal (fun q hq => hnn q hq) (isClosed_le continuous_const (inner_Tp_aff (x 3 - x 2) x).cont)
  exact hcl (limit_mem96 c h1t hQ hD)

/-- the view `Tp x (0, r)` times `Z = p + m + h`, in the frame `W, x0 - x2, x6 - x2` -/
private theorem ZT_rep96 (F : S0xFac 9 s0x_S24 x) (r : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) • Tp x (0, r) =
      (r - 1) • WallEdges.Wv x + (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p)) • (x 0 - x 2) +
        (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h) • (x 6 - x 2) := by
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have e : Tp x (0, r) = -(x 0 - x 2) + r • (x 6 - x 2) + (r - 1) • (x 2 - x 1) := by
    simp only [Tp]; module
  rw [e, smul_add, smul_add, smul_comm _ (r - 1) (x 2 - x 1), hv]
  module

private theorem x3_rep96 : x 3 - x 2 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) +
    (sdOf x).lam • (x 6 - x 2) := by
  rw [hT5]; simp [sdOf]

/-- (14): `D <= lam (m/d0 - sigma)` from `g3(P0) >= 0` (eliminate `J.T0` between `z2 = 0` and the zero B coordinate:
`(m - sigma d0) w0 + d0 D e0 = 0`, `e0 = z6(T0) > 0`, `w0 + lam e0 >= 0`, `m >= sigma d0`). -/
theorem D_bound96 (c : Ctx x F s t) (h1t : 1 ≤ t) (hL : ¬ Gen.LexAny F)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96 x) :
    D96 x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)) := by
  have a := scA_of c
  have c8 := sc8_of c
  have hDD := DD_pos F
  have hO := (A54.wd_of A54.psiPos c.N).H.hO
  have hAB : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hAC : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.1
  have hBC : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hZp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  -- k > 0
  have hz2C := z2_C96 c
  have hBCneg : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
    have h1 : 0 < DD x * D96 x := mul_pos hDD hD
    have h2 : ⟪x 2 - x 1, Tp x (0, 1)⟫ < 0 := z2_C_neg96 c hD
    have : ⟪x 2 - x 1, Tp x (0, 1)⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 0 - x 1⟫ := by
      simp only [Tp, inner_add_right, inner_neg_right, real_inner_smul_right]; ring
    have hc := real_inner_comm (x 2 - x 1) (x 0 - x 1)
    linarith
  set r := ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ with hr
  have hr0 : 0 ≤ r := div_nonneg_of_nonpos (by rw [real_inner_comm]; exact hAB) hBCneg.le
  have hg3 := limit96 c h1t hL hQ hD
  rw [← hr] at hg3
  have hT : Tp x (0, r) = -(x 0 - x 1) + r • (x 6 - x 1) := by simp only [Tp]; module
  have hrb : r * ⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 0 - x 1⟫ := by
    rw [hr]; exact div_mul_cancel₀ _ hBCneg.ne
  have hz2 : ⟪x 2 - x 1, Tp x (0, r)⟫ = 0 := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, hrb]
    ring
  have hAA' : ⟪x 0 - x 1, x 3 - x 2⟫ = (sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫ +
      ((sdOf x).m - (sdOf x).lam) * ⟪x 0 - x 1, x 2 - x 1⟫ + ((sdOf x).h + (sdOf x).lam) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have e : x 3 - x 2 = (sdOf x).p • (x 0 - x 1) + ((sdOf x).m - (sdOf x).lam) • (x 2 - x 1) +
        ((sdOf x).h + (sdOf x).lam) • (x 6 - x 1) := by
      rw [hT5, WallEdges.Wv_rep F]; simp only [sdOf, pp]; module
    rw [e]; simp only [inner_add_right, real_inner_smul_right]
  have he0 : 0 < ⟪x 6 - x 1, Tp x (0, r)⟫ := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm (x 0 - x 1)]
    by_contra hn
    push Not at hn
    have hrY := mul_nonneg hr0 hY.le
    have h1 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0 := by linarith
    have h2 : r * ⟪x 6 - x 1, x 6 - x 1⟫ = 0 := by linarith
    have h3 : r = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hY.ne'
    have h4 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by
      rw [real_inner_comm, ← hrb, h3]; ring
    have hg3' : ⟪x 3 - x 2, Tp x (0, r)⟫ = -(⟪x 0 - x 1, x 3 - x 2⟫) + r * ⟪x 3 - x 2, x 6 - x 1⟫ := by
      rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm]
    have : ⟪x 3 - x 2, Tp x (0, r)⟫ = -((sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫) := by
      rw [hg3', h3, hAA', h1, h4]; ring
    have := mul_pos a.hp hg
    simp only [g96] at hg3
    linarith
  -- the frame computation
  have hrep := ZT_rep96 F r
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hx3 := x3_rep96 (x := x)
  have hdl := dlt_zero c
  have hch := hcDD F
  have gB := gI F 1 (-(sdOf x).p) (-(sdOf x).h) (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  rw [← hB, ← hrep, real_inner_smul_left, real_inner_smul_right, hz2] at gB
  have gG := gI F 1 0 (sdOf x).lam (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  rw [← hx3, ← hrep, real_inner_smul_right] at gG
  have gE := gI F 0 0 1 (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  have hEE : (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) = x 6 - x 1 - (x 2 - x 1) := by
    module
  rw [hEE, ← hrep, inner_sub_left, real_inner_smul_right, real_inner_smul_right, hz2] at gE
  have eQ := a.eQ
  have eP := a.eP
  have hQd : QQ x = (sdOf x).p * (sdOf x).d0 * PP x := by
    have h1 : (sdOf x).Q = QQ x / DD x := rfl
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h1, h2] at eQ
    field_simp at eQ; linarith
  have hPP : PP x = (sdOf x).P * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h2]; field_simp
  have hθ : WallEdges.chi x = (sdOf x).θ * DD x := hch
  have hDdef : D96 x * DD x = (sdOf x).h * (1 - (sdOf x).θ) * DD x -
      (sdOf x).p * (PP x - (sdOf x).θ * (1 - (sdOf x).θ) * DD x) := by
    unfold D96
    have : (sdOf x).R0 = (sdOf x).P - (sdOf x).θ * (1 - (sdOf x).θ) := by linarith
    rw [this, hPP]; ring
  have hth : th x = (sdOf x).θ := rfl
  have hg3' : 0 ≤ ⟪x 3 - x 2, Tp x (0, r)⟫ := hg3
  have hc1 := c8.c1
  have hd0 := a.hd0
  have hZp' := hZp
  rw [hdl, hθ, hth] at gB gG gE
  generalize (sdOf x).p = p at *
  generalize (sdOf x).m = m at *
  generalize (sdOf x).h = h at *
  generalize (sdOf x).θ = θ at *
  generalize (sdOf x).lam = lam at *
  generalize (sdOf x).d0 = d0 at *
  generalize QQ x = QQ at *
  generalize PP x = PP at *
  generalize DD x = DD at *
  generalize D96 x = D at *
  generalize ⟪x 6 - x 1, Tp x (0, r)⟫ = e0 at *
  generalize ⟪x 3 - x 2, Tp x (0, r)⟫ = g3 at *
  have R1 : (m - (1 - θ) * d0) * ((r - 1) * QQ) + d0 * ((h * (1 - θ) * DD - p * (PP - θ * (1 - θ) * DD)) *
      (((p + m + h) * r - (r - 1) * h) - (p + m + h + (r - 1) * p) * θ)) = 0 := by
    linear_combination (d0 * (1 - θ)) * gB + (m * (r - 1)) * hQd
  have hE : (p + m + h) * e0 = DD * (((p + m + h) * r - (r - 1) * h) - (p + m + h + (r - 1) * p) * θ) := by
    linear_combination gE
  have hK : (m - (1 - θ) * d0) * ((r - 1) * QQ) + d0 * D * ((p + m + h) * e0) = 0 := by
    linear_combination R1 + (d0 * D) * hE + (d0 * (((p + m + h) * r - (r - 1) * h) -
      (p + m + h + (r - 1) * p) * θ)) * hDdef
  have R2 : (p + m + h) * g3 = (r - 1) * QQ + lam * ((p + m + h) * e0) := by
    linear_combination gG - lam * gE
  have hu : 0 ≤ m - (1 - θ) * d0 := by linarith
  have hZe : 0 < (p + m + h) * e0 := mul_pos hZp' he0
  have h5 : 0 ≤ (m - (1 - θ) * d0) * ((p + m + h) * g3) := mul_nonneg hu (mul_nonneg hZp'.le hg3')
  have h6 : 0 ≤ ((p + m + h) * e0) * (lam * (m - (1 - θ) * d0) - d0 * D) := by
    have : ((p + m + h) * e0) * (lam * (m - (1 - θ) * d0) - d0 * D) =
        (m - (1 - θ) * d0) * ((p + m + h) * g3) := by
      rw [R2]; linear_combination (-1:ℝ) * hK
    rw [this]; exact h5
  have h7 : 0 ≤ lam * (m - (1 - θ) * d0) - d0 * D := by
    exact (mul_nonneg_iff_of_pos_left hZe).1 h6
  rw [show lam * (m / d0 - (1 - θ)) = lam * (m - (1 - θ) * d0) / d0 by field_simp, le_div_iff₀ hd0]
  linarith

set_option maxHeartbeats 1600000 in
/-- the split on rim `1-2-3-4-6`, base `61`, corner `2`, pattern `{5,7,8}` up, view `R = -xs A + y B + f C` with a
tie in `n4` (tilt `x1 - x0`) and in the `23` rise (same tilt). -/
theorem split12346n (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ ≤ 0) (n6 : ⟪F.N 6, R⟫ < 0)
    (n8 : 0 < ⟪F.N 8, R⟫)
    (z2 : 0 < ⟪x 2 - x 1, R⟫) (z3 : 0 < ⟪x 3 - x 2, R⟫) (z4 : 0 < ⟪x 4 - x 2, R⟫)
    (z6 : 0 < ⟪x 6 - x 2, R⟫)
    (r23 : Yf x 3 0 * y + (Yf x 3 1 - 1) * xs ≤ 0) (hq : Yf x 3 1 < 1)
    (r34 : (Yf x 4 0 - Yf x 3 0) * y + (Yf x 4 1 - Yf x 3 1) * xs < 0) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨ha, hb, -⟩ := O38Pencil.yf_pos' F 4 (by decide)
  have hΔ : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := Minimality.T24.FacetCap.frameJ_ne F
  set Δ := Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hΔdef
  have hΔ2 : 0 < Δ * Δ := mul_self_pos.2 hΔ
  have hRc : R = capView x (-xs) y f := by rw [hR]; rfl
  have hd1 : x 1 - x 0 = capView x (-1) 0 0 := by unfold capView; module
  have e12 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have e23 : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, B17Bridge.hxY F 3]; module
  have e34 : x 4 - x 3 = (Yf x 4 0 - Yf x 3 0) • (x 0 - x 1) + (Yf x 4 1 - Yf x 3 1) • (x 2 - x 1) +
      (Yf x 4 2 - Yf x 3 2) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, B17Bridge.hxY F 4, B17Bridge.hxY F 3]; module
  have e46 : x 6 - x 4 = (-Yf x 4 0) • (x 0 - x 1) + (-Yf x 4 1) • (x 2 - x 1) + (1 - Yf x 4 2) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, B17Bridge.hxY F 4]; module
  have d12R : Minimality.det3 (x 2 - x 1) (x 1 - x 6) R = (0 * y - 1 * (-xs)) * Δ := by
    rw [hRc, e12]; exact A50.hgt _ _ _ _ _ _
  have d23R : Minimality.det3 (x 3 - x 2) (x 1 - x 6) R = (Yf x 3 0 * y - (Yf x 3 1 - 1) * (-xs)) * Δ := by
    rw [hRc, e23]; exact A50.hgt _ _ _ _ _ _
  have d23d : Minimality.det3 (x 3 - x 2) (x 1 - x 6) (x 1 - x 0) = (Yf x 3 0 * 0 - (Yf x 3 1 - 1) * (-1)) * Δ := by
    rw [hd1, e23]; exact A50.hgt _ _ _ _ _ _
  have d34R : Minimality.det3 (x 4 - x 3) (x 1 - x 6) R =
      ((Yf x 4 0 - Yf x 3 0) * y - (Yf x 4 1 - Yf x 3 1) * (-xs)) * Δ := by
    rw [hRc, e34]; exact A50.hgt _ _ _ _ _ _
  have d46R : Minimality.det3 (x 6 - x 4) (x 1 - x 6) R = ((-Yf x 4 0) * y - (-Yf x 4 1) * (-xs)) * Δ := by
    rw [hRc, e46]; exact A50.hgt _ _ _ _ _ _
  have n4d : ⟪F.N 4, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub 4 1 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hfac : ∀ t : Fin 9, LexPos3 (if A50.pat12346 t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
      (if A50.pat12346 t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
      (if A50.pat12346 t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · rcases n4.lt_or_eq with h4 | h4
      · exact Or.inl (by simp [A50.pat12346]; linarith)
      · exact Or.inr ⟨by simp [A50.pat12346, h4], Or.inl (by simp [A50.pat12346]; linarith)⟩
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
  have hbase : x (A49.c12346 (4 + 1)) - x (A49.c12346 4) = x 1 - x 6 := rfl
  set σ : ℝ := -Δ with hσ
  refine Gen.splitAny_of_lex3 F (by norm_num) A49.c12346 A49.c12346_inj A50.pat12346 A50.cyc12346_ok
    R (x 1 - x 0) (0 : ℝ³) hfac 4 1 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases A50.rows12346 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine A50.row_mk3 _ _ _ _ σ (-1) (dep := x 1 - x 2) (E := x 2 - x 1)
      (Or.inl (by
        have : ⟪x 1 - x 2, R⟫ = -⟪x 2 - x 1, R⟫ := by
          rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]
        rw [this]; linarith)) (Or.inl ?_)
    rw [hbase, d12R, hσ]; linarith only [mul_pos hx hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 3 - x 2) (Or.inl (by linarith)) ?_
    refine A50.lex_nn2 _ _ _ ?_ ?_
    · rw [hbase, d23R, hσ]; linarith only [mul_nonneg (neg_nonneg.2 r23) hΔ2.le]
    · rw [hbase, d23d, hσ]; linarith only [mul_pos (sub_pos.2 hq) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 4 - x 3) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d34R, hσ]; linarith only [mul_pos (neg_pos.2 r34) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 4 - x 3) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d34R, hσ]; linarith only [mul_pos (neg_pos.2 r34) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 6 - x 4) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d46R, hσ]; linarith only [mul_pos (add_pos (mul_pos ha hy) (mul_pos hb hx)) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 6 - x 2) (E := x 6 - x 4) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d46R, hσ]; linarith only [mul_pos (add_pos (mul_pos ha hy) (mul_pos hb hx)) hΔ2]


/-! ## 3c: from strict depths at `T*` to a split -/

def rim2361 : ZMod 4 → Fin 7 := ![2, 3, 6, 1]
private theorem rim2361_inj : Function.Injective rim2361 := by decide

/-- closer (c): `n8 < 0`, `z2 > 0`, `z3 > z2`, `z6 > z1`: rim `2-3-6-1` (rotation of `1236`), min at 1 -/
theorem closer_c96 (c : Ctx x F s t) (q : ℝ × ℝ) (hX : 0 < q.2) (hY : 0 < q.1)
    (n2 : ⟪F.N 2, Tp x q⟫ < 0) (n3 : ⟪F.N 3, Tp x q⟫ < 0) (n4 : ⟪F.N 4, Tp x q⟫ < 0)
    (n6 : ⟪F.N 6, Tp x q⟫ < 0) (n8 : ⟪F.N 8, Tp x q⟫ < 0)
    (z2 : 0 < ⟪x 2 - x 1, Tp x q⟫) (z3 : 0 < ⟪x 3 - x 2, Tp x q⟫) (z6 : 0 < ⟪x 6 - x 2, Tp x q⟫) :
    Gen.LexAny F := by
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos hY hX
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨4, inferInstance, rim2361, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, Tp x q, 0, 0, by norm_num,
    rim2361_inj, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_four (fun i => ⟪x (rim2361 i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at z2
      show ⟪x 1, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z3
      show ⟪x 2, Tp x q⟫ < ⟪x 3, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2 z6
      show ⟪x 1, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith

/-- `r34` at `y = l`, `xs = 1`, and `r23`, `hq` -/
private theorem rises96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    Yf x 3 0 * l96 x + (Yf x 3 1 - 1) * 1 ≤ 0 ∧ Yf x 3 1 < 1 ∧
    (Yf x 4 0 - Yf x 3 0) * l96 x + (Yf x 4 1 - Yf x 3 1) * 1 < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of c
  have b := sc6_of c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hlm := lm_pos c hQ
  obtain ⟨y30, y31, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, -⟩ := Minimality.TailK1aClose.yf_obl F 4
  have hq3 : Yf x 3 1 = 1 - ((sdOf x).lam - (sdOf x).m) := by
    rw [y31]; show oblX2 x 3 = 1 - (WallEdges.lam x - WallEdges.mm x); unfold WallEdges.mm; ring
  have hp3 : Yf x 3 0 = (sdOf x).p := by rw [y30]; rfl
  have hL4 : WallEdges.L4 x = (sdOf x).D4 * WallEdges.F4 x := by
    show _ = A54.D4 x * _; unfold A54.D4; field_simp
  have hK4 : WallEdges.K4 x = (sdOf x).κ * WallEdges.F4 x := by
    show _ = enKa x * _; unfold enKa; field_simp
  have ha4 : Yf x 4 0 = WallEdges.F4 x * ((sdOf x).p + (sdOf x).D4) := by
    rw [y40]
    have : oblX0 x 4 = WallEdges.F4 x * oblX0 x 3 + WallEdges.L4 x := by unfold WallEdges.L4; ring
    rw [this, hL4]; show _ = _ * (oblX0 x 3 + _); ring
  have hb4 : Yf x 4 1 = WallEdges.F4 x * ((sdOf x).m - (sdOf x).κ) := by
    rw [y41]
    have : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by unfold WallEdges.K4; ring
    rw [this, hK4]; show _ = _ * (WallEdges.mm x - _); ring
  have hvD : 0 < (sdOf x).v + (sdOf x).D4 := by
    have hp := hF4
    rw [F4_eq c] at hp; exact one_div_pos.1 hp
  have hFv : WallEdges.F4 x * ((sdOf x).v + (sdOf x).D4) = 1 := by
    rw [F4_eq c]; field_simp
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hpl : (sdOf x).p * l96 x = (sdOf x).lam - (sdOf x).m := by
    unfold l96; have := a.hp.ne'; field_simp
  have hl1 : l96 x < 1 := by
    unfold l96; rw [div_lt_one a.hp]; exact lam_sub_m_lt_p c
  have hR := R_gt_lam a b
  refine ⟨?_, ?_, ?_⟩
  · rw [hp3, hq3]; linarith
  · rw [hq3]; linarith
  · rw [ha4, hb4, hp3, hq3]
    have key : (WallEdges.F4 x * ((sdOf x).p + (sdOf x).D4) - (sdOf x).p) * l96 x +
        (WallEdges.F4 x * ((sdOf x).m - (sdOf x).κ) - (1 - ((sdOf x).lam - (sdOf x).m))) * 1 =
        -(WallEdges.F4 x * (((sdOf x).v + (sdOf x).κ - (sdOf x).lam) + (sdOf x).D4 * (1 - l96 x))) := by
      linear_combination (WallEdges.F4 x - 1) * hpl + hFv
    rw [key]
    have : 0 < ((sdOf x).v + (sdOf x).κ - (sdOf x).lam) + (sdOf x).D4 * (1 - l96 x) := by
      have := a.eR; have := mul_pos hD4 (sub_pos.2 hl1); linarith
    linarith [mul_pos hF4 this]

private theorem tp_sub96 (x : Fin 7 → ℝ³) (v : ℝ³) (y xs ε : ℝ) :
    ⟪v, Tp x (y, xs - ε)⟫ = ⟪v, Tp x (y, xs)⟫ - ε * ⟪v, x 6 - x 1⟫ := by
  rw [tp_inner, tp_inner]; simp only; ring

/-- glue: strict depths at `T* = Tp (l, xs0)` (`z2 = 0`) give a split, by moving to `xs0 - eps` -/
theorem split_of_tstar96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (hxs : 0 < xs0) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96 x, xs0)⟫ = 0)
    (n2 : ⟪F.N 2, Tp x (l96 x, xs0)⟫ < 0) (n3 : ⟪F.N 3, Tp x (l96 x, xs0)⟫ < 0)
    (n4 : ⟪F.N 4, Tp x (l96 x, xs0)⟫ ≤ 0) (n6 : ⟪F.N 6, Tp x (l96 x, xs0)⟫ < 0)
    (d3 : 0 < ⟪x 3 - x 2, Tp x (l96 x, xs0)⟫) (d4 : 0 < ⟪x 4 - x 2, Tp x (l96 x, xs0)⟫)
    (d6 : 0 < ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫) : Gen.SplitAny F := by
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  have hlpos : 0 < l96 x := div_pos (lm_pos c hQ) (scA_of c).hp
  obtain ⟨r23, hq, r34⟩ := rises96 c hQ
  have c8 : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]
  have c4 : 0 < ⟪F.N 4, x 6 - x 1⟫ := by
    rw [F.inner_sub 4 6 1, F.zero 4 6 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hev : ∀ᶠ ε in nhds (0:ℝ), 0 < xs0 - ε ∧ ⟪F.N 2, Tp x (l96 x, xs0 - ε)⟫ < 0 ∧
      ⟪F.N 3, Tp x (l96 x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 6, Tp x (l96 x, xs0 - ε)⟫ < 0 ∧
      0 < ⟪x 3 - x 2, Tp x (l96 x, xs0 - ε)⟫ ∧ 0 < ⟪x 4 - x 2, Tp x (l96 x, xs0 - ε)⟫ ∧
      0 < ⟪x 6 - x 2, Tp x (l96 x, xs0 - ε)⟫ := by
    have cont : ∀ v : ℝ³, Continuous fun ε : ℝ => ⟪v, Tp x (l96 x, xs0 - ε)⟫ := by
      intro v; simp only [tp_inner]; fun_prop
    have e1 : ∀ v : ℝ³, ⟪v, Tp x (l96 x, xs0)⟫ < 0 → ∀ᶠ ε in nhds (0:ℝ), ⟪v, Tp x (l96 x, xs0 - ε)⟫ < 0 :=
      fun v h => ((cont v).tendsto 0).eventually_lt_const (by simpa using h)
    have e2 : ∀ v : ℝ³, 0 < ⟪v, Tp x (l96 x, xs0)⟫ → ∀ᶠ ε in nhds (0:ℝ), 0 < ⟪v, Tp x (l96 x, xs0 - ε)⟫ :=
      fun v h => ((cont v).tendsto 0).eventually_const_lt (by simpa using h)
    have e0 : ∀ᶠ ε in nhds (0:ℝ), 0 < xs0 - ε :=
      ((continuous_const.sub continuous_id).tendsto 0).eventually_const_lt (by simpa using hxs)
    exact e0.and ((e1 _ n2).and ((e1 _ n3).and ((e1 _ n6).and ((e2 _ d3).and ((e2 _ d4).and (e2 _ d6))))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hat : ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < xs0 - ε ∧ ⟪F.N 2, Tp x (l96 x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 3, Tp x (l96 x, xs0 - ε)⟫ < 0 ∧
      ⟪F.N 4, Tp x (l96 x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 6, Tp x (l96 x, xs0 - ε)⟫ < 0 ∧
      0 < ⟪x 2 - x 1, Tp x (l96 x, xs0 - ε)⟫ ∧ 0 < ⟪x 3 - x 2, Tp x (l96 x, xs0 - ε)⟫ ∧
      0 < ⟪x 4 - x 2, Tp x (l96 x, xs0 - ε)⟫ ∧ 0 < ⟪x 6 - x 2, Tp x (l96 x, xs0 - ε)⟫ := by
    intro ε hε hεδ
    obtain ⟨h0, h2, h3, h6, g3, g4, g6⟩ := hball (y := ε) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    refine ⟨h0, h2, h3, ?_, h6, ?_, g3, g4, g6⟩
    · rw [tp_sub96]; nlinarith
    · rw [tp_sub96, hz2]; nlinarith
  have hn8 : ∀ ε : ℝ, ⟪F.N 8, Tp x (l96 x, xs0 - ε)⟫ = ⟪F.N 8, Tp x (l96 x, xs0)⟫ - ε * ⟪F.N 8, x 6 - x 1⟫ :=
    fun ε => tp_sub96 x _ _ _ ε
  have split_at : ∀ ε : ℝ, 0 < ε → ε < δ → 0 < ⟪F.N 8, Tp x (l96 x, xs0 - ε)⟫ → Gen.SplitAny F := by
    intro ε hε hεδ h8
    obtain ⟨h0, h2, h3, h4, h6, z2, z3, z4, z6⟩ := hat ε hε hεδ
    refine split12346n F c.N.1 (xs := 1) (y := l96 x) (f := xs0 - ε) one_pos hlpos h0
      (R := Tp x (l96 x, xs0 - ε)) (by simp [Tp]) h2 h3 h4.le h6 h8 z2 z3 z4 z6 r23 hq r34
  by_cases h8 : ⟪F.N 8, Tp x (l96 x, xs0 - δ / 2)⟫ < 0
  · exfalso
    obtain ⟨h0, h2, h3, h4, h6, z2, z3, z4, z6⟩ := hat (δ / 2) (by linarith) (by linarith)
    exact hL (closer_c96 c _ h0 hlpos h2 h3 h4 h6 h8 z2 z3 z6)
  · push Not at h8
    refine split_at (δ / 4) (by linarith) (by linarith) ?_
    rw [hn8] at h8 ⊢
    nlinarith [mul_pos hδ c8]

/-! ## 3a: the point `T*` -/

/-- the `C`-coordinate of the endpoint view `Tw L0' / (1 - p L0')` on the line `y = l` -/
noncomputable def xV96 (x : Fin 7 → ℝ³) : ℝ :=
  (1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x)) / (1 - (sdOf x).p * L0' (sdOf x))

private theorem hxs_pos96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < 1 - (sdOf x).p * L0' (sdOf x) := by
  have a := scA_of c
  have hLp := L0_pos c hQ
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  by_contra h; push Not at h
  have h1 : (sdOf x).lam - (sdOf x).κ ≤ (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) := by
    nlinarith [sub_pos.2 hμ]
  nlinarith [a.hκm]

private theorem xV_pos96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < xV96 x := by
  have a := scA_of c
  have hLp := L0_pos c hQ
  unfold xV96
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_nonneg a.hh.le a.hκ0) hLp.le))
    (hxs_pos96 c hQ)

private theorem Tw_Tp96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    Tw x (L0' (sdOf x)) = (1 - (sdOf x).p * L0' (sdOf x)) • Tp x (l96 x, xV96 x) := by
  have a := scA_of c
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  have hpl : (sdOf x).p * l96 x = (sdOf x).lam - (sdOf x).m := by
    unfold l96; have := a.hp.ne'; field_simp
  have hl : l96 x = L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) := by
    apply mul_left_cancel₀ a.hp.ne'; linear_combination hpl - hLc
  have hpos := hxs_pos96 c hQ
  have e1 : (1 - (sdOf x).p * L0' (sdOf x)) * l96 x = ((sdOf x).m - (sdOf x).κ) * L0' (sdOf x) := by
    rw [hl]; linear_combination (-(L0' (sdOf x))) * hLc
  have e2 : (1 - (sdOf x).p * L0' (sdOf x)) * xV96 x =
      1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x) := by
    unfold xV96; field_simp
  rw [Tw_frame F, ← e1, ← e2]; unfold Tp; module

private theorem inner_Tw_Tp96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (v : ℝ³) : ⟪v, Tw x (L0' (sdOf x))⟫ = (1 - (sdOf x).p * L0' (sdOf x)) * ⟪v, Tp x (l96 x, xV96 x)⟫ := by
  rw [Tw_Tp96 c hQ, real_inner_smul_right]

/-- `k > 0`, i.e. `<B, C> < 0`, from `z2(Tw L0') <= 0` -/
private theorem bc_neg96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0) : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hi, hj, hk⟩ := W.H.hO
  have hlpos : 0 < l96 x := div_pos (lm_pos c hQ) (scA_of c).hp
  have hX := xV_pos96 c hQ
  have hB : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hinj := Minimality.H24.SAT.inj_of_fac F
    have : x 2 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; exact absurd this (by decide))
    exact real_inner_self_pos.2 this
  rw [inner_Tw_Tp96 c hQ] at hz
  have hz' : ⟪x 2 - x 1, Tp x (l96 x, xV96 x)⟫ ≤ 0 :=
    nonpos_of_mul_nonpos_right hz (hxs_pos96 c hQ)
  rw [tp_inner] at hz'
  simp only at hz'
  have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hi
  by_contra hn; push Not at hn
  nlinarith [mul_pos hlpos hB, mul_nonneg hX.le hn]

/-- `T* = Tp (l, xs0)`: `xs0 > 0`, `z2 = 0`, `xs0 <= xV` -/
private theorem exists_xs0_96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0) :
    ∃ xs0 : ℝ, 0 < xs0 ∧ xs0 ≤ xV96 x ∧ ⟪x 2 - x 1, Tp x (l96 x, xs0)⟫ = 0 := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hi, hj, hk⟩ := W.H.hO
  have hBC := bc_neg96 c hQ hz
  have hlpos : 0 < l96 x := div_pos (lm_pos c hQ) (scA_of c).hp
  have hB : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hinj := Minimality.H24.SAT.inj_of_fac F
    have : x 2 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; exact absurd this (by decide))
    exact real_inner_self_pos.2 this
  have hz' : ⟪x 2 - x 1, Tp x (l96 x, xV96 x)⟫ ≤ 0 := by
    rw [inner_Tw_Tp96 c hQ] at hz
    exact nonpos_of_mul_nonpos_right hz (hxs_pos96 c hQ)
  set s0 := (⟪x 2 - x 1, x 0 - x 1⟫ - l96 x * ⟪x 2 - x 1, x 2 - x 1⟫) / ⟪x 2 - x 1, x 6 - x 1⟫ with hs0
  have hz0 : ⟪x 2 - x 1, Tp x (l96 x, s0)⟫ = 0 := by
    rw [tp_inner]; simp only
    have hne : ⟪x 2 - x 1, x 6 - x 1⟫ ≠ 0 := hBC.ne
    rw [hs0]; field_simp; ring
  refine ⟨s0, ?_, ?_, hz0⟩
  · rw [hs0]
    exact div_pos_of_neg_of_neg (by
      have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hi
      nlinarith [mul_pos hlpos hB]) hBC
  · have e := tp_sub96 x (x 2 - x 1) (l96 x) (xV96 x) (xV96 x - s0)
    simp only [sub_sub_cancel] at e
    rw [hz0] at e
    by_contra hn; push Not at hn
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 hn) hBC]

private theorem interp96 {a b t : ℝ} (ha : a < 0) (hb : b ≤ 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * b ≤ 0 := by nlinarith [mul_nonneg h0 (neg_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 ha.le)]

private theorem interp96' {a b t : ℝ} (ha : a < 0) (hb : b < 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * b < 0 := by nlinarith [mul_nonneg h0 (neg_nonneg.2 hb.le), mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 ha.le)]

/-- facets 2,3,4: affine on the line `y = l`: negative at `xs = 0` and `<= 0` at `xs = xV` -/
private theorem line_neg96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (k : Fin 9) (hk : k = 2 ∨ k = 3 ∨ k = 4) {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96 x)
    (hV : ⟪F.N k, Tp x (l96 x, xV96 x)⟫ ≤ 0) :
    ⟪F.N k, Tp x (l96 x, xs0)⟫ ≤ 0 ∧ (⟪F.N k, Tp x (l96 x, xV96 x)⟫ < 0 → ⟪F.N k, Tp x (l96 x, xs0)⟫ < 0) := by
  have a := scA_of c
  have hlpos : 0 < l96 x := div_pos (lm_pos c hQ) a.hp
  have hl1 : l96 x < 1 := by
    unfold l96; rw [div_lt_one a.hp]; exact lam_sub_m_lt_p c
  have hX := xV_pos96 c hQ
  have hl1' : 0 < 1 - l96 x := sub_pos.2 hl1
  have v0 : ⟪F.N k, Tp x (l96 x, 0)⟫ < 0 := by
    rw [tp_inner]
    rw [F.inner_sub k 0 1, F.inner_sub k 2 1]
    have n1 := F.neg k 1 (by rcases hk with rfl | rfl | rfl <;> decide)
    rcases hk with rfl | rfl | rfl
    · rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; nlinarith [mul_neg_of_neg_of_pos n1 hl1']
    · have n2 := F.neg 3 2 (by decide)
      rw [F.zero 3 0 (by decide)]; nlinarith [mul_neg_of_neg_of_pos n1 hl1', mul_neg_of_pos_of_neg hlpos n2]
    · have n2 := F.neg 4 2 (by decide)
      rw [F.zero 4 0 (by decide)]; nlinarith [mul_neg_of_neg_of_pos n1 hl1', mul_neg_of_pos_of_neg hlpos n2]
  have e : ⟪F.N k, Tp x (l96 x, xs0)⟫ = (1 - xs0 / xV96 x) * ⟪F.N k, Tp x (l96 x, 0)⟫ +
      (xs0 / xV96 x) * ⟪F.N k, Tp x (l96 x, xV96 x)⟫ := by
    rw [tp_inner, tp_inner, tp_inner]; simp only; field_simp; ring
  have t0 : 0 ≤ xs0 / xV96 x := div_nonneg h0.le hX.le
  have t1 : xs0 / xV96 x ≤ 1 := (div_le_one hX).2 h1
  rw [e]
  exact ⟨interp96 v0 hV t0 t1, fun hs => interp96' v0 hs t0 t1⟩

private theorem hp3_96' (F : S0xFac 9 s0x_S24 x) : Yf x 3 0 = (sdOf x).p := by
  obtain ⟨y30, -, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  rw [y30]; rfl

private theorem hq3_96' (F : S0xFac 9 s0x_S24 x) : Yf x 3 1 = 1 - ((sdOf x).lam - (sdOf x).m) := by
  obtain ⟨-, y31, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  rw [y31]; show oblX2 x 3 = 1 - (WallEdges.lam x - WallEdges.mm x); unfold WallEdges.mm; ring

/-- the signs at `T*` of facets 2,3,4,6 -/
private theorem signs96 (c : Ctx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96 x) :
    ⟪F.N 2, Tp x (l96 x, xs0)⟫ < 0 ∧ ⟪F.N 3, Tp x (l96 x, xs0)⟫ < 0 ∧
    ⟪F.N 4, Tp x (l96 x, xs0)⟫ ≤ 0 ∧ ⟪F.N 6, Tp x (l96 x, xs0)⟫ < 0 := by
  obtain ⟨en3, en4, en6, -, -, -, en2, -⟩ := endpoint_signs c h1t hQ
  have hp := hxs_pos96 c hQ
  have a := scA_of c
  have hX := xV_pos96 c hQ
  have hlpos : 0 < l96 x := div_pos (lm_pos c hQ) a.hp
  have hl1 : l96 x < 1 := by
    unfold l96; rw [div_lt_one a.hp]; exact lam_sub_m_lt_p c
  have V2 : ⟪F.N 2, Tp x (l96 x, xV96 x)⟫ < 0 := by
    rw [inner_Tw_Tp96 c hQ] at en2; exact neg_of_mul_neg_right en2 hp.le
  have V3 : ⟪F.N 3, Tp x (l96 x, xV96 x)⟫ < 0 := by
    rw [inner_Tw_Tp96 c hQ] at en3; exact neg_of_mul_neg_right en3 hp.le
  have V4 : ⟪F.N 4, Tp x (l96 x, xV96 x)⟫ ≤ 0 := by
    rw [inner_Tw_Tp96 c hQ] at en4
    have : (1 - (sdOf x).p * L0' (sdOf x)) * ⟪F.N 4, Tp x (l96 x, xV96 x)⟫ = 0 := en4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · exact h.le
  have V6 : ⟪F.N 6, Tp x (l96 x, xV96 x)⟫ < 0 := by
    rw [inner_Tw_Tp96 c hQ] at en6; exact neg_of_mul_neg_right en6 hp.le
  have hrel : (sdOf x).p * ⟪F.N 6, x 0 - x 1⟫ + (1 - ((sdOf x).lam - (sdOf x).m)) * ⟪F.N 6, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 6, x 6 - x 1⟫ = ⟪F.N 6, x 2 - x 1⟫ := by
    have e := congrArg (fun w => ⟪F.N 6, w⟫) (B17Bridge.hxY F 3)
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 1, F.zero 6 3 (by decide)] at e
    have eB : ⟪F.N 6, x 2 - x 1⟫ = 0 - F.f 6 (x 1) := by rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]
    rw [hp3_96' F, hq3_96' F] at e
    linarith
  have hr : 0 < Yf x 3 2 := (O38Pencil.yf_pos' F 3 (Or.inl rfl)).2.2
  have hpl : (sdOf x).p * l96 x = (sdOf x).lam - (sdOf x).m := by
    unfold l96; have := a.hp.ne'; field_simp
  have key : ∀ xs : ℝ, (sdOf x).p * ⟪F.N 6, Tp x (l96 x, xs)⟫ = (Yf x 3 2 + (sdOf x).p * xs) * ⟪F.N 6, x 6 - x 1⟫ := by
    intro xs
    rw [tp_inner]; simp only
    linear_combination (-1) * hrel + ⟪F.N 6, x 2 - x 1⟫ * hpl
  have nC : ⟪F.N 6, x 6 - x 1⟫ < 0 := by
    have := key (xV96 x)
    have hpos : 0 < Yf x 3 2 + (sdOf x).p * xV96 x := by nlinarith [mul_pos a.hp hX]
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hpos.le hn, mul_neg_of_pos_of_neg a.hp V6]
  refine ⟨?_, ?_, (line_neg96 c hQ 4 (Or.inr (Or.inr rfl)) h0 h1 V4).1, ?_⟩
  · exact (line_neg96 c hQ 2 (Or.inl rfl) h0 h1 V2.le).2 V2
  · exact (line_neg96 c hQ 3 (Or.inr (Or.inl rfl)) h0 h1 V3.le).2 V3
  · have := key xs0
    have hpos : 0 < Yf x 3 2 + (sdOf x).p * xs0 := by nlinarith [mul_pos a.hp h0]
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hpos nC, mul_nonneg a.hp.le hn]

/-- (15): `z6(T*) > 0` (`k z6 = k j' + Y i' + l (XY - k^2)` with `i', j' >= 0`, `XY > k^2`) -/
theorem d6_96 (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0) (hz2 : ⟪x 2 - x 1, Tp x (l96 x, xs0)⟫ = 0) :
    0 < ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫ := by
  have hl := l96_pos c hQ
  obtain ⟨gAB, gAC, hab, hac, hbc0, ha, hb, hcc⟩ := gm_pos83 c
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nC1 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]; ring
  have cs := cs_strict nC1 nB1 hcc
  have cs' : q83BC x ^ 2 < q83B x * q83C x := by
    have h := real_inner_comm (x 2 - x 1) (x 6 - x 1)
    unfold q83BC q83B q83C
    rw [h] at cs
    nlinarith [cs]
  have hs : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have e6 := z6_gram x (l96 x, xs0)
  have e2 := z2_gram x (l96 x, xs0)
  have hz : -q83AB x + l96 x * q83B x + xs0 * q83BC x = 0 := by rw [← e2]; exact hz2
  rw [hs, inner_sub_left, e6, hz2, sub_zero]
  have hbc : q83BC x < 0 := hBC
  have key : (-q83BC x) * (-q83AC x + l96 x * q83BC x + xs0 * q83C x) =
      q83AC x * q83BC x - q83C x * q83AB x + l96 x * (q83B x * q83C x - q83BC x ^ 2) := by
    linear_combination (-q83C x) * hz
  have hpos : 0 < (-q83BC x) * (-q83AC x + l96 x * q83BC x + xs0 * q83C x) := by
    rw [key]; nlinarith [mul_nonneg_of_nonpos_of_nonpos hac hbc.le, mul_nonneg (neg_nonneg.2 hab) hcc.le,
      mul_pos hl (sub_pos.2 cs')]
  exact pos_of_mul_pos_right hpos (neg_pos.2 hbc).le

private theorem ZT_rep96' (F : S0xFac 9 s0x_S24 x) (y xs : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) • Tp x (y, xs) =
      (y + xs - 1) • WallEdges.Wv x +
        (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (y + xs - 1) * (sdOf x).p)) • (x 0 - x 2) +
        (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs - (y + xs - 1) * (sdOf x).h) • (x 6 - x 2) := by
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have e : Tp x (y, xs) = -(x 0 - x 2) + xs • (x 6 - x 2) + (y + xs - 1) • (x 2 - x 1) := by
    simp only [Tp]; module
  rw [e, smul_add, smul_add, smul_comm _ (y + xs - 1) (x 2 - x 1), hv]
  module

/-- scalar core of (16)+(17) for `z3`: from the three Gram identities of `Z T*` in the frame `W, I, E` -/
private theorem d3s (p m h θ lam d0 R0 DD l xs e g3 QQ PP : ℝ) (hp : 0 < p) (hm : 0 < m) (hh : 0 < h)
    (hθ0 : 0 < θ) (hd0 : 0 < d0) (hl : 0 < l)
    (hml : m = lam - p * l) (hc1 : (1 - θ) * d0 ≤ m) (he : 0 < e)
    (h14 : h * (1 - θ) - p * R0 ≤ lam * (m / d0 - (1 - θ)))
    (hQQ : QQ = p * d0 * PP) (hPP : PP = (R0 + θ * (1 - θ)) * DD)
    (hgB : 0 = (l + xs - 1) * QQ - p * (-((p + m + h) + (l + xs - 1) * p)) * (PP + θ * (θ * DD))
      + (-h * (-((p + m + h) + (l + xs - 1) * p)) - p * ((p + m + h) * xs - (l + xs - 1) * h)) * (θ * DD)
      - h * ((p + m + h) * xs - (l + xs - 1) * h) * DD)
    (hgG : (p + m + h) * g3 = (l + xs - 1) * QQ + lam * (-((p + m + h) + (l + xs - 1) * p)) * (θ * DD)
      + lam * ((p + m + h) * xs - (l + xs - 1) * h) * DD)
    (hgE : (p + m + h) * e = (-((p + m + h) + (l + xs - 1) * p)) * (θ * DD)
      + ((p + m + h) * xs - (l + xs - 1) * h) * DD) :
    0 < g3 ∧ (h * (1 - θ) - p * R0 < l * (p * θ + h) → lam * e < g3) := by
  have hZ : 0 < p + m + h := by linarith
  have hden : 0 < lam - (1 - θ) * d0 + l * d0 := by nlinarith [mul_pos hl hd0, mul_pos hp hl]
  have key : (lam - (1 - θ) * d0 + l * d0) * ((l + xs - 1) * QQ) =
      d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) * ((p + m + h) * e) := by
    rw [hgE]; subst hQQ hPP hml
    linear_combination (d0 * (1 - l - θ)) * hgB
  have hG : (p + m + h) * g3 = (l + xs - 1) * QQ + lam * ((p + m + h) * e) := by
    rw [hgE]; linear_combination hgG
  have h14' : d0 * (h * (1 - θ) - p * R0) ≤ lam * (m - (1 - θ) * d0) := by
    have : lam * (m / d0 - (1 - θ)) = lam * (m - (1 - θ) * d0) / d0 := by field_simp
    rw [this, le_div_iff₀ hd0] at h14; linarith
  have hlm : 0 < lam - m := by rw [hml]; nlinarith [mul_pos hp hl]
  have hN : 0 < d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) + lam * (lam - (1 - θ) * d0 + l * d0) := by
    have t1 : 0 < d0 * l * (p * θ + h + lam) :=
      mul_pos (mul_pos hd0 hl) (by have h1 := mul_pos hp hθ0; have h2 : 0 < lam := by linarith
                                   linarith)
    have t2 : 0 < lam * (lam - m) := mul_pos (by linarith) hlm
    linarith
  have hZe : 0 < (p + m + h) * e := mul_pos hZ he
  refine ⟨?_, fun hw => ?_⟩
  swap
  · have hrhs : 0 < ((p + m + h) * e) * (d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h))) :=
      mul_pos hZe (mul_pos hd0 (by linarith only [hw]))
    have h1 : 0 < (lam - (1 - θ) * d0 + l * d0) * ((l + xs - 1) * QQ) := by rw [key]; linarith only [hrhs]
    have h2 : 0 < (l + xs - 1) * QQ := (mul_pos_iff_of_pos_left hden).1 h1
    have h3 : 0 < (p + m + h) * (g3 - lam * e) := by linarith only [hG, h2]
    linarith only [(mul_pos_iff_of_pos_left hZ).1 h3]
  have hfin : 0 < (lam - (1 - θ) * d0 + l * d0) * ((p + m + h) * g3) := by
    have : (lam - (1 - θ) * d0 + l * d0) * ((p + m + h) * g3) =
        ((p + m + h) * e) * (d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) + lam * (lam - (1 - θ) * d0 + l * d0)) := by
      rw [hG]; linear_combination key
    rw [this]; exact mul_pos hZe hN
  exact (mul_pos_iff_of_pos_left hZ).1 ((mul_pos_iff_of_pos_left hden).1 hfin)


/-- (16)+(17), `z3 > z2`: `w > -lam` at `T*`; zero-depth line monotonicity, `D4 h < p R`, (14), (18) -/
theorem d3x_96 (c : Ctx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96 x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96 x, xs0)⟫ = 0) : 0 < ⟪x 3 - x 2, Tp x (l96 x, xs0)⟫ ∧
      (D96 x < l96 x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) →
        (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫ < ⟪x 3 - x 2, Tp x (l96 x, xs0)⟫) := by
  have a := scA_of c
  have c8 := sc8_of c
  have hDD := DD_pos F
  have hl := l96_pos c hQ
  have hpl : (sdOf x).p * l96 x = (sdOf x).lam - (sdOf x).m := by
    unfold l96; have := a.hp.ne'; field_simp
  have he := d6_96 c hQ hBC hz2
  have hrep := ZT_rep96' F (l96 x) xs0
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hx3 := x3_rep96 (x := x)
  have hdl := dlt_zero c
  have hch := hcDD F
  have gB := gI F 1 (-(sdOf x).p) (-(sdOf x).h) (l96 x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96 x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96 x + xs0 - 1) * (sdOf x).h)
  rw [← hB, ← hrep, real_inner_smul_left, real_inner_smul_right, hz2] at gB
  have gG := gI F 1 0 (sdOf x).lam (l96 x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96 x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96 x + xs0 - 1) * (sdOf x).h)
  rw [← hx3, ← hrep, real_inner_smul_right] at gG
  have gE := gI F 0 0 1 (l96 x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96 x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96 x + xs0 - 1) * (sdOf x).h)
  have hEE : (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) = x 6 - x 2 := by module
  rw [hEE, ← hrep, real_inner_smul_right] at gE
  have eQ := a.eQ
  have eP := a.eP
  have hQd : QQ x = (sdOf x).p * (sdOf x).d0 * PP x := by
    have h1 : (sdOf x).Q = QQ x / DD x := rfl
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h1, h2] at eQ
    field_simp at eQ; linarith
  have hPP : PP x = ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [← eP, h2]; field_simp
  have hθ : WallEdges.chi x = (sdOf x).θ * DD x := hch
  have hth : th x = (sdOf x).θ := rfl
  rw [hdl, hθ, hth] at gB gG gE
  exact d3s (xs := xs0) (QQ := QQ x) (PP := PP x) (DD := DD x) _ _ _ _ _ _ _ _ _ _ a.hp a.hm a.hh a.hθ0 a.hd0 hl
    (by linarith) c8.c1 he hDb hQd hPP (by linear_combination gB) (by linear_combination gG)
    (by linear_combination gE)

private theorem d3_96 (c : Ctx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96 x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96 x, xs0)⟫ = 0) : 0 < ⟪x 3 - x 2, Tp x (l96 x, xs0)⟫ :=
  (d3x_96 c hQ hDb hBC hz2).1

/-- 3a: `(u + 2 lam) D <= 2 lam h σ` (from the tangent bound `p <= y*`, caps `k3`, `k12`, and (14)) -/
private theorem fb3a (p m h θ lam d0 R0 u v0 R D : ℝ) (hl1 : lam < 1)
    (hθ0 : 0 < θ) (hd0 : 0 < d0)
    (hηu : 1 - lam < u) (hu1 : u < 1) (hv01 : 1 < v0) (hvR : v0 ≤ R)
    (hpv0 : p < v0) (htan : p * ((1 - θ) * v0 + θ * u) ≤ u * v0)
    (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) (k12 : θ * R ≤ p * (R0 + θ))
    (hD : D = h * (1 - θ) - p * R0) (hc : d0 * D ≤ lam * (m - (1 - θ) * d0)) :
    (u + 2 * lam) * D ≤ 2 * lam * (h * (1 - θ)) := by
  have hl0 : 0 < lam := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v0 := by linarith
  have s1 : (1 - θ) * v0 * (p - u) ≤ θ * u * (v0 - p) := by nlinarith [htan]
  have s2 : θ * u * (v0 - p) ≤ θ * v0 * (v0 - p) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show u ≤ v0 by linarith) hθ0.le) (show 0 ≤ v0 - p by linarith)
  have s3 : (1 - θ) * (p - u) ≤ θ * (v0 - p) := by
    have : v0 * ((1 - θ) * (p - u)) ≤ v0 * (θ * (v0 - p)) := by nlinarith [s1, s2]
    exact le_of_mul_le_mul_left this hv0
  have s4 : (1 - θ) * (p - u) ≤ p * R0 := by nlinarith [s3, k12]
  have s5 : u * (m - (1 - θ) * d0) ≤ 2 * d0 * (p * R0) := by
    nlinarith [k3, s4, mul_le_mul_of_nonneg_left s4 hd0.le]
  have s6 : u * (d0 * D) ≤ lam * (u * (m - (1 - θ) * d0)) := by
    have := mul_le_mul_of_nonneg_left hc hu0.le
    nlinarith [this]
  have s7 : u * D ≤ 2 * lam * (p * R0) := by
    have h1 : d0 * (u * D) ≤ d0 * (2 * lam * (p * R0)) := by
      linarith [s6, mul_le_mul_of_nonneg_left s5 hl0.le]
    exact le_of_mul_le_mul_left h1 hd0
  have e : 2 * lam * (p * R0) = 2 * lam * (h * (1 - θ) - D) := by rw [hD]; ring
  linarith [s7, e]

/-- (4): `(u + 2 lam) R D < 2 lam^2 θ` -/
private theorem fb4 (p h θ lam d0 R0 u R D Q : ℝ) (hp : 0 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0)
    (hR0 : 0 ≤ R0) (hl0 : 0 < lam) (hR : 0 < R)
    (eQ : Q = p * d0 * (R0 + θ * (1 - θ))) (hQ : Q ≤ lam * (θ - lam))
    (k4 : h * R ≤ p * d0 * (R0 + θ))
    (h3a : (u + 2 * lam) * D ≤ 2 * lam * (h * (1 - θ))) :
    (u + 2 * lam) * (R * D) < 2 * lam ^ 2 * θ := by
  have hσ : 0 < 1 - θ := by linarith
  have hP : h * R * (1 - θ) ≤ Q := by
    have h1 := mul_le_mul_of_nonneg_left k4 hσ.le
    have h2 : 0 ≤ θ * R0 := mul_nonneg hθ0.le hR0
    rw [eQ]; nlinarith [mul_nonneg (mul_pos hp hd0).le h2]
  have h4 : (u + 2 * lam) * (R * D) ≤ 2 * lam * (lam * (θ - lam)) := by
    have := mul_le_mul_of_nonneg_left h3a hR.le
    nlinarith [mul_le_mul_of_nonneg_left (hP.trans hQ) hl0.le]
  nlinarith [h4, mul_pos hl0 hl0]

/-- (5): `R (lam - m) >= lam^2` -/
private theorem fb5 (m θ lam u v0 R Q : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hl0 : 0 < lam) (hmL : m ≤ lam)
    (hu0 : 0 < u) (hv0 : 0 < v0) (hvR : v0 ≤ R) (eu : lam * u = v0 * (u - (1 - lam)))
    (hQ : Q ≤ lam * (θ - lam)) (hmu : m * u * θ ≤ Q) : lam ^ 2 ≤ R * (lam - m) := by
  have hσ : 0 < 1 - θ := by linarith
  have h5a : u * θ * (lam - m) ≥ lam * θ * (u - (1 - lam)) := by
    linarith only [hmu, hQ, mul_nonneg (mul_pos hl0 hl0).le hσ.le]
  have h5b : v0 * (u * θ * (lam - m)) ≥ lam * θ * (lam * u) := by
    have := mul_le_mul_of_nonneg_left h5a hv0.le
    have e : v0 * (lam * θ * (u - (1 - lam))) = lam * θ * (lam * u) := by
      linear_combination (-(lam * θ)) * eu
    linarith only [this, e]
  have h5c : lam ^ 2 ≤ v0 * (lam - m) := by
    have huθ : 0 < u * θ := mul_pos hu0 hθ0
    have : (u * θ) * lam ^ 2 ≤ (u * θ) * (v0 * (lam - m)) := by linarith only [h5b]
    exact le_of_mul_le_mul_left this huθ
  exact h5c.trans (mul_le_mul_of_nonneg_right hvR (sub_nonneg.2 hmL))

/-- (6)+(7): from `K < lam`: `2 p θ < (u + 2 lam)(p θ + h)` -/
private theorem fb7 (p h θ lam d0 u R D4 : ℝ) (hp : 0 < p) (hθ0 : 0 < θ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hhη : h ≤ 1 - lam) (hηu : 1 - lam < u) (hR1 : 1 < R) (c2 : θ * d0 ≤ h)
    (hD4 : 0 < D4) (hD4d : D4 ≤ d0) (hK : p * (R - lam) < D4 * (h + lam)) :
    2 * (p * θ) < (u + 2 * lam) * (p * θ + h) := by
  have h6a : p * (R - lam) < d0 := by
    have hD := mul_le_of_le_one_right hD4.le (show h + lam ≤ 1 by linarith only [hhη])
    exact hK.trans_le (hD.trans hD4d)
  have hpθ : 0 < p * θ := mul_pos hp hθ0
  have h6 : p * θ * (1 - lam) < h := by
    have h1 := mul_lt_mul_of_pos_left h6a hθ0
    have h2 : p * θ * (1 - lam) < p * θ * (R - lam) := by linarith only [mul_pos hpθ (sub_pos.2 hR1)]
    linarith only [h1, h2, c2]
  have e1 : p * θ * (2 - lam) < p * θ + h := by linarith only [h6]
  have e2 : 2 < (u + 2 * lam) * (2 - lam) := by
    have h := mul_lt_mul_of_pos_right hηu (show 0 < 2 - lam by linarith only [hl1])
    linarith only [h, mul_pos hl0 (sub_pos.2 hl1)]
  linarith only [mul_pos hpθ (sub_pos.2 e2), mul_lt_mul_of_pos_left e1 (show 0 < u + 2 * lam by linarith)]

/-- 3a-3c combined: `p D < (lam - m)(p θ + h)` -/
private theorem fb96 (p m h θ lam d0 R0 u v0 R D4 Q D : ℝ) (hp : 0 < p)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hl1 : lam < 1) (hmL : m ≤ lam) (hd0 : 0 < d0) (hR0 : 0 ≤ R0)
    (hhη : h ≤ 1 - lam) (hηu : 1 - lam < u) (hu1 : u < 1) (hv01 : 1 < v0) (hvR : v0 ≤ R)
    (eu : lam * u = v0 * (u - (1 - lam))) (hpv0 : p < v0)
    (htan : p * ((1 - θ) * v0 + θ * u) ≤ u * v0)
    (eQ : Q = p * d0 * (R0 + θ * (1 - θ))) (hQ : Q ≤ lam * (θ - lam))
    (c2 : θ * d0 ≤ h) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ)))
    (k4 : h * R ≤ p * d0 * (R0 + θ)) (k12 : θ * R ≤ p * (R0 + θ))
    (hmu : m * u * θ ≤ Q) (hD : D = h * (1 - θ) - p * R0)
    (hc : d0 * D ≤ lam * (m - (1 - θ) * d0))
    (hD4 : 0 < D4) (hD4d : D4 ≤ d0) (hK : p * (R - lam) < D4 * (h + lam)) :
    p * D < (lam - m) * (p * θ + h) := by
  have hl0 : 0 < lam := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v0 := by linarith
  have hR0' : 0 < R := by linarith
  have hR1 : 1 < R := by linarith
  have h3a := fb3a p m h θ lam d0 R0 u v0 R D hl1 hθ0 hd0 hηu hu1 hv01 hvR hpv0 htan k3 k12 hD hc
  have h4' := fb4 p h θ lam d0 R0 u R D Q hp hθ0 hθ1 hd0 hR0 hl0 hR0' eQ hQ k4 h3a
  have h5 := fb5 m θ lam u v0 R Q hθ0 hθ1 hl0 hmL hu0 hv0 hvR eu hQ hmu
  have h7 := fb7 p h θ lam d0 u R D4 hp hθ0 hl0 hl1 hhη hηu hR1 c2 hD4 hD4d hK
  have hcR : 0 < u + 2 * lam := by linarith
  have hRlm : 0 < R * (lam - m) := lt_of_lt_of_le (by positivity) h5
  have f1 : (u + 2 * lam) * (R * D) * p < 2 * lam ^ 2 * θ * p := mul_lt_mul_of_pos_right h4' hp
  have f2 : 2 * lam ^ 2 * θ * p ≤ 2 * (p * θ) * (R * (lam - m)) := by linarith only [mul_le_mul_of_nonneg_right h5 (mul_pos hp hθ0).le]
  have f3 : 2 * (p * θ) * (R * (lam - m)) < (u + 2 * lam) * (p * θ + h) * (R * (lam - m)) :=
    mul_lt_mul_of_pos_right h7 hRlm
  have f4 : ((u + 2 * lam) * R) * (p * D) < ((u + 2 * lam) * R) * ((lam - m) * (p * θ + h)) := by linarith only [f1, f2, f3]
  exact lt_of_mul_lt_mul_left f4 (mul_pos hcR hR0').le

/-- `D4 h < p R` independently of `Kge96` (A99 3d) -/
private theorem D4h96 (p m h θ lam d0 R0 R D4 Q : ℝ) (hp : 0 < p) (hm : 0 < m) (hh : 0 < h)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hmL : m ≤ lam) (hd0 : 0 < d0) (hR0 : 0 ≤ R0)
    (hhη : h ≤ 1 - lam) (hR1 : 1 < R) (k1 : R ≤ p + m)
    (eQ : Q = p * d0 * (R0 + θ * (1 - θ))) (hQ : Q ≤ lam * (θ - lam))
    (c2 : θ * d0 ≤ h) (k4 : h * R ≤ p * d0 * (R0 + θ))
    (hD4d : D4 ≤ d0) : D4 * h < p * R := by
  have hl0 : 0 < lam := by linarith
  have hσ : 0 < 1 - θ := by linarith
  have hpη : 1 - lam < p := by linarith
  have hD41 : D4 ≤ 1 := by
    rcases le_or_gt (1 - lam) θ with h1 | h1
    · have : θ * d0 ≤ 1 - lam := c2.trans hhη
      nlinarith
    · have hP : h * R * (1 - θ) ≤ Q := by
        have h1' := mul_le_mul_of_nonneg_left k4 hσ.le
        have h2 : 0 ≤ θ * R0 := mul_nonneg hθ0.le hR0
        rw [eQ]; nlinarith [mul_nonneg (mul_pos hp hd0).le h2]
      have hlt : lam * (θ - lam) < (1 - θ) * θ := by nlinarith
      have hhR : h * R < θ := by
        have : (h * R) * (1 - θ) < θ * (1 - θ) := by nlinarith
        exact lt_of_mul_lt_mul_right this hσ.le
      have hhθ : h < θ := by nlinarith
      have : θ * d0 < θ := by linarith
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hD41 hh.le]

/-- tangent bound `p <= y*` in the form `p ((1 - θ) v0 + θ u) <= u v0` (`1/y* = σ/u + θ/v0`) -/
private theorem tang96 (c : Ctx x F s t) : (sdOf x).p * ((1 - (sdOf x).θ) * (sdOf x).v0 + (sdOf x).θ * (sdOf x).u) ≤
    (sdOf x).u * (sdOf x).v0 := by
  have W := A54.wd_of A54.psiPos c.N
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : 0 < ⟪F.N 3, x 6 - x 2⟫ := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - WallEdges.lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae' : 0 < a - e := by linarith
  have hd : enU x - (1 - WallEdges.lam x) = WallEdges.lam x * (a - e) / a := by rw [hu]; field_simp; ring
  have hv0 : WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x)) = (a - WallEdges.lam x * e) / (a - e) := by
    have : a - WallEdges.lam x * e ≠ 0 := by nlinarith
    rw [hd, hu]
    field_simp
  have hys : ys F = (a - WallEdges.lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hae2 : 0 < a - WallEdges.lam x * e := by nlinarith
  have hae3 : 0 < a - th x * e := by nlinarith
  have hpy : pp x * (a - th x * e) ≤ a - WallEdges.lam x * e := by
    have : pp x ≤ (a - WallEdges.lam x * e) / (a - th x * e) := by rw [← hys]; exact c.R.1
    rwa [le_div_iff₀ hae3] at this
  show pp x * ((1 - th x) * (WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x))) + th x * enU x) ≤
    enU x * (WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x)))
  rw [hv0, hu]
  have key : (a - WallEdges.lam x * e) / a * ((a - WallEdges.lam x * e) / (a - e)) -
      pp x * ((1 - th x) * ((a - WallEdges.lam x * e) / (a - e)) + th x * ((a - WallEdges.lam x * e) / a)) =
      (a - WallEdges.lam x * e) * ((a - WallEdges.lam x * e) - pp x * (a - th x * e)) / (a * (a - e)) := by
    field_simp; ring
  have : 0 ≤ (a - WallEdges.lam x * e) * ((a - WallEdges.lam x * e) - pp x * (a - th x * e)) / (a * (a - e)) :=
    div_nonneg (mul_nonneg hae2.le (by linarith)) (mul_pos ha hae').le
  linarith

/-- the fallback scalar lemma at the wall point -/
private theorem fb_of (c : Ctx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96 x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    (hK : (sdOf x).p * ((sdOf x).R - (sdOf x).lam) < (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam)) :
    (sdOf x).p * D96 x < ((sdOf x).lam - (sdOf x).m) * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) := by
  have a := scA_of c
  have b := sc6_of c
  have c8 := sc8_of c
  have k := sc10_of c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hL4 := WallEdges.L4_pos F W.H.hO W.H.hR
  have hD4p : 0 < (sdOf x).D4 := div_pos hL4 hF4
  have hu0 : 0 < (sdOf x).u := by linarith [b.hηu, a.hl1]
  have hv0 : 0 < (sdOf x).v0 := by linarith [b.hv01]
  have eu : (sdOf x).lam * (sdOf x).u = (sdOf x).v0 * ((sdOf x).u - (1 - (sdOf x).lam)) := by
    have := b.e1
    field_simp at this
    linarith
  have eQ : (sdOf x).Q = (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) := by
    rw [a.eQ, a.eP]
  have hc : (sdOf x).d0 * D96 x ≤ (sdOf x).lam * ((sdOf x).m - (1 - (sdOf x).θ) * (sdOf x).d0) := by
    have h14 := hDb
    have : (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)) =
        (sdOf x).lam * ((sdOf x).m - (1 - (sdOf x).θ) * (sdOf x).d0) / (sdOf x).d0 := by
      field_simp [a.hd0.ne']
    rw [this, le_div_iff₀ a.hd0] at h14; linarith
  have k12 : (sdOf x).θ * (sdOf x).R ≤ (sdOf x).p * ((sdOf x).R0 + (sdOf x).θ) := by
    have := k.k12; rw [a.eR0] at *; linarith
  exact fb96 (sdOf x).p (sdOf x).m (sdOf x).h (sdOf x).θ (sdOf x).lam (sdOf x).d0 (sdOf x).R0 (sdOf x).u
    (sdOf x).v0 (sdOf x).R (sdOf x).D4 (sdOf x).Q (D96 x) a.hp a.hθ0 a.hθ1 a.hl1 a.hmL a.hd0 a.hR0
    a.hhη b.hηu b.hu1 b.hv01 (by linarith [b.hv0v, a.eR, a.hκ0]) eu b.hpv0 (tang96 c) eQ hQ c8.c2 k.k3 k.k4 k12
    (Qmu_alg a k) rfl hc hD4p (D4_le_d0 c hQ) hK

/-- `D4 h < p R` (A99 3d) at the wall point -/
private theorem D4h_of (c : Ctx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    (sdOf x).D4 * (sdOf x).h < (sdOf x).p * (sdOf x).R := by
  have a := scA_of c
  have b := sc6_of c
  have c8 := sc8_of c
  have k := sc10_of c
  have eQ : (sdOf x).Q = (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) := by
    rw [a.eQ, a.eP]
  exact D4h96 (sdOf x).p (sdOf x).m (sdOf x).h (sdOf x).θ (sdOf x).lam (sdOf x).d0 (sdOf x).R0 (sdOf x).R
    (sdOf x).D4 (sdOf x).Q a.hp a.hm a.hh a.hθ0 a.hθ1 a.hmL a.hd0 a.hR0 a.hhη
    (by linarith [b.hv01, b.hv0v, a.eR, a.hκ0]) k.k1 eQ hQ c8.c2 k.k4 (D4_le_d0 c hQ)


/-- scalar core of `z4 > z2`: `p g4 = F4 [(p + D4) g3 + e (p (R - lam) - D4 (h + lam))]` -/
private theorem d4s (W0 i0 e g3 g4 F4 L4 K4 p h lam D4 R : ℝ) (hF4 : 0 < F4) (hD4 : D4 = L4 / F4)
    (hR : R = (1 - L4) / F4 + K4 / F4) (hW : W0 = p * i0 + h * e)
    (hg4 : g4 = F4 * W0 + L4 * i0 + (K4 - L4 + 1) * e) (hp : 0 < p)
    (hpos : 0 < (p + D4) * g3 + e * (p * (R - lam) - D4 * (h + lam))) (hg3 : g3 = W0 + lam * e) : 0 < g4 := by
  have hL : L4 = D4 * F4 := by rw [hD4]; field_simp
  have hRF : R * F4 = 1 - L4 + K4 := by rw [hR]; field_simp
  have key : p * g4 = F4 * ((p + D4) * g3 + e * (p * (R - lam) - D4 * (h + lam))) := by
    have e1 : p * i0 = W0 - h * e := by linarith
    rw [hg4, hg3]
    have : p * (F4 * W0 + L4 * i0 + (K4 - L4 + 1) * e) = F4 * W0 * p + L4 * (p * i0) + p * (K4 - L4 + 1) * e := by ring
    rw [this, e1]
    have e2 : p * (K4 - L4 + 1) = p * (R * F4) := by rw [hRF]; ring
    linear_combination e * e2 + (W0 - h * e) * hL
  have : 0 < p * g4 := by rw [key]; exact mul_pos hF4 hpos
  exact (mul_pos_iff_of_pos_left hp).1 this

/-- (17), `z4 > z2`: `(p + D4) w + p R - D4 h > 0`; from `w > -lam` (d3) and `D4 (h + lam) <= p (R - lam)` -/
theorem d4_96 (c : Ctx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96 x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96 x, xs0)⟫ = 0) : 0 < ⟪x 4 - x 2, Tp x (l96 x, xs0)⟫ := by
  have a := scA_of c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hL4 := WallEdges.L4_pos F W.H.hO W.H.hR
  have hd3 := d3x_96 c hQ hDb hBC hz2
  have hg3 := hd3.1
  have he := d6_96 c hQ hBC hz2
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have hW : ⟪WallEdges.Wv x, Tp x (l96 x, xs0)⟫ = (sdOf x).p * ⟪x 0 - x 2, Tp x (l96 x, xs0)⟫ +
      (sdOf x).h * ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫ := by
    have := congrArg (fun v => ⟪v, Tp x (l96 x, xs0)⟫) hB
    simp only [inner_add_left, real_inner_smul_left, hz2, mul_zero, one_mul] at this
    linarith
  have hx4 : x 4 - x 2 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
      (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
    rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, x46 c]; module
  have hx3 : x 3 - x 2 = WallEdges.Wv x + (sdOf x).lam • (x 6 - x 2) := hT5
  have hg3' : ⟪x 3 - x 2, Tp x (l96 x, xs0)⟫ =
      ⟪WallEdges.Wv x, Tp x (l96 x, xs0)⟫ + (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left]
  have hg4' : ⟪x 4 - x 2, Tp x (l96 x, xs0)⟫ = WallEdges.F4 x * ⟪WallEdges.Wv x, Tp x (l96 x, xs0)⟫ +
      WallEdges.L4 x * ⟪x 0 - x 2, Tp x (l96 x, xs0)⟫ +
      (WallEdges.K4 x - WallEdges.L4 x + 1) * ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫ := by
    rw [hx4, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have hD4 : (sdOf x).D4 = WallEdges.L4 x / WallEdges.F4 x := rfl
  have hR : (sdOf x).R = (1 - WallEdges.L4 x) / WallEdges.F4 x + WallEdges.K4 x / WallEdges.F4 x := rfl
  have hD4p : 0 < (sdOf x).D4 := by rw [hD4]; exact div_pos hL4 hF4
  have hpos : 0 < ((sdOf x).p + (sdOf x).D4) * ⟪x 3 - x 2, Tp x (l96 x, xs0)⟫ +
      ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫ * ((sdOf x).p * ((sdOf x).R - (sdOf x).lam) -
        (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam)) := by
    by_cases hK : (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam) ≤ (sdOf x).p * ((sdOf x).R - (sdOf x).lam)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [a.hp]) hg3) (mul_nonneg he.le (by linarith))
    · push Not at hK
      have hfb := fb_of c hQ hDb hK
      have hlt : D96 x < l96 x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) := by
        have : l96 x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) =
            ((sdOf x).lam - (sdOf x).m) * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) / (sdOf x).p := by
          unfold l96; ring
        rw [this, lt_div_iff₀ a.hp]; linarith
      have hw := hd3.2 hlt
      have hDh := D4h_of c hQ
      have e1 := mul_pos (show 0 < (sdOf x).p + (sdOf x).D4 by linarith [a.hp]) (sub_pos.2 hw)
      have e2 := mul_pos he (sub_pos.2 hDh)
      nlinarith [e1, e2]
  exact d4s _ _ _ _ _ (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x) (sdOf x).p (sdOf x).h (sdOf x).lam
    (sdOf x).D4 (sdOf x).R hF4 hD4 hR hW hg4' a.hp hpos hg3'

private theorem depths96 (c : Ctx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96 x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96 x, xs0)⟫ = 0) :
    0 < ⟪x 3 - x 2, Tp x (l96 x, xs0)⟫ ∧ 0 < ⟪x 4 - x 2, Tp x (l96 x, xs0)⟫ ∧
      0 < ⟪x 6 - x 2, Tp x (l96 x, xs0)⟫ :=
  ⟨d3_96 c hQ hDb hBC hz2, d4_96 c hQ hDb hBC hz2, d6_96 c hQ hBC hz2⟩

/-- 3a: finish for `V > U` -/
private theorem finish96 (c : Ctx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0)
    (hDb : D96 x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ))) : Gen.SplitAny F := by
  obtain ⟨xs0, h0, h1, hz2⟩ := exists_xs0_96 c hQ hz
  have hBC := bc_neg96 c hQ hz
  obtain ⟨n2, n3, n4, n6⟩ := signs96 c h1t hQ h0 h1
  obtain ⟨d3, d4, d6⟩ := depths96 c hQ hDb hBC hz2
  exact split_of_tstar96 c hQ h0 hBC hz2 n2 n3 n4 n6 d3 d4 d6

theorem z2Nonpos : A90.Z2Nonpos := by
  intro x F s t c h1t hQ hz
  by_cases hL : Gen.LexAny F
  · exact absurd hL c.N.1.2.1.1.2.2.2.1
  · rcases le_or_gt (D96 x) 0 with hD | hD
    · refine finish96 c h1t hQ hz ?_
      have a := scA_of c
      have c8 := sc8_of c
      have h1 : (1 - (sdOf x).θ) ≤ (sdOf x).m / (sdOf x).d0 := by
        rw [le_div_iff₀ a.hd0]; linarith [c8.c1]
      have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
      nlinarith [mul_nonneg hl.le (sub_nonneg.2 h1)]
    · exact finish96 c h1t hQ hz (D_bound96 c h1t hL hQ hD)

end Minimality.A96
