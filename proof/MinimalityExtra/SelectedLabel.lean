module

public import MinimalityExtra.ThreeBalancedVertices
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.TiedSides
public import MinimalityExtra.UnimodalOutline

/-!
# The selected label of a bipyramid over a pentagon in nine numbers

The case `Sel` of `ThreeBalancedVertices.Hyp.reduce`. With `p`, `e`, `g` the vectors from `3` to `5`, `4`, `6` the solid satisfies
`p = a (2 - 3) + b e - m g`, `0 - 3 = J p + c e + k g`, `1 - 3 = i p - d e + f g` (`StoppedWall.Ring`, in the numbering
`y = x ∘ σ`). The faces `015` and `016` contain the directions `s1 g - e`, `s0 g - e`.

- `Label`: The inequalities between the numbers. `Frame`: The numbers of a solid.
- `parallel_side`: If moreover the face `125` is parallel to the side `34` (a tie at the vertex `1`), the solid is locally Rupert. If `126`
  is parallel to it too, this is the theorem about two parallel sides of the ring. Otherwise the heights at the edge `36` and the rows of
  the views along the side `34` show that the view from `4` to `3`, tilted, has the pentagon `1 6 4 5 2` as its outline that is unimodal.
- `numbers`: The case `Sel` is locally Rupert, or satisfies `Label`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SelectedLabel

open Minimality.TricappedViews (on off off')
open EdgeViewOfABipyramid (rename adjoint_inner)
open CentersOfABipyramid (Cen)
open OneBalancedVertex TwoWideAngles OutlineOverASide
open StoppedWall (Ring)
open ThreeBalancedVertices

variable {x y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- The inequalities of the selected label. `Numbers` has the three equations of the faces `015`, `016`, `b s1 < m`, the sign of the face
`126` on `s1 g - e`, and that `125` is visible from `3` in the direction of `6`. -/
structure Label (a b m i d f J c k H s0 s1 : ℝ) : Prop extends ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1 where
  /-- The wrong order at the vertex `0`. -/
  a1 : 1 < a
  /-- The strict wrong order at the vertex `1`: the face `125` contains no point over the side `34`. -/
  u : f * (a - 1) < m * (1 - i)
  /-- The order of the two apices. -/
  fim : i * m ≤ f
  /-- The wide angle at the vertex `1`. -/
  wide : m - b * s1 < a - 1
  /-- The balance of the vertex `1`. -/
  bal : d + 1 < i + f
  /-- The faces at the apex edge from `4` to `6` are no test. -/
  Jc : 1 ≤ J + c
  s01 : s1 < s0
  s0' : s0 < 1
  H1 : H < 1
  /-- There is no outline around `4`. -/
  Ec : m ≤ b * s0

/-- The inequalities of `Label` can hold together. -/
example : Label (3/2) (31/8) 2 (1/4) (1/4) (9/4) (3/8) (19/8) (7/12) (-25/6) (5/6) (1/2) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Determinants -/

private theorem span3 {p e g : ℝ³} (h : det3 p e g ≠ 0) (w : ℝ³) : ∃ c1 c2 c3 : ℝ, w = c1 • p + c2 • e + c3 • g := by
  have id : det3 p e g • w = det3 w e g • p + det3 p w g • e + det3 p e w • g := by
    ext j; fin_cases j <;> simp [det3] <;> ring
  refine ⟨det3 w e g / det3 p e g, det3 p w g / det3 p e g, det3 p e w / det3 p e g, ?_⟩
  have := congrArg ((det3 p e g)⁻¹ • ·) id
  simp only [smul_add, smul_smul] at this
  rw [inv_mul_cancel₀ h, one_smul] at this
  simpa only [div_eq_inv_mul] using this

private theorem det_comb (p e g : ℝ³) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    det3 (a1 • p + a2 • e + a3 • g) (b1 • p + b2 • e + b3 • g) (c1 • p + c2 • e + c3 • g) =
      det3 p e g * (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem gram (F G w b c : ℝ³) : det3 F G w * det3 w b c =
    ⟪F, w⟫ * (⟪G, b⟫ * ⟪w, c⟫ - ⟪G, c⟫ * ⟪w, b⟫) - ⟪F, b⟫ * (⟪G, w⟫ * ⟪w, c⟫ - ⟪G, c⟫ * ⟪w, w⟫) + ⟪F, c⟫ * (⟪G, w⟫ * ⟪w, b⟫ - ⟪G, b⟫ * ⟪w, w⟫) := by
  simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

private theorem plucker (n u v a b : ℝ³) : ⟪n, u⟫ * det3 v a b - ⟪n, v⟫ * det3 u a b + ⟪n, a⟫ * det3 u v b - ⟪n, b⟫ * det3 u v a = 0 := by
  simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

/-- At an edge `w` of a face `F` and a face `G`, with third corners `b` of `F` and `c` of `G`. -/
private theorem det_edge {F G w b c : ℝ³} (Fw : ⟪F, w⟫ = 0) (Gw : ⟪G, w⟫ = 0) (Fb : ⟪F, b⟫ = 0) (Gc : ⟪G, c⟫ = 0) (Fc : ⟪F, c⟫ < 0)
    (Gb : ⟪G, b⟫ < 0) (w0 : w ≠ 0) : det3 F G w * det3 w b c < 0 := by
  rw [gram, Fw, Gw, Fb, Gc]
  have := mul_pos (mul_pos_of_neg_of_neg Fc Gb) (real_inner_self_pos.2 w0)
  linarith

/-- The two conditions on the faces at an edge, in `UnimodalOutlineNextToAViewIsLocallyRupert`. -/
private theorem hull {s t : Finset (Fin 7)} {F G : ℝ³} (hF : IsOuterNormal y s F) (hG : IsOuterNormal y t G) (o q : Fin 7) (os : o ∈ s) (ot : o ∈ t)
    (h : ∀ j, j ∈ s → j ∈ t → j = o ∨ j = q) : ∀ w ∈ univ.image y, ⟪F, w - y o⟫ ≤ 0 ∧ ⟪G, w - y o⟫ ≤ 0 ∧
      (⟪F, w - y o⟫ = 0 → ⟪G, w - y o⟫ = 0 → w = y o ∨ w = y q) := by
  intro w hw
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
  have le : ∀ {s : Finset (Fin 7)} {F : ℝ³}, IsOuterNormal y s F → o ∈ s → ⟪F, y j - y o⟫ ≤ 0 ∧ (⟪F, y j - y o⟫ = 0 → j ∈ s) :=
    fun {s F} hF os => by
      by_cases hj : j ∈ s
      · exact ⟨(on hF j o hj os).le, fun _ => hj⟩
      · have := off hF j o hj os
        exact ⟨this.le, fun h => absurd h this.ne⟩
  refine ⟨(le hF os).1, (le hG ot).1, fun h1 h2 => ?_⟩
  rcases h j ((le hF os).2 h1) ((le hG ot).2 h2) with rfl | rfl
  exacts [.inl rfl, .inr rfl]

/-! ### The tie at the vertex `1` -/

/-- **The tie, one face parallel.** The face `125` is parallel to the side `34` and the face `126` is not. -/
private theorem parallel_one (W : Ring y U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1) (a1 : 1 < a)
    (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (u : f * (a - 1) = m * (1 - i)) (ue : ⟪U 1, y 4 - y 3⟫ = 0)
    (ve : ⟪V 1, y 4 - y 3⟫ < 0) (u0 : 0 < ⟪U 0, y 4 - y 3⟫) (v0 : 0 < ⟪V 0, y 4 - y 3⟫) : IsLocallyRupert (univ.image y) := by
  by_contra hL
  obtain ⟨-, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  obtain ⟨p, hp⟩ : ∃ p, p = y 5 - y 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = y 4 - y 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = y 6 - y 3 := ⟨_, rfl⟩
  rw [← hp, ← he, ← hg] at Δ
  rw [← he] at ue ve u0 v0
  have g0 : g ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have e0 : e ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have GG : 0 < ⟪g, g⟫ := real_inner_self_pos.2 g0
  have N0 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 e0
  have eC : a • (y 2 - y 3) = p - b • e + m • g := by rw [hp, he, hg, W.hm]; module
  have eB : y 1 - y 3 = i • p - d • e + f • g := by rw [hp, he, hg, W.hB]
  have eA : y 0 - y 3 = J • p + c • e + k • g := by rw [hp, he, hg, W.hA]
  -- the heights at the edge `36`
  have S' : ⟪e, p⟫ < ⟪e, g⟫ := by
    obtain ⟨X, hX⟩ : ∃ X, ⟪p, g⟫ = X * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ GG.ne').symm⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, ⟪y 2 - y 3, g⟫ = Z * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ GG.ne').symm⟩
    obtain ⟨S, hS⟩ : ∃ S, ⟪e, g⟫ = S * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ GG.ne').symm⟩
    have h := ApexEdgeHeights.heights W Lb hL (X := X) (Z := Z) (S := S) (by rw [← hp, ← hg]; exact hX) (by rw [← hg]; exact hZ)
      (by rw [← he, ← hg]; exact hS)
    obtain ⟨-, h1, -, -, sS, -, h2⟩ := h
    rw [← he, ← hp, ← hg] at h2
    have S0 : 0 < S := Lb.s10.trans_le sS
    have X1 : X < 1 := by
      have : (a - 1) * X < (a - 1) * 1 := by linarith [mul_le_mul_of_nonneg_left sS b0.le]
      exact lt_of_mul_lt_mul_left this (sub_pos.2 a1).le
    rw [hX] at h2
    rw [hS]
    refine h2.trans_lt ?_
    have := mul_pos (mul_pos S0 GG) (sub_pos.2 X1)
    linarith
  -- the views along the side `34`
  obtain ⟨z, hz⟩ : ∃ z : Fin 7 → ℝ³, z = fun j => y (ς j) := ⟨_, rfl⟩
  have img : univ.image z = univ.image y := by
    have h : univ.image ς = univ := by decide
    rw [hz, show (fun j => y (ς j)) = y ∘ ς from rfl, ← Finset.image_image, h]
  have t1 : (i + f - d - 1) / (i + f - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have t0 : 0 < (i + f - d - 1) / (i + f - 1) := div_pos (by linarith) (by linarith)
  have eM : z 0 - (z 3 + ((i + f - d - 1) / (i + f - 1)) • (z 2 - z 3)) =
      i • (z 5 - (z 3 + ((i + f - d - 1) / (i + f - 1)) • (z 2 - z 3))) +
        f • (z 6 - (z 3 + ((i + f - d - 1) / (i + f - 1)) • (z 2 - z 3))) := by
    have L1 : i + f - 1 ≠ 0 := by linarith
    have s : ∀ (X : ℝ³) (t : ℝ), X - (y 4 + t • (y 3 - y 4)) = (X - y 3) - (1 - t) • e := fun X t => by rw [he]; module
    rw [hz]
    change y 1 - (y 4 + _ • (y 3 - y 4)) = i • (y 5 - (y 4 + _ • (y 3 - y 4))) + f • (y 6 - (y 4 + _ • (y 3 - y 4)))
    rw [s, s, s, eB, ← hp, ← hg]
    match_scalars <;> field_simp
    ring
  have Wz : TiedSides.Base z (fun j => U (j + 1)) (fun j => V (j + 1)) ((i + f - d - 1) / (i + f - 1)) i f := by
    subst hz
    exact ⟨rename W.a1 ς (by decide), rename W.a2 ς (by decide), rename W.a3 ς (by decide), rename W.a4 ς (by decide), rename W.a0 ς (by decide),
      rename W.b1 ς (by decide), rename W.b2 ς (by decide), rename W.b3 ς (by decide), rename W.b4 ς (by decide), rename W.b0 ς (by decide),
      t0.le, t1, eM⟩
  have side : z 2 - z 3 = -e := by rw [hz, he, neg_sub]; rfl
  have rows : ⟪e, y 1 - y 3⟫ ≤ ⟪e, p⟫ ∧ ⟪e, y 1 - y 3⟫ ≤ ⟪e, g⟫ := by
    have N := Wz.one_views (by rw [side]; change ⟪U 1, -e⟫ = 0; rw [inner_neg_right, ue, neg_zero])
      (by rw [side]; change 0 < ⟪V 1, -e⟫; rw [inner_neg_right]; exact neg_pos.2 ve)
      (by rw [side]; change ⟪U 0, -e⟫ < 0; rw [inner_neg_right]; exact neg_neg_of_pos u0)
      (by rw [side]; change ⟪V 0, -e⟫ < 0; rw [inner_neg_right]; exact neg_neg_of_pos v0)
    obtain ⟨η, h⟩ := N.exists
    have R := Wz.rows (by rw [img]; exact hL) h
    have r1 := R.1.1
    have r2 := R.2.1
    rw [side, inner_neg_left] at r1 r2
    have s : ∀ X, z 0 - X = (y 1 - y 3) - (X - y 3) := fun X => by rw [hz, sub_sub_sub_cancel_right]; rfl
    have z5 : z 5 = y 5 := by rw [hz]; rfl
    have z6 : z 6 = y 6 := by rw [hz]; rfl
    rw [s, z5, inner_sub_right, ← hp] at r1
    rw [s, z6, inner_sub_right, ← hg] at r2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hBP, hBQ⟩ := rows
  -- the heights of the corners of the pentagon
  have eB' : ⟪e, y 1 - y 3⟫ = i * ⟪e, p⟫ - d * ⟪e, e⟫ + f * ⟪e, g⟫ := by
    rw [eB]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  have hPE : ⟪e, p⟫ < ⟪e, e⟫ := by
    have key : (i + f - 1) * ⟪e, p⟫ ≤ d * ⟪e, e⟫ := by
      rcases le_or_gt f 1 with h | h
      · linarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hBP), mul_nonneg f0.le (sub_nonneg.2 hBQ)]
      · linarith [mul_nonneg (sub_nonneg.2 h.le) (sub_pos.2 S').le]
    have : d * ⟪e, e⟫ < (i + f - 1) * ⟪e, e⟫ := mul_lt_mul_of_pos_right (by linarith) N0
    exact lt_of_mul_lt_mul_left (key.trans_lt this) (by linarith)
  have hCP : ⟪e, y 2 - y 3⟫ < ⟪e, p⟫ := by
    have eC' : a * ⟪e, y 2 - y 3⟫ = ⟪e, p⟫ - b * ⟪e, e⟫ + m * ⟪e, g⟫ := by
      have := congrArg (⟪e, ·⟫) eC
      simpa only [inner_add_right, inner_sub_right, real_inner_smul_right] using this
    have k1 : a * f * (⟪e, y 2 - y 3⟫ - ⟪e, p⟫) = m * (⟪e, y 1 - y 3⟫ - ⟪e, p⟫) - (b * f - d * m) * ⟪e, e⟫ := by
      linear_combination f * eC' - m * eB' - ⟪e, p⟫ * u
    have h1 := mul_nonneg m0.le (sub_nonneg.2 hBP)
    have h2 := mul_pos L0 N0
    have : a * f * (⟪e, y 2 - y 3⟫ - ⟪e, p⟫) < 0 := by rw [k1]; linarith
    exact sub_neg.1 (neg_of_mul_neg_right this (mul_pos (by linarith) f0).le)
  have hBQ' : ⟪e, y 1 - y 3⟫ < ⟪e, g⟫ := hBP.trans_lt S'
  have ht' : ∀ X, ⟪X, y 3 - y 4⟫ = -⟪e, X - y 3⟫ - ⟪e, y 3⟫ := fun X => by
    rw [real_inner_comm, ← neg_sub, ← he, inner_neg_left, inner_sub_right]; ring
  have hE : ⟪e, y 4 - y 3⟫ = ⟪e, e⟫ := by rw [← he]
  -- the outline
  obtain ⟨σ, B⟩ : ∃ σ, PlaneThroughTwoEdges.Bip y σ 5 6 U V := AnglesOfABipyramid.bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  have inj := B.hx
  have val : ∀ {s : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal y s n → ∀ j l, j ∈ s → l ∈ s → ⟪n, y j - y 3⟫ = ⟪n, y l - y 3⟫ := fun h j l hj hl => by
    rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right]; exact on h j l hj hl
  have V3p : ⟪V 3, p⟫ < 0 := by rw [hp]; exact off W.b3 5 3 (by decide) (by decide)
  have V3e : ⟪V 3, e⟫ = 0 := by rw [he]; exact on W.b3 4 3 (by decide) (by decide)
  have U3g : ⟪U 3, g⟫ < 0 := by rw [hg]; exact off W.a3 6 3 (by decide) (by decide)
  have U3e : ⟪U 3, e⟫ = 0 := by rw [he]; exact on W.a3 4 3 (by decide) (by decide)
  have U2e : ⟪U 2, e⟫ < 0 := by rw [he]; exact off W.a2 4 3 (by decide) (by decide)
  have V4e : 0 < ⟪V 4, e⟫ := by rw [he]; exact off' W.b4 4 3 (by decide) (by decide)
  have U4e : 0 < ⟪U 4, e⟫ := by rw [he]; exact off' W.a4 4 3 (by decide) (by decide)
  have U1p : 0 < ⟪U 1, p⟫ := by rw [hp]; exact off' W.a1 5 3 (by decide) (by decide)
  have U1g : 0 < ⟪U 1, g⟫ := by
    have C1 : a * ⟪U 1, p⟫ = ⟪U 1, p⟫ - b * ⟪U 1, e⟫ + m * ⟪U 1, g⟫ := by
      have := congrArg (⟪U 1, ·⟫) eC
      have e2 : ⟪U 1, y 2 - y 3⟫ = ⟪U 1, p⟫ := by rw [hp]; exact val W.a1 2 5 (by decide) (by decide)
      simp only [real_inner_smul_right] at this
      rwa [e2, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at this
    rw [ue] at C1
    exact pos_of_mul_pos_right (a := m) (by linarith [mul_pos (sub_pos.2 a1) U1p]) m0.le
  have D : det3 p e g ≠ 0 := Δ
  -- the determinants of the five edges
  have vB : y 1 - y 3 = i • p + (-d) • e + f • g := by rw [eB]; module
  have vC : y 2 - y 3 = (1 / a) • p + (-(b / a)) • e + (m / a) • g := by
    have a0 : a ≠ 0 := by linarith
    refine smul_right_injective ℝ³ a0 ?_
    change a • (y 2 - y 3) = a • _
    rw [eC]; match_scalars <;> field_simp
  have vD : y 3 - y 3 = (0 : ℝ) • p + (0 : ℝ) • e + (0 : ℝ) • g := by simp
  have vE : y 4 - y 3 = (0 : ℝ) • p + (1 : ℝ) • e + (0 : ℝ) • g := by rw [← he]; simp
  have vP : y 5 - y 3 = (1 : ℝ) • p + (0 : ℝ) • e + (0 : ℝ) • g := by rw [← hp]; simp
  have vQ : y 6 - y 3 = (0 : ℝ) • p + (0 : ℝ) • e + (1 : ℝ) • g := by rw [← hg]; simp
  have vA : y 0 - y 3 = J • p + c • e + k • g := eA
  have det : ∀ {X Y Z W : ℝ³} {x1 x2 x3 y1 y2 y3 z1 z2 z3 w1 w2 w3 : ℝ}, X - y 3 = x1 • p + x2 • e + x3 • g → Y - y 3 = y1 • p + y2 • e + y3 • g →
      Z - y 3 = z1 • p + z2 • e + z3 • g → W - y 3 = w1 • p + w2 • e + w3 • g →
      det3 (Y - X) (Z - X) (W - X) = det3 p e g * ((y1 - x1) * ((z2 - x2) * (w3 - x3) - (z3 - x3) * (w2 - x2)) -
        (y2 - x2) * ((z1 - x1) * (w3 - x3) - (z3 - x3) * (w1 - x1)) + (y3 - x3) * ((z1 - x1) * (w2 - x2) - (z2 - x2) * (w1 - x1))) := by
    intro X Y Z W x1 x2 x3 y1' y2' y3' z1 z2 z3 w1 w2 w3 hX hY hZ hW
    have s : ∀ {Y : ℝ³} {y1' y2' y3' : ℝ}, Y - y 3 = y1' • p + y2' • e + y3' • g → Y - X = (y1' - x1) • p + (y2' - x2) • e + (y3' - x3) • g :=
      fun {Y y1' y2' y3'} h => by rw [← sub_sub_sub_cancel_right Y X (y 3), h, hX]; module
    rw [s hY, s hZ, s hW, det_comb]
  have neg : ∀ {X : ℝ}, X < 0 → det3 p e g * X * (det3 p e g) < 0 := fun {X} h => by
    have := mul_neg_of_neg_of_pos h (mul_self_pos.2 D)
    linarith
  -- every edge `w` with its two faces has the orientation of `p`, `e`, `g`
  have orient : ∀ {F G w b' c' : ℝ³} {κ : ℝ}, det3 F G w * det3 w b' c' < 0 → det3 w b' c' = det3 p e g * κ → κ < 0 → 0 < det3 F G w * det3 p e g := by
    intro F G w b' c' κ h e1 hκ
    rw [e1] at h
    by_contra! n
    linarith [mul_nonneg_of_nonpos_of_nonpos n hκ.le]
  have ne : ∀ j l : Fin 7, j ≠ l → y j - y l ≠ 0 := fun j l h => sub_ne_zero.2 (inj.ne h)
  have o0 : 0 < det3 (V 1) (V 0) (y 6 - y 1) * det3 p e g := by
    have h := det_edge (F := V 1) (G := V 0) (w := y 6 - y 1) (b := y 2 - y 1) (c := y 0 - y 1) (on W.b1 6 1 (by decide) (by decide))
      (on W.b0 6 1 (by decide) (by decide)) (on W.b1 2 1 (by decide) (by decide)) (on W.b0 0 1 (by decide) (by decide))
      (off W.b1 0 1 (by decide) (by decide)) (off W.b0 2 1 (by decide) (by decide)) (ne 6 1 (by decide))
    have h2 := plucker (V 1) (y 6 - y 1) (y 2 - y 1) (y 0 - y 1) (y 3 - y 1)
    rw [on W.b1 6 1 (by decide) (by decide), on W.b1 2 1 (by decide) (by decide)] at h2
    have nA : ⟪V 1, y 0 - y 1⟫ < 0 := off W.b1 0 1 (by decide) (by decide)
    have nD : ⟪V 1, y 3 - y 1⟫ < 0 := off W.b1 3 1 (by decide) (by decide)
    have kD : det3 (y 6 - y 1) (y 2 - y 1) (y 3 - y 1) = det3 p e g * ((d - i * b) / a) := by
      rw [det vB vQ vC vD]; ring
    have κD : (d - i * b) / a < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hD : det3 (y 6 - y 1) (y 2 - y 1) (y 3 - y 1) * det3 p e g < 0 := by rw [kD]; exact neg κD
    have hA : det3 (y 6 - y 1) (y 2 - y 1) (y 0 - y 1) * det3 p e g < 0 := by
      refine neg_of_mul_neg_right (a := -⟪V 1, y 3 - y 1⟫) ?_ (neg_pos.2 nD).le
      have e1 : -⟪V 1, y 3 - y 1⟫ * (det3 (y 6 - y 1) (y 2 - y 1) (y 0 - y 1) * det3 p e g) =
          -⟪V 1, y 0 - y 1⟫ * (det3 (y 6 - y 1) (y 2 - y 1) (y 3 - y 1) * det3 p e g) := by
        linear_combination (det3 p e g) * h2
      rw [e1]; exact mul_neg_of_pos_of_neg (neg_pos.2 nA) hD
    by_contra! n
    have s1 : 0 < det3 (V 1) (V 0) (y 6 - y 1) * det3 (y 6 - y 1) (y 2 - y 1) (y 0 - y 1) * (det3 p e g * det3 p e g) := by
      have := mul_nonneg_of_nonpos_of_nonpos n hA.le
      rcases this.lt_or_eq with q | q
      · linarith
      · exfalso
        rcases mul_eq_zero.1 q.symm with q | q
        · rcases mul_eq_zero.1 q with q | q
          · rw [q, zero_mul] at h; exact lt_irrefl _ h
          · exact D q
        · exact hA.ne q
    linarith [mul_neg_of_neg_of_pos h (mul_self_pos.2 D)]
  have o1 : 0 < det3 (V 3) (V 4) (y 4 - y 6) * det3 p e g := by
    refine orient (κ := -J) (det_edge (b := y 3 - y 6) (c := y 0 - y 6) (on W.b3 4 6 (by decide) (by decide)) (on W.b4 4 6 (by decide) (by decide))
      (on W.b3 3 6 (by decide) (by decide)) (on W.b4 0 6 (by decide) (by decide)) (off W.b3 0 6 (by decide) (by decide))
      (off W.b4 3 6 (by decide) (by decide)) (ne 4 6 (by decide))) ?_ (neg_neg_of_pos J0)
    rw [det vQ vE vD vA]; ring
  have o2 : 0 < det3 (U 3) (U 4) (y 5 - y 4) * det3 p e g := by
    refine orient (κ := -k) (det_edge (b := y 3 - y 4) (c := y 0 - y 4) (on W.a3 5 4 (by decide) (by decide)) (on W.a4 5 4 (by decide) (by decide))
      (on W.a3 3 4 (by decide) (by decide)) (on W.a4 0 4 (by decide) (by decide)) (off W.a3 0 4 (by decide) (by decide))
      (off W.a4 3 4 (by decide) (by decide)) (ne 5 4 (by decide))) ?_ (neg_neg_of_pos k0)
    rw [det vE vP vD vA]; ring
  have o3 : 0 < det3 (U 2) (U 1) (y 2 - y 5) * det3 p e g := by
    refine orient (κ := -((b * f - d * m) / a)) (det_edge (b := y 3 - y 5) (c := y 1 - y 5) (on W.a2 2 5 (by decide) (by decide))
      (on W.a1 2 5 (by decide) (by decide)) (on W.a2 3 5 (by decide) (by decide)) (on W.a1 1 5 (by decide) (by decide))
      (off W.a2 1 5 (by decide) (by decide)) (off W.a1 3 5 (by decide) (by decide)) (ne 2 5 (by decide))) ?_
      (neg_neg_of_pos (div_pos L0 (by linarith)))
    rw [det vP vC vD vB]; ring
  have o4 : 0 < det3 (V 1) (U 1) (y 1 - y 2) * det3 p e g := by
    refine orient (κ := (b * (1 - i - f) - d * (a - 1 - m)) / a) (det_edge (b := y 6 - y 2) (c := y 5 - y 2) (on W.b1 1 2 (by decide) (by decide))
      (on W.a1 1 2 (by decide) (by decide)) (on W.b1 6 2 (by decide) (by decide)) (on W.a1 5 2 (by decide) (by decide))
      (off W.b1 5 2 (by decide) (by decide)) (off W.a1 6 2 (by decide) (by decide)) (ne 1 2 (by decide))) ?_ (div_neg_of_neg_of_pos ?_ (by linarith))
    · have a0 : a ≠ 0 := by linarith
      rw [det vC vB vQ vP]; field_simp; ring
    · have : f * ((b * (1 - i - f) - d * (a - 1 - m))) = -((i + f - 1) * (b * f - d * m)) := by linear_combination (-d) * u
      have h := mul_pos (show 0 < i + f - 1 by linarith) L0
      exact neg_of_mul_neg_right (a := f) (by linarith) f0.le
  -- the outline, in one of the two directions
  have u0' : y 3 - y 4 ≠ 0 := ne 3 4 (by decide)
  have eu : y 3 - y 4 = -e := by rw [he, neg_sub]
  have F0 : 0 < ⟪V 1, y 3 - y 4⟫ := by rw [eu, inner_neg_right]; exact neg_pos.2 ve
  have F1 : ⟪V 3, y 3 - y 4⟫ = 0 ∧ 0 < ⟪V 3, -(p + g)⟫ := by
    have V3g : ⟪V 3, g⟫ = 0 := by rw [hg]; exact on W.b3 6 3 (by decide) (by decide)
    rw [eu, inner_neg_right, inner_neg_right, inner_add_right, V3e, V3g]; exact ⟨neg_zero, by linarith⟩
  have F2 : ⟪U 3, y 3 - y 4⟫ = 0 ∧ 0 < ⟪U 3, -(p + g)⟫ := by
    have U3p : ⟪U 3, p⟫ = 0 := by rw [hp]; exact on W.a3 5 3 (by decide) (by decide)
    rw [eu, inner_neg_right, inner_neg_right, inner_add_right, U3e, U3p]; exact ⟨neg_zero, by linarith⟩
  have F3 : 0 < ⟪U 2, y 3 - y 4⟫ := by rw [eu, inner_neg_right]; exact neg_pos.2 U2e
  have G0 : ⟪V 0, y 3 - y 4⟫ < 0 := by rw [eu, inner_neg_right]; exact neg_neg_of_pos v0
  have G1 : ⟪V 4, y 3 - y 4⟫ < 0 := by rw [eu, inner_neg_right]; exact neg_neg_of_pos V4e
  have G2 : ⟪U 4, y 3 - y 4⟫ < 0 := by rw [eu, inner_neg_right]; exact neg_neg_of_pos U4e
  have G3 : ⟪U 1, y 3 - y 4⟫ = 0 ∧ ⟪U 1, -(p + g)⟫ < 0 := by
    rw [eu, inner_neg_right, inner_neg_right, inner_add_right, ue]; exact ⟨neg_zero, by linarith⟩
  have H0 := hull (y := y) W.b1 W.b0 1 6 (by decide) (by decide) (by decide)
  have H1 := hull (y := y) W.b3 W.b4 6 4 (by decide) (by decide) (by decide)
  have H2 := hull (y := y) W.a3 W.a4 4 5 (by decide) (by decide) (by decide)
  have H3 := hull (y := y) W.a2 W.a1 5 2 (by decide) (by decide) (by decide)
  have H4 := hull (y := y) W.b1 W.a1 2 1 (by decide) (by decide) (by decide)
  have J0' := hull (y := y) W.b1 W.b0 6 1 (by decide) (by decide) (by decide)
  have J1' := hull (y := y) W.b3 W.b4 4 6 (by decide) (by decide) (by decide)
  have J2 := hull (y := y) W.a3 W.a4 5 4 (by decide) (by decide) (by decide)
  have J3 := hull (y := y) W.a2 W.a1 2 5 (by decide) (by decide) (by decide)
  have J4 := hull (y := y) W.b1 W.a1 1 2 (by decide) (by decide) (by decide)
  have mem : ∀ j, y j ∈ univ.image y := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hCB : ⟪y 1, y 3 - y 4⟫ = -⟪e, y 1 - y 3⟫ - ⟪e, y 3⟫ := ht' _
  have hQ : ⟪y 6, y 3 - y 4⟫ = -⟪e, g⟫ - ⟪e, y 3⟫ := by rw [ht', ← hg]
  have hEv : ⟪y 4, y 3 - y 4⟫ = -⟪e, e⟫ - ⟪e, y 3⟫ := by rw [ht', hE]
  have hP : ⟪y 5, y 3 - y 4⟫ = -⟪e, p⟫ - ⟪e, y 3⟫ := by rw [ht', ← hp]
  have hCv : ⟪y 2, y 3 - y 4⟫ = -⟪e, y 2 - y 3⟫ - ⟪e, y 3⟫ := ht' _
  have flip : ∀ {F G w : ℝ³}, det3 F G w * det3 p e g > 0 → det3 p e g < 0 → 0 < det3 F G (-w) := fun {F G w} h n => by
    have e1 : det3 F G (-w) = -det3 F G w := by simp only [det3, PiLp.neg_apply]; ring
    rw [e1]; exact neg_pos.2 (neg_of_mul_pos_left h n.le)
  apply hL
  rcases D.lt_or_gt with n | n
  · refine unimodalOutlineNextToAViewIsLocallyRupert _ (y 3 - y 4) (-(p + g)) 5 ![y 2, y 5, y 4, y 6, y 1] ![U 2, U 3, V 3, V 1, V 1] ![U 1, U 4, V 4, V 0, U 1]
      u0' (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    · have h : Function.Injective (y ∘ ![2, 5, 4, 6, 1]) := inj.comp (by decide)
      have r : (![y 2, y 5, y 4, y 6, y 1] : ZMod 5 → ℝ³) = y ∘ ![2, 5, 4, 6, 1] := by funext j; fin_cases j <;> rfl
      rw [r]; exact h
    · intro j; fin_cases j
      · exact ⟨mem 2, on W.a2 5 2 (by decide) (by decide), on W.a1 5 2 (by decide) (by decide), (by have := flip o3 n; rwa [neg_sub] at this)⟩
      · exact ⟨mem 5, on W.a3 4 5 (by decide) (by decide), on W.a4 4 5 (by decide) (by decide), (by have := flip o2 n; rwa [neg_sub] at this)⟩
      · exact ⟨mem 4, on W.b3 6 4 (by decide) (by decide), on W.b4 6 4 (by decide) (by decide), (by have := flip o1 n; rwa [neg_sub] at this)⟩
      · exact ⟨mem 6, on W.b1 1 6 (by decide) (by decide), on W.b0 1 6 (by decide) (by decide), (by have := flip o0 n; rwa [neg_sub] at this)⟩
      · exact ⟨mem 1, on W.b1 2 1 (by decide) (by decide), on W.a1 2 1 (by decide) (by decide), (by have := flip o4 n; rwa [neg_sub] at this)⟩
    · intro j; fin_cases j
      exacts [J3, J2, J1', J0', J4]
    · intro j; fin_cases j
      exacts [.inl F3, .inr F2, .inr F1, .inl F0, .inl F0]
    · intro j; fin_cases j
      exacts [.inr G3, .inl G2, .inl G1, .inl G0, .inr G3]
    · intro j l h1 h2 h3 h4 h5 h6 h7
      have peak : ∀ j : Fin 5, ⟪![y 2, y 5, y 4, y 6, y 1] (j - 1), y 3 - y 4⟫ ≤ ⟪![y 2, y 5, y 4, y 6, y 1] j, y 3 - y 4⟫ → ⟪![y 2, y 5, y 4, y 6, y 1] (j + 1), y 3 - y 4⟫ ≤ ⟪![y 2, y 5, y 4, y 6, y 1] j, y 3 - y 4⟫ → j = 0 ∨ j = 4 := by
        intro j k1 k2
        fin_cases j
        · exact .inl rfl
        · change ⟪y 2, y 3 - y 4⟫ ≤ ⟪y 5, y 3 - y 4⟫ at k1
          linarith
        · change ⟪y 5, y 3 - y 4⟫ ≤ ⟪y 4, y 3 - y 4⟫ at k1
          linarith
        · change ⟪y 1, y 3 - y 4⟫ ≤ ⟪y 6, y 3 - y 4⟫ at k2
          linarith
        · exact .inr rfl
      rcases peak j h4 h5 with rfl | rfl <;> rcases peak l h6 h7 with rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl
  · refine unimodalOutlineNextToAViewIsLocallyRupert _ (y 3 - y 4) (-(p + g)) 5 ![y 1, y 6, y 4, y 5, y 2] ![V 1, V 3, U 3, U 2, V 1] ![V 0, V 4, U 4, U 1, U 1]
      u0' (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    · have h : Function.Injective (y ∘ ![1, 6, 4, 5, 2]) := inj.comp (by decide)
      have r : (![y 1, y 6, y 4, y 5, y 2] : ZMod 5 → ℝ³) = y ∘ ![1, 6, 4, 5, 2] := by funext j; fin_cases j <;> rfl
      rw [r]; exact h
    · intro j; fin_cases j
      · exact ⟨mem 1, on W.b1 6 1 (by decide) (by decide), on W.b0 6 1 (by decide) (by decide), (pos_of_mul_pos_left o0 n.le)⟩
      · exact ⟨mem 6, on W.b3 4 6 (by decide) (by decide), on W.b4 4 6 (by decide) (by decide), (pos_of_mul_pos_left o1 n.le)⟩
      · exact ⟨mem 4, on W.a3 5 4 (by decide) (by decide), on W.a4 5 4 (by decide) (by decide), (pos_of_mul_pos_left o2 n.le)⟩
      · exact ⟨mem 5, on W.a2 2 5 (by decide) (by decide), on W.a1 2 5 (by decide) (by decide), (pos_of_mul_pos_left o3 n.le)⟩
      · exact ⟨mem 2, on W.b1 1 2 (by decide) (by decide), on W.a1 1 2 (by decide) (by decide), (pos_of_mul_pos_left o4 n.le)⟩
    · intro j; fin_cases j
      exacts [H0, H1, H2, H3, H4]
    · intro j; fin_cases j
      exacts [.inl F0, .inr F1, .inr F2, .inl F3, .inl F0]
    · intro j; fin_cases j
      exacts [.inl G0, .inl G1, .inl G2, .inr G3, .inr G3]
    · intro j l h1 h2 h3 h4 h5 h6 h7
      have peak : ∀ j : Fin 5, ⟪![y 1, y 6, y 4, y 5, y 2] (j - 1), y 3 - y 4⟫ ≤ ⟪![y 1, y 6, y 4, y 5, y 2] j, y 3 - y 4⟫ → ⟪![y 1, y 6, y 4, y 5, y 2] (j + 1), y 3 - y 4⟫ ≤ ⟪![y 1, y 6, y 4, y 5, y 2] j, y 3 - y 4⟫ → j = 0 ∨ j = 4 := by
        intro j k1 k2
        fin_cases j
        · exact .inl rfl
        · change ⟪y 1, y 3 - y 4⟫ ≤ ⟪y 6, y 3 - y 4⟫ at k1
          linarith
        · change ⟪y 5, y 3 - y 4⟫ ≤ ⟪y 4, y 3 - y 4⟫ at k2
          linarith
        · change ⟪y 2, y 3 - y 4⟫ ≤ ⟪y 5, y 3 - y 4⟫ at k2
          linarith
        · exact .inr rfl
      rcases peak j h4 h5 with rfl | rfl <;> rcases peak l h6 h7 with rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl

/-- **The tie.** The face `125` is parallel to the side `34`. -/
private theorem parallel_side (W : Ring y U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1) (a1 : 1 < a)
    (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (u : f * (a - 1) = m * (1 - i)) (ue : ⟪U 1, y 4 - y 3⟫ = 0)
    (ve : ⟪V 1, y 4 - y 3⟫ ≤ 0) (u0 : 0 < ⟪U 0, y 4 - y 3⟫) (v0 : 0 < ⟪V 0, y 4 - y 3⟫) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun j => A (y j)) := by
  have val : ∀ (n : ℝ³) (j l : Fin 7), ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n, A (y j) - A (y l)⟫ = ⟪n, y j - y l⟫ := fun n j l => by
    rw [← map_sub, adjoint_inner]
  rcases ve.lt_or_eq with ve | ve
  · exact parallel_one (W.map A) Lb a1 wide bal u (by rwa [val]) (by rwa [val]) (by rwa [val]) (by rwa [val])
  -- both faces at the side `12` are parallel to the side `34`
  obtain ⟨-, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have d0 := W.d0
  have s : ∀ n : ℝ³, ⟪n, y 3 - y 4⟫ = -⟪n, y 4 - y 3⟫ := fun n => by rw [← neg_sub, inner_neg_right]
  have t1 : (i + f - d - 1) / (i + f - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have t0 : 0 < (i + f - d - 1) / (i + f - 1) := div_pos (by linarith) (by linarith)
  have eM : y 1 - (y 4 + ((i + f - d - 1) / (i + f - 1)) • (y 3 - y 4)) =
      i • (y 5 - (y 4 + ((i + f - d - 1) / (i + f - 1)) • (y 3 - y 4))) +
        f • (y 6 - (y 4 + ((i + f - d - 1) / (i + f - 1)) • (y 3 - y 4))) := by
    have L1 : i + f - 1 ≠ 0 := by linarith
    have s : ∀ (X : ℝ³) (t : ℝ), X - (y 4 + t • (y 3 - y 4)) = (X - y 3) - (1 - t) • (y 4 - y 3) := fun X t => by module
    rw [s, s, s, W.hB]
    match_scalars <;> field_simp <;> ring
  have h := bipyramidWithTwoParallelRingSidesIsLocallyRupert (fun j => y (ς j)) (fun j => U (j + 1)) (fun j => V (j + 1))
    ((i + f - d - 1) / (i + f - 1)) i f (rename W.a1 ς (by decide)) (rename W.a2 ς (by decide)) (rename W.a3 ς (by decide))
    (rename W.a4 ς (by decide)) (rename W.a0 ς (by decide)) (rename W.b1 ς (by decide)) (rename W.b2 ς (by decide))
    (rename W.b3 ς (by decide)) (rename W.b4 ς (by decide)) (rename W.b0 ς (by decide))
    (by change ⟪U 1, y 3 - y 4⟫ = 0; rw [s, ue, neg_zero]) (by change ⟪V 1, y 3 - y 4⟫ = 0; rw [s, ve, neg_zero])
    (by change ⟪U 0, y 3 - y 4⟫ < 0; rw [s]; exact neg_neg_of_pos u0) (by change ⟪V 0, y 3 - y 4⟫ < 0; rw [s]; exact neg_neg_of_pos v0)
    t0 t1 eM A
  have img : (univ.image fun j => A (y (ς j))) = univ.image fun j => A (y j) := by
    have h : univ.image ς = univ := by decide
    rw [show (fun j => A (y (ς j))) = (fun j => A (y j)) ∘ ς from rfl, ← Finset.image_image, h]
  rwa [img] at h

/-! ### The numbers -/

/-- The numbering with the label at `3`. -/
def σ : Fin 7 → Fin 7 := ![3, 4, 0, 1, 2, 6, 5]

/-- The label at `3` of the solid numbered by `σ`, with the facts about its outlines: `2` has one, `4` and `0` do not. -/
structure Frame (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ) : Prop where
  ring : Ring (fun j => x (σ j)) ![V 3, V 4, V 0, V 1, V 2] ![U 3, U 4, U 0, U 1, U 2] a b m i d f J c k
  label : Label a b m i d f J c k H s0 s1
  at2 : ∃ w, Cen (fun j => x (σ j)) 1 3 5 6 w
  at4 : ¬ ∃ w, Cen (fun j => x (σ j)) 3 0 5 6 w
  at0 : ¬ ∃ w, Cen (fun j => x (σ j)) 4 1 5 6 w

/-- The case `Sel` is locally Rupert, or has the nine numbers of `Label`. -/
theorem numbers (h : Hyp x U V) (P : Order x U V) (S : Sel x U V) : Loc x ∨ ∃ a b m i d f J c k H s0 s1, Frame x U V a b m i d f J c k H s0 s1 := by
  obtain ⟨S1, S2, S3, r, r0, L1, L2, L3, L4⟩ := S
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = fun j => x (σ j) := ⟨_, rfl⟩
  have F := h.F
  -- the faces in the new numbering
  have a0 : IsOuterNormal y {0, 1, 5} (V 3) := hy ▸ rename F.b3 σ (by decide)
  have a1 : IsOuterNormal y {1, 2, 5} (V 4) := hy ▸ rename F.b4 σ (by decide)
  have a2 : IsOuterNormal y {2, 3, 5} (V 0) := hy ▸ rename F.b0 σ (by decide)
  have a3 : IsOuterNormal y {3, 4, 5} (V 1) := hy ▸ rename F.b1 σ (by decide)
  have a4 : IsOuterNormal y {0, 4, 5} (V 2) := hy ▸ rename F.b2 σ (by decide)
  have b0 : IsOuterNormal y {0, 1, 6} (U 3) := hy ▸ rename F.a3 σ (by decide)
  have b1 : IsOuterNormal y {1, 2, 6} (U 4) := hy ▸ rename F.a4 σ (by decide)
  have b2 : IsOuterNormal y {2, 3, 6} (U 0) := hy ▸ rename F.a0 σ (by decide)
  have b3 : IsOuterNormal y {3, 4, 6} (U 1) := hy ▸ rename F.a1 σ (by decide)
  have b4 : IsOuterNormal y {0, 4, 6} (U 2) := hy ▸ rename F.a2 σ (by decide)
  have y0 : y 0 = x 3 := by rw [hy]; rfl
  have y1 : y 1 = x 4 := by rw [hy]; rfl
  have y2 : y 2 = x 0 := by rw [hy]; rfl
  have y3 : y 3 = x 1 := by rw [hy]; rfl
  have y4 : y 4 = x 2 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  obtain ⟨p, hp⟩ : ∃ p, p = y 5 - y 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = y 4 - y 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = y 6 - y 3 := ⟨_, rfl⟩
  have xp : x 6 - x 1 = p := by rw [hp, y5, y3]
  have xe : x 2 - x 1 = e := by rw [he, y4, y3]
  have xg : x 5 - x 1 = g := by rw [hg, y6, y3]
  -- the orientations
  obtain ⟨cp, cq, cr, cs, ct, cl, ci, cj, ck, ca, cb, cc, cd, ce, ca', cb', cc', cd', ce', C⟩ := chart h.G h.t h.q h.s
  have N := C.N
  have D : det3 p e g ≠ 0 := by
    have o := h.G.o2
    have e1 : br (x 5) (x 6) (x 1) (x 2 - x 6) = -det3 p e g := by
      rw [← xp, ← xe, ← xg]; simp only [br, det3, PiLp.sub_apply]; ring
    intro n; rw [e1, n, neg_zero] at o; exact lt_irrefl _ o
  -- the coordinates of `2`, `0`, `1`
  obtain ⟨c1, c2, c3, eC⟩ := span3 D (y 2 - y 3)
  obtain ⟨J, c, k, eA⟩ := span3 D (y 0 - y 3)
  obtain ⟨i, d', f, eB⟩ := span3 D (y 1 - y 3)
  obtain ⟨d, rfl⟩ : ∃ d, d' = -d := ⟨-d', by ring⟩
  have Br : ∀ X Y : ℝ³, ∀ x1 x2 x3 z1 z2 z3 : ℝ, X - x 1 = x1 • p + x2 • e + x3 • g → Y - x 1 = z1 • p + z2 • e + z3 • g →
      br (x 5) (x 6) X (Y - x 6) = -det3 p e g * -((-1) * (x2 * z3 - x3 * z2) - 0 * ((x1 - 1) * z3 - x3 * (z1 - 1)) + 1 * ((x1 - 1) * z2 - x2 * (z1 - 1))) := by
    intro X Y x1 x2 x3 z1 z2 z3 hX hY
    have e1 : x 5 - x 6 = (-1 : ℝ) • p + (0 : ℝ) • e + (1 : ℝ) • g := by rw [← xp, ← xg]; module
    have e2 : X - x 6 = (x1 - 1) • p + x2 • e + x3 • g := by
      rw [← sub_sub_sub_cancel_right X (x 6) (x 1), hX, xp]; module
    have e3 : Y - x 6 = (z1 - 1) • p + z2 • e + z3 • g := by
      rw [← sub_sub_sub_cancel_right Y (x 6) (x 1), hY, xp]; module
    rw [br, e1, e2, e3, det_comb]; ring
  have xC : x 0 - x 1 = c1 • p + c2 • e + c3 • g := by rw [← eC, y2, y3]
  have xA : x 3 - x 1 = J • p + c • e + k • g := by rw [← eA, y0, y3]
  have xB : x 4 - x 1 = i • p + (-d) • e + f • g := by rw [← eB, y1, y3]
  have xD : x 1 - x 1 = (0 : ℝ) • p + (0 : ℝ) • e + (0 : ℝ) • g := by simp
  have xE : x 2 - x 1 = (0 : ℝ) • p + (1 : ℝ) • e + (0 : ℝ) • g := by rw [xe]; simp
  -- `det3 p e g` is negative
  have Dn : det3 p e g < 0 := by
    have o := h.G.o2
    rw [Br _ _ _ _ _ _ _ _ xD xE] at o
    linarith
  have sg : ∀ {X : ℝ}, 0 < -det3 p e g * X → 0 < X := fun h => pos_of_mul_pos_right h (by linarith)
  have d0 : 0 < d := by
    have o := h.q
    rw [Br _ _ _ _ _ _ _ _ xB xD] at o
    have := sg o; linarith
  have δ0 : d + 1 < i + f := by
    have o := h.s
    rw [Br _ _ _ _ _ _ _ _ xE xB] at o
    have := sg o; linarith
  have c0 : 0 < c := by
    have o : 0 < br (x 5) (x 6) (x 1) (x 3 - x 6) := by
      have e1 : br (x 5) (x 6) (x 1) (x 3 - x 6) = (ct * cq + cl * cp) * br (x 5) (x 6) (x 4) (x 0 - x 6) := by
        rw [C.h3, br_pt, br_anti (x 1) (x 4), br_anti (x 1) (x 0), C.h1, br_pt, br_pt, br_self, br_self, br_anti (x 0) (x 4)]; ring
      rw [e1]
      exact mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg N.t0 N.q0.le) (mul_pos N.l0 N.p0)) C.δ0
    rw [Br _ _ _ _ _ _ _ _ xD xA] at o
    have := sg o; linarith
  have wide : 0 ≤ -((-1) * (c2 * k - c3 * c) - 0 * ((c1 - 1) * k - c3 * (J - 1)) + 1 * ((c1 - 1) * c - c2 * (J - 1))) := by
    have o := h.t
    rw [Br _ _ _ _ _ _ _ _ xC xA] at o
    exact nonneg_of_mul_nonneg_right o (by linarith)
  -- the values of the faces
  have val : ∀ {s : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal y s n → ∀ j l, j ∈ s → l ∈ s → ⟪n, y j - y 3⟫ = ⟪n, y l - y 3⟫ := fun h j l hj hl => by
    rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right]; exact on h j l hj hl
  have ev : ∀ (n : ℝ³) {X : ℝ³} {z1 z2 z3 : ℝ}, X = z1 • p + z2 • e + z3 • g → ⟪n, X⟫ = z1 * ⟪n, p⟫ + z2 * ⟪n, e⟫ + z3 * ⟪n, g⟫ :=
    fun n X z1 z2 z3 h => by rw [h]; simp only [inner_add_right, real_inner_smul_right]
  have z : y 3 - y 3 = 0 := sub_self _
  -- `V 1`: the face `3 4 5`
  have V1p : ⟪V 1, p⟫ = 0 := by rw [hp]; exact on a3 5 3 (by decide) (by decide)
  have V1e : ⟪V 1, e⟫ = 0 := by rw [he]; exact on a3 4 3 (by decide) (by decide)
  have V1g : ⟪V 1, g⟫ < 0 := by rw [hg]; exact off a3 6 3 (by decide) (by decide)
  have V1C : ⟪V 1, y 2 - y 3⟫ < 0 := off a3 2 3 (by decide) (by decide)
  have V1A : ⟪V 1, y 0 - y 3⟫ < 0 := off a3 0 3 (by decide) (by decide)
  have V1B : ⟪V 1, y 1 - y 3⟫ < 0 := off a3 1 3 (by decide) (by decide)
  rw [ev _ eC, V1p, V1e, mul_zero, mul_zero, zero_add, zero_add] at V1C
  rw [ev _ eA, V1p, V1e, mul_zero, mul_zero, zero_add, zero_add] at V1A
  rw [ev _ eB, V1p, V1e, mul_zero, mul_zero, zero_add, zero_add] at V1B
  have c30 : 0 < c3 := pos_of_mul_neg_left V1C V1g.le
  have k0 : 0 < k := pos_of_mul_neg_left V1A V1g.le
  have f0 : 0 < f := pos_of_mul_neg_left V1B V1g.le
  -- `U 1`: the face `3 4 6`
  have U1p : ⟪U 1, p⟫ < 0 := by rw [hp]; exact off b3 5 3 (by decide) (by decide)
  have U1e : ⟪U 1, e⟫ = 0 := by rw [he]; exact on b3 4 3 (by decide) (by decide)
  have U1g : ⟪U 1, g⟫ = 0 := by rw [hg]; exact on b3 6 3 (by decide) (by decide)
  have U1C : ⟪U 1, y 2 - y 3⟫ < 0 := off b3 2 3 (by decide) (by decide)
  have U1A : ⟪U 1, y 0 - y 3⟫ < 0 := off b3 0 3 (by decide) (by decide)
  have U1B : ⟪U 1, y 1 - y 3⟫ < 0 := off b3 1 3 (by decide) (by decide)
  rw [ev _ eC, U1e, U1g, mul_zero, mul_zero, add_zero, add_zero] at U1C
  rw [ev _ eA, U1e, U1g, mul_zero, mul_zero, add_zero, add_zero] at U1A
  rw [ev _ eB, U1e, U1g, mul_zero, mul_zero, add_zero, add_zero] at U1B
  have c10 : 0 < c1 := pos_of_mul_neg_left U1C U1p.le
  have J0 : 0 < J := pos_of_mul_neg_left U1A U1p.le
  have i0 : 0 < i := pos_of_mul_neg_left U1B U1p.le
  have c11 : c1 < 1 := by
    have e1 : x 6 - x 0 = p - (y 2 - y 3) := by rw [← xp, y2, y3, sub_sub_sub_cancel_right]
    rw [e1, inner_sub_right, ev _ eC, U1e, U1g, mul_zero, mul_zero, add_zero, add_zero] at S1
    by_contra! n
    linarith [mul_nonneg (sub_nonneg.2 n) (neg_pos.2 U1p).le]
  -- the numbers `a`, `b`, `m`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / c1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -c2 / c1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = c3 / c1 := ⟨_, rfl⟩
  have ac : a * c1 = 1 := by rw [ha]; field_simp
  have bc : c2 = -b * c1 := by rw [hb]; field_simp
  have mc : c3 = m * c1 := by rw [hm]; field_simp
  have a10 : 1 < a := by rw [ha]; exact (one_lt_div c10).2 c11
  have m0 : 0 < m := hm ▸ div_pos c30 c10
  have eP : p = a • (y 2 - y 3) + b • e - m • g := by
    rw [eC, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ac, show a * c2 = -b by rw [bc]; linear_combination (-b) * ac,
      show a * c3 = m by rw [mc]; linear_combination m * ac]
    module
  have evC : ∀ n : ℝ³, ⟪n, y 2 - y 3⟫ * a = ⟪n, p⟫ - b * ⟪n, e⟫ + m * ⟪n, g⟫ := fun n => by
    have := congrArg (⟪n, ·⟫) eP
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at this
    rw [inner_sub_right]
    linear_combination -this
  -- `U 0`: the face `2 3 6`
  have U0g : ⟪U 0, g⟫ = 0 := by rw [hg]; exact on b2 6 3 (by decide) (by decide)
  have U0C : ⟪U 0, y 2 - y 3⟫ = 0 := on b2 2 3 (by decide) (by decide)
  have U0e : ⟪U 0, e⟫ < 0 := by rw [he]; exact off b2 4 3 (by decide) (by decide)
  have U0p : ⟪U 0, p⟫ < 0 := by rw [hp]; exact off b2 5 3 (by decide) (by decide)
  have b00 : 0 < b := by
    have := evC (U 0)
    rw [U0C, U0g, zero_mul, mul_zero, add_zero] at this
    exact pos_of_mul_neg_left (show b * ⟪U 0, e⟫ < 0 by linarith) U0e.le
  -- `V 0`: the face `2 3 5`
  have V0p : ⟪V 0, p⟫ = 0 := by rw [hp]; exact on a2 5 3 (by decide) (by decide)
  have V0C : ⟪V 0, y 2 - y 3⟫ = 0 := on a2 2 3 (by decide) (by decide)
  have V0g : ⟪V 0, g⟫ < 0 := by rw [hg]; exact off a2 6 3 (by decide) (by decide)
  have V0e : b * ⟪V 0, e⟫ = m * ⟪V 0, g⟫ := by
    have := evC (V 0)
    rw [V0C, V0p, zero_mul] at this
    linarith
  have L0 : d * m < b * f := by
    have V0B : ⟪V 0, y 1 - y 3⟫ < 0 := off a2 1 3 (by decide) (by decide)
    rw [ev _ eB, V0p, mul_zero, zero_add] at V0B
    have e1 : (b * f - d * m) * ⟪V 0, g⟫ = b * (-d * ⟪V 0, e⟫ + f * ⟪V 0, g⟫) := by linear_combination d * V0e
    have : (b * f - d * m) * ⟪V 0, g⟫ < 0 := e1 ▸ mul_neg_of_pos_of_neg b00 V0B
    exact sub_pos.1 (pos_of_mul_neg_left this V0g.le)
  -- `V 3`, `V 4`, `U 3`, `U 4`, `V 2`
  obtain ⟨π, hπ⟩ : ∃ π, π = ⟪V 3, p⟫ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ⟪V 3, g⟫ := ⟨_, rfl⟩
  have π0 : 0 < π := by rw [hπ, hp]; exact off' a0 5 3 (by decide) (by decide)
  have V3A : ⟪V 3, y 0 - y 3⟫ = π := by rw [hπ, hp]; exact val a0 0 5 (by decide) (by decide)
  have V3B : ⟪V 3, y 1 - y 3⟫ = π := by rw [hπ, hp]; exact val a0 1 5 (by decide) (by decide)
  have V3e : ⟪V 3, e⟫ = r * γ := by
    have h1 : ⟪V 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ = 0 := L1
    rw [xg, xe, inner_sub_right, real_inner_smul_right, ← hγ] at h1
    linarith
  rw [ev _ eA, ← hπ, ← hγ, V3e] at V3A
  rw [ev _ eB, ← hπ, ← hγ, V3e] at V3B
  obtain ⟨π1, hπ1⟩ : ∃ t, t = ⟪V 4, p⟫ := ⟨_, rfl⟩
  obtain ⟨γ1, hγ1⟩ : ∃ t, t = ⟪V 4, g⟫ := ⟨_, rfl⟩
  obtain ⟨ue, hue⟩ : ∃ t, t = ⟪V 4, e⟫ := ⟨_, rfl⟩
  have π10 : 0 < π1 := by rw [hπ1, hp]; exact off' a1 5 3 (by decide) (by decide)
  have V4C : ⟪V 4, y 2 - y 3⟫ = π1 := by rw [hπ1, hp]; exact val a1 2 5 (by decide) (by decide)
  have V4B : ⟪V 4, y 1 - y 3⟫ = π1 := by rw [hπ1, hp]; exact val a1 1 5 (by decide) (by decide)
  have ue0 : 0 ≤ ue := by
    have e1 : x 1 - x 2 = -e := by rw [← xe, neg_sub]
    rw [e1, inner_neg_right, ← hue] at S2
    linarith
  have G1 : π1 * a = π1 - b * ue + m * γ1 := by rw [← V4C, evC, ← hπ1, ← hγ1, ← hue, V4C]
  have G2 : i * π1 - d * ue + f * γ1 = π1 := by
    have := V4B
    rw [ev _ eB, ← hπ1, ← hγ1, ← hue] at this
    linarith
  obtain ⟨ω, hω⟩ : ∃ t, t = ⟪U 3, g⟫ := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω, hg]; exact off' b0 6 3 (by decide) (by decide)
  have U3A : ⟪U 3, y 0 - y 3⟫ = ω := by rw [hω, hg]; exact val b0 0 6 (by decide) (by decide)
  have U3B : ⟪U 3, y 1 - y 3⟫ = ω := by rw [hω, hg]; exact val b0 1 6 (by decide) (by decide)
  obtain ⟨H, hH⟩ : ∃ H, ⟪U 3, p⟫ = H * ω := ⟨_, (div_mul_cancel₀ _ ω0.ne').symm⟩
  obtain ⟨s0, hs⟩ : ∃ s0, ⟪U 3, e⟫ = s0 * ω := ⟨_, (div_mul_cancel₀ _ ω0.ne').symm⟩
  have e1 : J * H + c * s0 + k = 1 := by
    rw [ev _ eA, hH, hs, ← hω] at U3A
    exact mul_right_cancel₀ ω0.ne' (by linear_combination U3A)
  have e2 : i * H - d * s0 + f = 1 := by
    rw [ev _ eB, hH, hs, ← hω] at U3B
    exact mul_right_cancel₀ ω0.ne' (by linear_combination U3B)
  have s01 : r < s0 := by
    have h1 : ⟪U 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ < 0 := L2
    rw [xg, xe, inner_sub_right, real_inner_smul_right, ← hω, hs] at h1
    exact lt_of_mul_lt_mul_right (by linarith) ω0.le
  obtain ⟨w, hw⟩ : ∃ t, t = ⟪U 4, g⟫ := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw, hg]; exact off' b1 6 3 (by decide) (by decide)
  have U4C : ⟪U 4, y 2 - y 3⟫ = w := by rw [hw, hg]; exact val b1 2 6 (by decide) (by decide)
  have U4B : ⟪U 4, y 1 - y 3⟫ = w := by rw [hw, hg]; exact val b1 1 6 (by decide) (by decide)
  obtain ⟨ve, hve⟩ : ∃ t, t = ⟪U 4, e⟫ := ⟨_, rfl⟩
  have veq : ve < r * w := by
    have h1 : 0 < ⟪U 4, r • (x 5 - x 1) - (x 2 - x 1)⟫ := L3
    rw [xg, xe, inner_sub_right, real_inner_smul_right, ← hw, ← hve] at h1
    linarith
  have mb : b * r < m := by
    have h1 : 0 < ⟪V 0, r • (x 5 - x 1) - (x 2 - x 1)⟫ := L4
    rw [xg, xe, inner_sub_right, real_inner_smul_right] at h1
    have h2 : 0 < b * (r * ⟪V 0, g⟫ - ⟪V 0, e⟫) := mul_pos b00 h1
    have h3 : (b * r - m) * ⟪V 0, g⟫ = b * (r * ⟪V 0, g⟫ - ⟪V 0, e⟫) := by linear_combination V0e
    exact sub_neg.1 (neg_of_mul_pos_left (h3 ▸ h2) V0g.le)
  have Jc : 1 ≤ J + c := by
    have π4A : ⟪V 2, y 0 - y 3⟫ = ⟪V 2, p⟫ := by rw [hp]; exact val a4 0 5 (by decide) (by decide)
    have π4E : ⟪V 2, e⟫ = ⟪V 2, p⟫ := by rw [hp, he]; exact val a4 4 5 (by decide) (by decide)
    have π40 : 0 < ⟪V 2, p⟫ := by rw [hp]; exact off' a4 5 3 (by decide) (by decide)
    rw [xg] at S3
    rw [ev _ eA, π4E] at π4A
    by_contra! n
    linarith [mul_pos (sub_pos.2 n) π40, mul_nonpos_of_nonneg_of_nonpos k0.le S3]
  -- `K`, `j` and `J`
  have γ10 : 0 < γ1 := by
    have h1 := mul_pos (sub_pos.2 a10) π10
    exact pos_of_mul_pos_right (a := m) (by linarith [mul_nonneg b00.le ue0]) m0.le
  have K0 : 0 < b * (1 - i) - d * (a - 1) := by
    have e3 : (b * (1 - i) - d * (a - 1)) * π1 = γ1 * (b * f - d * m) := by linear_combination (-b) * G2 - d * G1
    exact pos_of_mul_pos_left (b := π1) (e3 ▸ mul_pos γ10 (sub_pos.2 L0)) π10.le
  have i1 : i < 1 := by
    have h1 := mul_pos d0 (sub_pos.2 a10)
    have : 0 < b * (1 - i) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right this b00.le)
  have dr : d * r < f := by
    have h1 := mul_lt_mul_of_pos_left mb d0
    have : b * (d * r) < b * f := by linarith
    exact lt_of_mul_lt_mul_left this b00.le
  have γ0 : 0 < γ := by
    have e3 : (f - d * r) * γ = (1 - i) * π := by linear_combination V3B
    exact pos_of_mul_pos_right (e3 ▸ mul_pos (sub_pos.2 i1) π0) (sub_pos.2 dr).le
  have γπ : γ < π := by
    have h1 : ⟪V 3, y 6 - y 5⟫ < 0 := off a0 6 5 (by decide) (by decide)
    rw [← sub_sub_sub_cancel_right (y 6) (y 5) (y 3), inner_sub_right, ← hg, ← hp, ← hγ, ← hπ] at h1
    linarith
  have crk : 0 < c * r + k := add_pos (mul_pos c0 r0) k0
  have J1 : J < 1 := by
    have e3 : (1 - J) * π = (c * r + k) * γ := by linear_combination -V3A
    exact sub_pos.1 (pos_of_mul_pos_left (b := π) (e3 ▸ mul_pos crk γ0) π0.le)
  have H1 : H < 1 := by
    have h1 : ⟪U 3, y 5 - y 6⟫ < 0 := off b0 5 6 (by decide) (by decide)
    rw [← sub_sub_sub_cancel_right (y 5) (y 6) (y 3), inner_sub_right, ← hg, ← hp, ← hω, hH] at h1
    exact lt_of_mul_lt_mul_right (by linarith) ω0.le
  have s00 : s0 < 1 := by
    have h1 : ⟪U 3, y 4 - y 6⟫ < 0 := off b0 4 6 (by decide) (by decide)
    rw [← sub_sub_sub_cancel_right (y 4) (y 6) (y 3), inner_sub_right, ← hg, ← he, ← hω, hs] at h1
    exact lt_of_mul_lt_mul_right (by linarith) ω0.le
  obtain ⟨G, hG⟩ : ∃ G, γ = G * π := ⟨_, (div_mul_cancel₀ _ π0.ne').symm⟩
  have G0 : 0 < G := pos_of_mul_pos_left (hG ▸ γ0) π0.le
  have G1' : G < 1 := lt_of_mul_lt_mul_right (by linarith) π0.le
  have eqA : J + c * r * G + k * G = 1 := by
    rw [hG] at V3A
    exact mul_right_cancel₀ π0.ne' (by linear_combination V3A)
  have eqB : i - d * r * G + f * G = 1 := by
    rw [hG] at V3B
    exact mul_right_cancel₀ π0.ne' (by linear_combination V3B)
  have iJ : i < J := by
    have e3 : (J - i) * (1 - G * H) = G * (c + d) * (s0 - r) := by
      linear_combination eqA - eqB - G * e1 + G * e2
    have h1 : 0 < G * (c + d) * (s0 - r) := mul_pos (mul_pos G0 (add_pos c0 d0)) (sub_pos.2 s01)
    have h2 : G * H < 1 := by
      have := mul_lt_mul_of_pos_left H1 G0
      linarith
    exact sub_pos.1 (pos_of_mul_pos_left (e3 ▸ h1) (sub_pos.2 h2).le)
  have W : Ring y ![V 3, V 4, V 0, V 1, V 2] ![U 3, U 4, U 0, U 1, U 2] a b m i d f J c k :=
    { a0 := a0, a1 := a1, a2 := a2, a3 := a3, a4 := a4, b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4
      hm := by rw [← hp, ← he, ← hg]; exact eP
      hA := by rw [← hp, ← he, ← hg]; exact eA
      hB := by rw [← hp, ← he, ← hg, eB]; module
      c0 := c0, d0 := d0, iJ := iJ, J1 := J1 }
  have di := W.pos.2.2.2.2.2.1
  have v1 : 1 - f - i * (a - m) < (i * b - d) * r := by
    have C1 : w * a = ⟪U 4, p⟫ - b * ve + m * w := by rw [← U4C, evC, ← hw, ← hve, U4C]
    have B1 : i * ⟪U 4, p⟫ - d * ve + f * w = w := by
      have := U4B
      rw [ev _ eB, ← hw, ← hve] at this
      linarith
    have e3 : (1 - f - i * (a - m)) * w = (i * b - d) * ve := by linear_combination (-i) * C1 - B1
    refine lt_of_mul_lt_mul_right (a := w) ?_ w0.le
    rw [e3, mul_assoc]
    exact mul_lt_mul_of_pos_left veq (sub_pos.2 di)
  have es : r * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := by
    have h1 : ((1 - J) * (f - d * r) - (1 - i) * (c * r + k)) * G = 0 := by
      linear_combination (1 - J) * eqB - (1 - i) * eqA
    have := (mul_eq_zero.1 h1).resolve_right G0.ne'
    linear_combination -this
  have nb : m - b * r < a - 1 := by
    have wide' : b * (J + c + k - 1) ≤ c * (a - 1 - m + b) := by
      have e3 : -((-1) * (c2 * k - c3 * c) - 0 * ((c1 - 1) * k - c3 * (J - 1)) + 1 * ((c1 - 1) * c - c2 * (J - 1))) =
          c1 * (c * (a - 1 - m + b) - b * (J + c + k - 1)) := by
        rw [bc, mc]; linear_combination (-c) * ac
      rw [e3] at wide
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right wide c10)
    have h1 : 0 < J + k + c * r - 1 := by
      have e3 : J + k + c * r - 1 = (c * r + k) * (1 - G) := by linear_combination eqA
      rw [e3]; exact mul_pos crk (sub_pos.2 G1')
    have h2 := mul_pos b00 h1
    have : c * (m - b * r) < c * (a - 1) := by linarith
    exact lt_of_mul_lt_mul_left this c0.le
  have fim : i * m ≤ f := by
    have n : ∀ (z : ℝ³) (β : ℝ), ⟪z, x 5 - x 6⟫ = β → ⟪z, g⟫ - ⟪z, p⟫ = β := fun z β h => by
      rw [← inner_sub_right, ← xg, ← xp, sub_sub_sub_cancel_right]; exact h
    have U0n := n (U 0) 1 (by rw [h5, C.U0]; norm_num)
    have U1n := n (U 1) 1 (by rw [h5, C.U1]; ring)
    have V0n := n (V 0) (-1) (by rw [h5, C.V0]; norm_num)
    have V1n := n (V 1) (-1) (by rw [h5, C.V1]; ring)
    rw [U0g] at U0n
    rw [U1g] at U1n
    rw [V0p] at V0n
    rw [V1p] at V1n
    have U0p' : ⟪U 0, p⟫ = -1 := by linarith
    have U1p' : ⟪U 1, p⟫ = -1 := by linarith
    have V0g' : ⟪V 0, g⟫ = -1 := by linarith
    have V1g' : ⟪V 1, g⟫ = -1 := by linarith
    have U0e' : b * ⟪U 0, e⟫ = -1 := by
      have := evC (U 0)
      rw [U0C, U0g, U0p', zero_mul, mul_zero, add_zero] at this
      linarith
    have V0e' : b * ⟪V 0, e⟫ = -m := by rw [V0e, V0g']; ring
    unfold Order at P
    have s : ∀ z : ℝ³, ⟪z, x 4 - x 6⟫ = ⟪z, y 1 - y 3⟫ - ⟪z, p⟫ ∧ ⟪z, x 0 - x 6⟫ = ⟪z, y 2 - y 3⟫ - ⟪z, p⟫ := fun z => by
      constructor <;> rw [← inner_sub_right, ← xp] <;> congr 1
      · rw [y1, y3, sub_sub_sub_cancel_right]
      · rw [y2, y3, sub_sub_sub_cancel_right]
    rw [(s (U 0)).1, (s (V 1)).2, (s (V 0)).1, (s (U 1)).2, ev (U 0) eB, ev (V 1) eC, ev (V 0) eB, ev (U 1) eC,
      U0g, U0p', V1p, V1e, V1g', V0p, V0g', U1p', U1e, U1g, bc, mc] at P
    have k1 : b * ((1 - (i * -1 + -d * ⟪U 0, e⟫ + f * 0 - -1)) * -(c1 * 0 + -b * c1 * 0 + m * c1 * -1 - 0)) = (i * b - d) * (m * c1) := by
      linear_combination (d * m * c1) * U0e'
    have k2 : b * (-(i * 0 + -d * ⟪V 0, e⟫ + f * -1 - 0) * (1 - (c1 * -1 + -b * c1 * 0 + m * c1 * 0 - -1))) = (b * f - d * m) * c1 := by
      linear_combination (d * c1) * V0e'
    have h1 := mul_le_mul_of_nonneg_left P b00.le
    rw [k1, k2] at h1
    have : (i * m) * (b * c1) ≤ f * (b * c1) := by linarith
    exact le_of_mul_le_mul_right this (mul_pos b00 c10)
  have uu : f * (a - 1) ≤ m * (1 - i) := by
    have e3 : (m * (1 - i) - f * (a - 1)) * π1 = (b * f - d * m) * ue := by linear_combination (-f) * G1 - m * G2
    have h1 := mul_nonneg (sub_pos.2 L0).le ue0
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (e3 ▸ h1) π10)
  -- the outlines
  have back2 : ∀ {j l p' q' : Fin 7} {w : ℝ³}, Cen y j l p' q' w → Cen x (σ j) (σ l) (σ p') (σ q') w := fun {j l p' q' w} C => by
    rw [hy] at C
    exact back (σ := σ) (σ' := ![2, 3, 4, 0, 1, 6, 5]) (by decide) (by decide) C
  have at2 : ∃ w, Cen y 1 3 5 6 w := by
    obtain ⟨z, K⟩ := h.Z
    refine ⟨z, hy ▸ ?_⟩
    exact Cen.comp (σ := σ) (b := 1) (d := 3) (p := 5) (q := 6) (by decide) (F.cen0 K).swap
  have at4 : ¬ ∃ w, Cen y 3 0 5 6 w := fun ⟨w, C⟩ => h.nD ⟨w, (back2 C).swap⟩
  have at0 : ¬ ∃ w, Cen y 4 1 5 6 w := fun ⟨w, C⟩ => h.nE ⟨w, (back2 C).swap⟩
  -- the faces at `4` leave no view
  have Ec : m ≤ b * s0 := by
    by_contra! n
    have s0m : s0 < m / b := (lt_div_iff₀ b00).2 (by linarith)
    obtain ⟨s, s1, s2⟩ := exists_between (lt_min s00 s0m)
    obtain ⟨s2, s3⟩ := lt_min_iff.1 s2
    have rs : r < s := s01.trans s1
    have s0' : 0 < s := r0.trans rs
    have V4z : ue < s * γ1 := by
      have GG : γ1 * π < G * π1 * π := by
        have e3 : d * (r * G - ⟪V 4, e⟫ / π1) = f * (G - γ1 / π1) := by
          rw [← hue]; field_simp; linear_combination (-π1) * eqB + G2
        have e4 : m * (G - γ1 / π1) < b * (r * G - ue / π1) := by
          have h1 : (m - b * r) * G < a - 1 := (mul_lt_of_lt_one_right (sub_pos.2 mb) G1').trans nb
          have e5 : m * γ1 / π1 = a - 1 + b * ue / π1 := by field_simp; linear_combination -G1
          have e6 : m * (G - γ1 / π1) - b * (r * G - ue / π1) = (m - b * r) * G - m * γ1 / π1 + b * ue / π1 := by ring
          linarith
        rw [← hue] at e3
        have : 0 < G - γ1 / π1 := by
          have h1 := mul_lt_mul_of_pos_left e4 d0
          have e7 : d * (b * (r * G - ue / π1)) = b * f * (G - γ1 / π1) := by linear_combination b * e3
          have h2 : 0 < (b * f - d * m) * (G - γ1 / π1) := by linarith
          exact pos_of_mul_pos_right h2 (sub_pos.2 L0).le
        have h1 := (div_lt_iff₀ π10).1 (sub_pos.1 this)
        exact mul_lt_mul_of_pos_right h1 π0
      have GG : γ1 < G * π1 := lt_of_mul_lt_mul_right GG π0.le
      have ue1 : ue < r * γ1 := by
        have e3 : d * (r * γ1 - ue) = (1 - i) * (G * π1 - γ1) / G := by
          rw [eq_div_iff G0.ne']; linear_combination G * G2 - γ1 * eqB
        have h1 : 0 < (1 - i) * (G * π1 - γ1) / G := div_pos (mul_pos (sub_pos.2 i1) (sub_pos.2 GG)) G0
        exact sub_pos.1 (pos_of_mul_pos_right (e3 ▸ h1) d0.le)
      exact ue1.trans (mul_lt_mul_of_pos_right rs γ10)
    have U2p : ⟪U 2, e⟫ = ⟪U 2, g⟫ := by rw [he, hg]; exact val b4 4 6 (by decide) (by decide)
    have U2g : 0 < ⟪U 2, g⟫ := by rw [hg]; exact off' b4 6 3 (by decide) (by decide)
    have V2g : ⟪V 2, g⟫ ≤ 0 := xg ▸ S3
    have π40 : 0 < ⟪V 2, e⟫ := by rw [he]; exact off' a4 4 3 (by decide) (by decide)
    have val' : ∀ (z : ℝ³) (ε : ℝ), ⟪z, -e + s • g + ε • p⟫ = -⟪z, e⟫ + s * ⟪z, g⟫ + ε * ⟪z, p⟫ := fun z ε => by
      simp only [inner_add_right, inner_neg_right, real_inner_smul_right]
    have U0z : 0 < -⟪U 0, e⟫ + s * ⟪U 0, g⟫ := by rw [U0g, mul_zero, add_zero]; exact neg_pos.2 U0e
    have U2z : -⟪U 2, e⟫ + s * ⟪U 2, g⟫ < 0 := by
      rw [U2p]; linarith [mul_pos (sub_pos.2 s2) U2g]
    have U3z : 0 < -⟪U 3, e⟫ + s * ⟪U 3, g⟫ := by rw [hs, ← hω]; linarith [mul_pos (sub_pos.2 s1) ω0]
    have U4z : 0 < -⟪U 4, e⟫ + s * ⟪U 4, g⟫ := by rw [← hve, ← hw]; linarith [mul_pos (sub_pos.2 rs) w0]
    have V0z : 0 < -⟪V 0, e⟫ + s * ⟪V 0, g⟫ := by
      have h1 : 0 < b * (-⟪V 0, e⟫ + s * ⟪V 0, g⟫) := by
        have e3 : b * (-⟪V 0, e⟫ + s * ⟪V 0, g⟫) = (b * s - m) * ⟪V 0, g⟫ := by linear_combination -V0e
        rw [e3]
        have := (lt_div_iff₀ b00).1 s3
        exact mul_pos_of_neg_of_neg (by linarith) V0g
      exact pos_of_mul_pos_right h1 b00.le
    have V1z : -⟪V 1, e⟫ + s * ⟪V 1, g⟫ < 0 := by rw [V1e, neg_zero, zero_add]; exact mul_neg_of_pos_of_neg s0' V1g
    have V2z : -⟪V 2, e⟫ + s * ⟪V 2, g⟫ < 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos s0'.le V2g]
    have V3z : 0 < -⟪V 3, e⟫ + s * ⟪V 3, g⟫ := by rw [V3e, ← hγ]; linarith [mul_pos (sub_pos.2 rs) γ0]
    have V4z' : 0 < -⟪V 4, e⟫ + s * ⟪V 4, g⟫ := by rw [← hue, ← hγ1]; linarith
    have U1z : ∀ ε : ℝ, 0 < ε → -⟪U 1, e⟫ + s * ⟪U 1, g⟫ + ε * ⟪U 1, p⟫ < 0 := fun ε h => by
      rw [U1e, U1g, neg_zero, mul_zero, zero_add, zero_add]; exact mul_neg_of_pos_of_neg h U1p
    have nn' : ∀ {A B : ℝ}, A < 0 → ∀ᶠ ε : ℝ in 𝓝[>] 0, A + ε * B < 0 := fun h => TiedSides.near_neg (.inl h)
    have pp : ∀ {A B : ℝ}, 0 < A → ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < A + ε * B := fun h => TiedSides.near_pos (.inl h)
    have ev' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, ε0, k2, k3, k4, k0', m0', m1, m2, m3, m4⟩ := (ev'.and <| (nn' (B := ⟪U 2, p⟫) U2z).and <| (pp (B := ⟪U 3, p⟫) U3z).and <|
      (pp (B := ⟪U 4, p⟫) U4z).and <| (pp (B := ⟪U 0, p⟫) U0z).and <| (nn' (B := ⟪V 1, p⟫) V1z).and <| (nn' (B := ⟪V 2, p⟫) V2z).and <|
      (pp (B := ⟪V 3, p⟫) V3z).and <| (pp (B := ⟪V 4, p⟫) V4z').and (pp (B := ⟪V 0, p⟫) V0z)).exists
    exact h.nD ⟨_, F.cen2 (u := -e + s • g + ε • p) ⟨by rw [val']; exact U1z ε ε0, by rw [val']; exact k2, by rw [val']; exact k3,
      by rw [val']; exact k4, by rw [val']; exact k0', by rw [val']; exact m0', by rw [val']; exact m1, by rw [val']; exact m2,
      by rw [val']; exact m3, by rw [val']; exact m4⟩⟩
  -- the tie
  have N1 : ApexEdgeHeights.Numbers a b m i d f J c k H s0 r := ⟨e1, e2, es, r0, mb, v1, K0⟩
  rcases uu.lt_or_eq with uu | uu
  · refine .inr ⟨a, b, m, i, d, f, J, c, k, H, s0, r, ?_⟩
    subst hy
    exact ⟨W, ⟨N1, a10, uu, fim, nb, δ0, Jc, s01, s00, H1, Ec⟩, at2, at4, at0⟩
  refine .inl fun L => ?_
  have ue1 : ⟪V 4, y 4 - y 3⟫ = 0 := by
    have e3 : (m * (1 - i) - f * (a - 1)) * π1 = (b * f - d * m) * ue := by linear_combination (-f) * G1 - m * G2
    rw [uu, sub_self, zero_mul] at e3
    rw [← he, ← hue]
    exact (mul_eq_zero.1 e3.symm).resolve_left (sub_pos.2 L0).ne'
  have ve0 : ⟪U 4, y 4 - y 3⟫ ≤ 0 := by
    have C1 : w * a = ⟪U 4, p⟫ - b * ve + m * w := by rw [← U4C, evC, ← hw, ← hve, U4C]
    have B1 : i * ⟪U 4, p⟫ - d * ve + f * w = w := by
      have := U4B
      rw [ev _ eB, ← hw, ← hve] at this
      linarith
    have e3 : (1 - f - i * (a - m)) * w = (i * b - d) * ve := by linear_combination (-i) * C1 - B1
    have am : a - 1 ≤ m := by
      have e4 : f * (m - (a - 1)) = m * (i + f - 1) := by linear_combination -uu
      have h2 := mul_pos m0 (show 0 < i + f - 1 by linarith)
      exact (sub_pos.1 (pos_of_mul_pos_right (e4 ▸ h2) f0.le)).le
    have e4 : m * (1 - f - i * (a - m)) = (a - 1 - m) * (f - i * m) := by linear_combination -uu
    have h1 : m * (1 - f - i * (a - m)) ≤ 0 := e4 ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 fim)
    have h2 : 1 - f - i * (a - m) ≤ 0 := nonpos_of_mul_nonpos_right h1 m0
    have h3 : (i * b - d) * ve ≤ 0 := e3 ▸ mul_nonpos_of_nonpos_of_nonneg h2 w0.le
    rw [← he, ← hve]
    exact nonpos_of_mul_nonpos_right h3 (sub_pos.2 di)
  have U30 : 0 < ⟪U 3, y 4 - y 3⟫ := by
    rw [← he, hs]; exact mul_pos (r0.trans s01) ω0
  have V30 : 0 < ⟪V 3, y 4 - y 3⟫ := by rw [← he, V3e]; exact mul_pos r0 γ0
  have := parallel_side W N1 a10 nb δ0 uu ue1 ve0 V30 U30 L
  have img : (univ.image fun j => L (y j)) = univ.image fun j => L (x j) := by
    have h : univ.image σ = univ := by decide
    rw [hy, show (fun j => L (x (σ j))) = (fun j => L (x j)) ∘ σ from rfl, ← Finset.image_image, h]
  rwa [img] at this

end MinimalityExtra.SelectedLabel
