module

public import Minimality.Type29SlideRegion

/-!
# Type 29, the extent of the 0143 cone
`extent_false`: let `T`, `F` be two views (ties allowed) with the 4-rim 0143.  Failure at `T` caps the ratio of the depths of `x3 - x6` and `x4 - x6`,
failure at `F` and the obtuse corner at `x6` force it up; under linear conditions on the corner coordinates of `T`, `F` this is a contradiction.
`RegionExtent N`: such `T`, `F` and multipliers exist.  `stageGOpen29M_of_N`: the open statement gets the hypothesis `¬ RegionExtent N`.
Hand proof: consult answer A170 (Astra), sections 1 and 2; here for any two members of the cone.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.ArcView
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp

namespace Minimality.H29.Extent

/-- beta > 0 at the near end T. -/
lemma beta_pos (s t a b h r w W3 W4 W5 : ℝ) (ht : 0 < t) (hb : 0 < b) (hh : 0 < h)
    (hP : 0 < t * (a - h) + b * (s - 1)) (hr : h * r ≤ a) (hw : 0 ≤ w)
    (hTT : 0 < W3 - r * W4 - w * W5) (z0 : h * W3 - a * W4 + b * W5 ≤ 0) (z4 : W4 ≤ 0)
    (z43 : W4 ≤ W3) : W5 < 0 ∧ 0 < (1 - s) * W4 - t * W5 := by
  have hW5 : W5 < 0 := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 z4), mul_pos hh hTT,
      mul_nonneg hh.le hw, mul_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg hh.le hw) hb).le hn,
      mul_nonneg (mul_nonneg hh.le hw) hn, mul_nonneg hb.le hn]
  refine ⟨hW5, ?_⟩
  rcases z4.lt_or_eq with h4 | h4
  · have h1 : b * W5 ≤ (a - h) * W4 := by nlinarith [mul_le_mul_of_nonneg_left z43 hh.le]
    have h2 : 0 < b * ((1 - s) * W4 - t * W5) := by
      nlinarith [mul_pos hP (neg_pos.2 h4), mul_le_mul_of_nonneg_left h1 ht.le]
    exact (mul_pos_iff_of_pos_left hb).1 h2
  · rw [h4]; nlinarith [mul_pos ht (neg_pos.2 hW5)]


/-- The scalar core (A170 section 2). -/
theorem ext_core (s t a b h p q u v y lam m n r w BB CC i j l UU W3 W4 W5 : ℝ)
    (ht : 0 < t) (hS : 0 < s + t - 1) (hb : 0 < b) (hh : 0 < h)
    (hP : 0 < t * (a - h) + b * (s - 1)) (hp : 0 < p) (hpu : p ≤ u)
    (hCC : 0 < CC) (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l)
    (hr : h * r ≤ a) (hw : 0 ≤ w)
    (hTT : 0 < W3 - r * W4 - w * W5) (z0 : h * W3 - a * W4 + b * W5 ≤ 0) (z4 : W4 ≤ 0)
    (z43 : W4 ≤ W3)
    (E1 : (1 - s) * W4 - t * W5 = -i + p * BB - q * l)
    (E2 : (1 - t) * W5 - s * W4 = -j - p * l + q * CC)
    (E3 : W3 - s * W4 - t * W5 = UU - p * i - q * j)
    (F : -i + u * BB - v * l ≤ UU - u * i - v * j)
    (hyf : y ≤ (t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1))
    (hrow : 0 ≤ lam * (n * CC - j - m * l))
    (c1 : 0 ≤ u / p - 1 - b / (h * t) + y * (1 - t) / t) (c2 : 0 ≤ y * q - lam * n)
    (c3 : 0 ≤ v - q - y + lam) (c4 : 0 ≤ u * q / p - v - y * p + lam * m)
    (hstrict : 0 < u / p - 1 - b / (h * t) + y * (1 - t) / t ∨ 0 < y * q - lam * n) : False := by
  obtain ⟨hW5, hβ⟩ := beta_pos s t a b h r w W3 W4 W5 ht hb hh hP hr hw hTT z0 z4 z43
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = u / p := ⟨_, rfl⟩
  have hu : u = ρ * p := by rw [hρ]; field_simp
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hp]; linarith
  have huq : u * q / p = ρ * q := by rw [hρ]; ring
  rw [← hρ] at c1 hstrict
  rw [huq] at c4
  obtain ⟨β, hβd⟩ : ∃ β, β = (1 - s) * W4 - t * W5 := ⟨_, rfl⟩
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = (1 - t) * W5 - s * W4 := ⟨_, rfl⟩
  obtain ⟨ω, hωd⟩ : ∃ ω, ω = W3 - s * W4 - t * W5 := ⟨_, rfl⟩
  rw [← hβd] at hβ E1
  rw [← hγd] at E2
  rw [← hωd] at E3
  -- the row at T
  have hT0 : ω + (((1 - t) * (a / h) - s * (1 + b / h)) / (s + t - 1)) * β
      + ((t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1)) * γ ≤ 0 := by
    have e : ω + (((1 - t) * (a / h) - s * (1 + b / h)) / (s + t - 1)) * β
        + ((t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1)) * γ
        = (h * W3 - a * W4 + b * W5) / h := by
      rw [hωd, hβd, hγd]; field_simp; ring
    rw [e]; exact div_nonpos_of_nonpos_of_nonneg z0 hh.le
  have hmix : 0 ≤ (1 - t) * β + t * γ := by
    have : (1 - t) * β + t * γ = -((s + t - 1) * W4) := by rw [hβd, hγd]; ring
    rw [this]; nlinarith
  -- failure at F
  have hFF : 0 ≤ ω - ρ * β - (ρ - 1) * (1 + p) * i - (v - q) * j - (ρ * q - v) * l := by
    rw [hu] at F
    have e : ω - ρ * β - (ρ - 1) * (1 + p) * i - (v - q) * j - (ρ * q - v) * l
        = (UU - ρ * p * i - v * j) - (-i + ρ * p * BB - v * l) := by
      linear_combination E3 - ρ * E1
    rw [e]; linarith
  have hfy : 0 ≤ ((t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1) - y) / t :=
    div_nonneg (by linarith) ht.le
  have hγe : γ = q * CC - j - p * l := by linarith
  have hG : (ρ - 1 - b / (h * t) + y * (1 - t) / t) * β + (y * q - lam * n) * CC
      + (ρ - 1) * (1 + p) * i + (v - q - y + lam) * j + (ρ * q - v - y * p + lam * m) * l
      = (ω + (((1 - t) * (a / h) - s * (1 + b / h)) / (s + t - 1)) * β
        + ((t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1)) * γ)
        - (ω - ρ * β - (ρ - 1) * (1 + p) * i - (v - q) * j - (ρ * q - v) * l)
        - (((t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1) - y) / t) * ((1 - t) * β + t * γ)
        - lam * (n * CC - j - m * l) := by
    rw [hγe]; field_simp; ring
  have hle : (ρ - 1 - b / (h * t) + y * (1 - t) / t) * β + (y * q - lam * n) * CC
      + (ρ - 1) * (1 + p) * i + (v - q - y + lam) * j + (ρ * q - v - y * p + lam * m) * l ≤ 0 := by
    rw [hG]
    linarith [mul_nonneg hfy hmix]
  have t1 := mul_nonneg c1 hβ.le
  have t2 := mul_nonneg c2 hCC.le
  have t3 : 0 ≤ (ρ - 1) * (1 + p) * i :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hi
  have t4 := mul_nonneg c3 hj
  have t5 := mul_nonneg c4 hl
  rcases hstrict with h1 | h1
  · linarith [mul_pos h1 hβ]
  · linarith [mul_pos h1 hCC]


section link
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 1600000 in
/-- The metric link: depth data at T, F and the row at C give `False` (vector form). -/
theorem ext_link (X Y Z : V) (s t a b h c e k r w r' w' y lam : ℝ)
    (ht : 0 < t) (hS : 0 < s + t - 1) (hb : 0 < b) (hh : 0 < h) (hk : 0 < k)
    (hP : 0 < t * (a - h) + b * (s - 1)) (hr : h * r ≤ a) (hw : 0 ≤ w)
    (hp : 0 < uf s t r w) (hpu : uf s t r w ≤ uf s t r' w')
    (hOB1 : ⟪Z - (s • X + t • Y), X - (s • X + t • Y)⟫ ≤ 0)
    (hOB2 : ⟪Z - (s • X + t • Y), Y - (s • X + t • Y)⟫ ≤ 0)
    (hOB3 : ⟪X - (s • X + t • Y), Y - (s • X + t • Y)⟫ ≤ 0)
    (hCC : 0 < ⟪Y - (s • X + t • Y), Y - (s • X + t • Y)⟫)
    (hTT : 0 < ⟪Z, Z - r • X - w • Y⟫ - r * ⟪X, Z - r • X - w • Y⟫ - w * ⟪Y, Z - r • X - w • Y⟫)
    (z0 : ⟪h • Z - a • X + b • Y, Z - r • X - w • Y⟫ ≤ 0)
    (z4 : ⟪X, Z - r • X - w • Y⟫ ≤ 0)
    (z43 : ⟪X, Z - r • X - w • Y⟫ ≤ ⟪Z, Z - r • X - w • Y⟫)
    (zF : ⟪X, Z - r' • X - w' • Y⟫ ≤ ⟪Z, Z - r' • X - w' • Y⟫)
    (hyf : y ≤ (t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1))
    (hrow : 0 ≤ lam * ⟪k • Z - c • X - e • Y, Y - (s • X + t • Y)⟫)
    (c1 : 0 ≤ uf s t r' w' / uf s t r w - 1 - b / (h * t) + y * (1 - t) / t)
    (c2 : 0 ≤ y * vf s t r w - lam * nf s t c k (e / k))
    (c3 : 0 ≤ vf s t r' w' - vf s t r w - y + lam)
    (c4 : 0 ≤ uf s t r' w' * vf s t r w / uf s t r w - vf s t r' w' - y * uf s t r w
      + lam * mf s t c k (e / k))
    (hstrict : 0 < uf s t r' w' / uf s t r w - 1 - b / (h * t) + y * (1 - t) / t
      ∨ 0 < y * vf s t r w - lam * nf s t c k (e / k)) : False := by
  have hSne : s + t - 1 ≠ 0 := hS.ne'
  set U := Z - (s • X + t • Y) with hU
  set B := X - (s • X + t • Y) with hB
  set C := Y - (s • X + t • Y) with hC
  set T := Z - r • X - w • Y with hTd
  set F := Z - r' • X - w' • Y with hFd
  have hTv : T = U + uf s t r w • B + vf s t r w • C := chart_vec X Y Z s t r w hSne
  have hFv : F = U + uf s t r' w' • B + vf s t r' w' • C := chart_vec X Y Z s t r' w' hSne
  have hxv : k • Z - c • X - e • Y
      = k • (U + mf s t c k (e / k) • B + nf s t c k (e / k) • C) := by
    show _ = k • (U + uf s t (c / k) (e / k) • B + vf s t (c / k) (e / k) • C)
    rw [← chart_vec X Y Z s t (c / k) (e / k) hSne]
    have e1 : k * (c / k) = c := by field_simp
    have e2 : k * (e / k) = e := by field_simp
    have key : k • (Z - (c / k) • X - (e / k) • Y) - (k • Z - c • X - e • Y)
        = (c - k * (c / k)) • X + (e - k * (e / k)) • Y := by module
    rw [show c - k * (c / k) = 0 by linarith, show e - k * (e / k) = 0 by linarith] at key
    simp only [zero_smul, add_zero] at key
    exact (sub_eq_zero.1 key).symm
  have cUB : ⟪B, U⟫ = ⟪U, B⟫ := real_inner_comm _ _
  have cUC : ⟪C, U⟫ = ⟪U, C⟫ := real_inner_comm _ _
  have cBC : ⟪C, B⟫ = ⟪B, C⟫ := real_inner_comm _ _
  have BTe : ⟪B, T⟫ = ⟪B, U⟫ + uf s t r w * ⟪B, B⟫ + vf s t r w * ⟪B, C⟫ := by
    rw [hTv]; simp only [inner_add_right, real_inner_smul_right]
  have CTe : ⟪C, T⟫ = ⟪C, U⟫ + uf s t r w * ⟪C, B⟫ + vf s t r w * ⟪C, C⟫ := by
    rw [hTv]; simp only [inner_add_right, real_inner_smul_right]
  have UTe : ⟪U, T⟫ = ⟪U, U⟫ + uf s t r w * ⟪U, B⟫ + vf s t r w * ⟪U, C⟫ := by
    rw [hTv]; simp only [inner_add_right, real_inner_smul_right]
  have BFe : ⟪B, F⟫ = ⟪B, U⟫ + uf s t r' w' * ⟪B, B⟫ + vf s t r' w' * ⟪B, C⟫ := by
    rw [hFv]; simp only [inner_add_right, real_inner_smul_right]
  have UFe : ⟪U, F⟫ = ⟪U, U⟫ + uf s t r' w' * ⟪U, B⟫ + vf s t r' w' * ⟪U, C⟫ := by
    rw [hFv]; simp only [inner_add_right, real_inner_smul_right]
  simp only [cUB, cUC, cBC] at BTe CTe BFe
  have BTd : ⟪B, T⟫ = (1 - s) * ⟪X, T⟫ - t * ⟪Y, T⟫ := by
    simp only [hB, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
  have CTd : ⟪C, T⟫ = (1 - t) * ⟪Y, T⟫ - s * ⟪X, T⟫ := by
    simp only [hC, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
  have UTd : ⟪U, T⟫ = ⟪Z, T⟫ - s * ⟪X, T⟫ - t * ⟪Y, T⟫ := by
    simp only [hU, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
  have UBFd : ⟪U, F⟫ - ⟪B, F⟫ = ⟪Z, F⟫ - ⟪X, F⟫ := by
    simp only [hU, hB, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
  have xC : ⟪k • Z - c • X - e • Y, C⟫
      = k * (⟪U, C⟫ + mf s t c k (e / k) * ⟪B, C⟫ + nf s t c k (e / k) * ⟪C, C⟫) := by
    rw [hxv]
    simp only [inner_add_left, real_inner_smul_left]
  have hrow' : 0 ≤ lam * (nf s t c k (e / k) * ⟪C, C⟫ - (-⟪U, C⟫) - mf s t c k (e / k) * (-⟪B, C⟫)) := by
    have h' : 0 ≤ k * (lam * (nf s t c k (e / k) * ⟪C, C⟫ - (-⟪U, C⟫)
        - mf s t c k (e / k) * (-⟪B, C⟫))) := by
      have := hrow
      rw [xC] at this
      nlinarith [this]
    exact nonneg_of_mul_nonneg_right h' hk
  have hz0 : ⟪h • Z - a • X + b • Y, T⟫ = h * ⟪Z, T⟫ - a * ⟪X, T⟫ + b * ⟪Y, T⟫ := by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have hTT' : 0 < ⟪Z, T⟫ - r * ⟪X, T⟫ - w * ⟪Y, T⟫ := hTT
  refine ext_core s t a b h (uf s t r w) (vf s t r w) (uf s t r' w') (vf s t r' w') y lam
    (mf s t c k (e / k)) (nf s t c k (e / k)) r w ⟪B, B⟫ ⟪C, C⟫ (-⟪U, B⟫) (-⟪U, C⟫) (-⟪B, C⟫)
    ⟪U, U⟫ ⟪Z, T⟫ ⟪X, T⟫ ⟪Y, T⟫ ht hS hb hh hP hp hpu hCC ?_ ?_ ?_ hr hw hTT' ?_ z4 z43 ?_ ?_ ?_ ?_
    hyf hrow' c1 c2 c3 c4 hstrict
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end link


/-! ### Rows on the 0143 cone -/

/-- The closed 0143 cone: the signs `- + - + - + - + +` (facet 5 is `v3 = 1 > 0`), weakly. -/
def Cone0143 (a b h c e k s t r w : ℝ) : Prop :=
  ffp a b h c e k s t (-r) (-w) 1 0 ≤ 0 ∧ 0 ≤ ffp a b h c e k s t (-r) (-w) 1 1 ∧
  ffp a b h c e k s t (-r) (-w) 1 2 ≤ 0 ∧ 0 ≤ ffp a b h c e k s t (-r) (-w) 1 3 ∧
  ffp a b h c e k s t (-r) (-w) 1 4 ≤ 0 ∧ ffp a b h c e k s t (-r) (-w) 1 6 ≤ 0 ∧
  0 ≤ ffp a b h c e k s t (-r) (-w) 1 7 ∧ 0 ≤ ffp a b h c e k s t (-r) (-w) 1 8

/-- The open 0143 cone. -/
def Cone0143S (a b h c e k s t r w : ℝ) : Prop :=
  ffp a b h c e k s t (-r) (-w) 1 0 < 0 ∧ 0 < ffp a b h c e k s t (-r) (-w) 1 1 ∧
  ffp a b h c e k s t (-r) (-w) 1 2 < 0 ∧ 0 < ffp a b h c e k s t (-r) (-w) 1 3 ∧
  ffp a b h c e k s t (-r) (-w) 1 4 < 0 ∧ ffp a b h c e k s t (-r) (-w) 1 6 < 0 ∧
  0 < ffp a b h c e k s t (-r) (-w) 1 7 ∧ 0 < ffp a b h c e k s t (-r) (-w) 1 8

lemma dnF_weak {f tl : ℝ} (h : f ≤ 0) (ht : tl < 0) : dnF f tl :=
  h.lt_or_eq.elim Or.inl (fun h' => Or.inr ⟨h', ht⟩)
lemma upF_weak {f tl : ℝ} (h : 0 ≤ f) (ht : 0 < tl) : upF f tl :=
  h.lt_or_eq.elim Or.inl (fun h' => Or.inr ⟨h'.symm, ht⟩)

section geom
variable {x : Fin 7 → ℝ³}

/-- Rows of the rim 0143 at a closed-cone direction, tilted by an open-cone direction. -/
theorem rows_cone (N : NF29 x) (hN : IsNopert (univ.image x)) (hb0 : 0 < N.b0)
    {a b h c e k s t r w r0 w0 : ℝ} (L : Lt N a b h c e k s t)
    (hT : Cone0143 a b h c e k s t r w) (hI : Cone0143S a b h c e k s t r0 w0) :
    ⟪x 0 - x 1, Vf N r w⟫ ≤ 0 ∧ ⟪x 4 - x 1, Vf N r w⟫ ≤ 0 ∧
    ⟪x 0 - x 1, Vf N r w⟫ ≤ ⟪x 3 - x 1, Vf N r w⟫ ∧
    ⟪x 4 - x 1, Vf N r w⟫ ≤ ⟪x 3 - x 1, Vf N r w⟫ := by
  obtain ⟨t0, t1, t2, t3, t4, t6, t7, t8⟩ := hT
  obtain ⟨g0, g1, g2, g3, g4, g6, g7, g8⟩ := hI
  have hD := stageG_D2pos N
  have tn : ∀ i, ffp a b h c e k s t (-r0) (-w0) 1 i < 0 → tl N (Y N (-r0) (-w0) 1) i < 0 :=
    fun i hi => by rw [tlY, ff_eq L]; exact mul_neg_of_pos_of_neg hD hi
  have tp : ∀ i, 0 < ffp a b h c e k s t (-r0) (-w0) 1 i → 0 < tl N (Y N (-r0) (-w0) 1) i :=
    fun i hi => by rw [tlY, ff_eq L]; exact mul_pos hD hi
  have R := rows0143 N hN hb0 (v1 := -r) (v2 := -w) (v3 := 1) (Y N (-r0) (-w0) 1) one_pos
    (Dn_of_p L (dnF_weak t0 (tn 0 g0))) (Up_of_p L (upF_weak t1 (tp 1 g1)))
    (Dn_of_p L (dnF_weak t2 (tn 2 g2))) (Up_of_p L (upF_weak t3 (tp 3 g3)))
    (Dn_of_p L (dnF_weak t4 (tn 4 g4))) (Dn_of_p L (dnF_weak t6 (tn 6 g6)))
    (Up_of_p L (upF_weak t7 (tp 7 g7))) (Up_of_p L (upF_weak t8 (tp 8 g8)))
  obtain ⟨r1, r2, r3, r4⟩ := R
  have a0 := ip_V N r w 0 1
  have a4 := ip_V N r w 4 1
  have a3 := ip_V N r w 3 1
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The region and the theorem -/

/-- The data of the row at `C`: a strict 1235 direction `(r1, w1)` and the weak 1235 signs at `x5 - x6`. -/
def ExtRowC (a b h c e k s t r1 w1 : ℝ) : Prop :=
  ffp a b h c e k s t (-r1) (-w1) 1 0 < 0 ∧ ffp a b h c e k s t (-r1) (-w1) 1 2 < 0 ∧
  0 < ffp a b h c e k s t (-r1) (-w1) 1 8 ∧
  ffp a b h c e k s t (-s) (1 - t) 0 0 ≤ 0 ∧ ffp a b h c e k s t (-s) (1 - t) 0 1 < 0 ∧
  ffp a b h c e k s t (-s) (1 - t) 0 2 ≤ 0 ∧ ffp a b h c e k s t (-s) (1 - t) 0 3 < 0 ∧
  0 < ffp a b h c e k s t (-s) (1 - t) 0 4 ∧ 0 < ffp a b h c e k s t (-s) (1 - t) 0 6 ∧
  0 < ffp a b h c e k s t (-s) (1 - t) 0 7

/-- The witnesses of the extent region. -/
structure ExtentData (a b h c e k s t r w r' w' r0 w0 r1 w1 y lam : ℝ) : Prop where
  hS : 0 < s + t - 1
  hP : 0 < t * (a - h) + b * (s - 1)
  hr : h * r ≤ a
  hw : 0 ≤ w
  T : Cone0143 a b h c e k s t r w
  F : Cone0143 a b h c e k s t r' w'
  I : Cone0143S a b h c e k s t r0 w0
  hp : 0 < uf s t r w
  hpu : uf s t r w ≤ uf s t r' w'
  hyf : y ≤ (t * (a / h - 1) + (s - 1) * b / h) / (s + t - 1)
  hlam : 0 ≤ lam
  c1 : 0 ≤ uf s t r' w' / uf s t r w - 1 - b / (h * t) + y * (1 - t) / t
  c2 : 0 ≤ y * vf s t r w - lam * nf s t c k (e / k)
  c3 : 0 ≤ vf s t r' w' - vf s t r w - y + lam
  c4 : 0 ≤ uf s t r' w' * vf s t r w / uf s t r w - vf s t r' w' - y * uf s t r w
      + lam * mf s t c k (e / k)
  hstrict : 0 < uf s t r' w' / uf s t r w - 1 - b / (h * t) + y * (1 - t) / t
      ∨ 0 < y * vf s t r w - lam * nf s t c k (e / k)
  hC : lam = 0 ∨ ExtRowC a b h c e k s t r1 w1

def RegionExtentL (a b h c e k s t : ℝ) : Prop :=
  ∃ r w r' w' r0 w0 r1 w1 y lam : ℝ, ExtentData a b h c e k s t r w r' w' r0 w0 r1 w1 y lam

set_option maxHeartbeats 1000000 in
/-- **extent_false**: a Nopert has no extent witnesses. -/
theorem extent_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t)
    (R : RegionExtentL a b h c e k s t) : False := by
  obtain ⟨r, w, r', w', r0, w0, r1, w1, y, lam, D⟩ := R
  have hh : 0 < h := by rw [L.hh]; exact N.hh0
  have hk : 0 < k := by rw [L.hk]; exact N.hh2
  have hb : 0 < b := by rw [L.hb]; exact hb0
  have ht : 0 < t := by rw [L.ht]; exact N.ht
  obtain ⟨z0T, z4T, -, z43T⟩ := rows_cone N hN hb0 L D.T D.I
  obtain ⟨-, -, -, zF⟩ := rows_cone N hN hb0 L D.F D.I
  have hx0 : x 0 - x 1 = h • (x 3 - x 1) - a • (x 4 - x 1) + b • (x 5 - x 1) := by
    rw [L.ha, L.hb, L.hh]; nf29_vec N
  have hx2 : x 2 - x 1 = k • (x 3 - x 1) - c • (x 4 - x 1) - e • (x 5 - x 1) := by
    rw [L.hk, L.hc, L.he]; nf29_vec N
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by
    rw [L.hs, L.ht]; nf29_vec N
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by
    rw [L.hs, L.ht]; nf29_vec N
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by
    rw [L.hs, L.ht]; nf29_vec N
  obtain ⟨o1, o2, o3⟩ := hOB
  rw [h36, h46] at o1; rw [h36, h56] at o2; rw [h46, h56] at o3
  have hCC : 0 < ⟪(x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)),
      (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1))⟫ := by
    rw [← h56]
    exact real_inner_self_pos.2 (sub_ne_zero.2 (fun h => absurd (N.inj h) (by decide)))
  have hrow : 0 ≤ lam * ⟪k • (x 3 - x 1) - c • (x 4 - x 1) - e • (x 5 - x 1),
      (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1))⟫ := by
    rcases D.hC with h0 | ⟨P0, P2, P8, C0, C1, C2, C3, C4, C6, C7⟩
    · rw [h0]; simp
    · have := rowsC N hN ha2 L P0 P2 P8 C0 C1 C2 C3 C4 C6 C7
      rw [hx2] at this
      exact mul_nonneg D.hlam this
  refine ext_link (x 4 - x 1) (x 5 - x 1) (x 3 - x 1) s t a b h c e k r w r' w' y lam ht D.hS hb hh hk
    D.hP D.hr D.hw D.hp D.hpu o1 o2 o3 hCC (WW_of N r w) ?_ z4T z43T zF D.hyf hrow D.c1 D.c2
    D.c3 D.c4 D.hstrict
  rw [← hx0]; exact z0T

end geom

/-! ### Wiring -/

def RegionExtent {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  RegionExtentL (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

def StageGOpen29N : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → False

theorem stageGOpen29M_of_N (hN : StageGOpen29N) : StageGOpen29M := by
  intro x N hI hS hA hW hC hT ht ha hR
  by_cases hE : RegionExtent N
  · have hD := hS.1.1.stageGDomain
    exact extent_false N hI hD.ha2 hD.hb0 hD.hOB (a := -N.a0) (b := N.b0) (h := N.h0) (c := -N.a2)
      (e := -N.b2) (k := N.h2) (s := N.s) (t := N.t) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hE
  · exact hN hI hS hA hW hC hT ht ha hR hE

/-- Satisfiability at `(a,b,h,c,e,k,s,t) = (3,1,1/2,2,1/2,1,2,1/2)`. -/
example : RegionExtentL 3 1 (1/2) 2 (1/2) 1 2 (1/2) := by
  refine ⟨3, 1/2, 5, 1, 4, 4/5, 0, 0, 1/4, 0, ?_⟩
  constructor <;>
    norm_num [Cone0143, Cone0143S, ExtRowC, ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7,
      ffp_8, uf, vf, nf, mf]

end Minimality.H29.Extent
