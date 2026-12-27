module

public import MinimalityExtra
public import MinimalityExtra.EdgeQuadShadow
public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.OnlyLocal

/-!
# An edge with two rising faces

Proofs of `EdgeWithQuadrilateralShadowIsLocallyRupert` and of the special case `EdgeWithTwoRisingFacesIsLocallyRupert`. We use coordinates with respect to `q - p`, `a - p` and `b - p`. A face that falls
along `pq` and a face that rises have a side in common, and a positive combination of them is a plane parallel to `pq` (`side_eq`). So the shadow is a
quadrilateral with all other vertices inside (`exists_rep`). If `ab` passes above `pc`, one of two known theorems applies
(`isLocallyRupert_of_inside`). Otherwise we exchange `p` and `q`.
-/

@[expose] public section

namespace Minimality.RisingFaces
open MinimalityExtra
open scoped RealInnerProductSpace

/-- An affine function in coordinates. -/
theorem aff_comb (f : ℝ³ →ᵃ[ℝ] ℝ) (p d a b : ℝ³) (x y z : ℝ) :
    f (p + x • d + y • (a - p) + z • (b - p)) = f p + x * (f (p + d) - f p) + y * (f a - f p) + z * (f b - f p) := by
  have h : ∀ w : ℝ³, f (p + w) = f p + f.linear w := fun w => by
    have := f.map_vadd p w
    simp only [vadd_eq_add] at this
    rw [add_comm, this, add_comm]
  have h2 : ∀ w : ℝ³, f.linear (w - p) = f w - f p := fun w => by simpa using f.linear_apply_vsub w p
  have e : p + x • d + y • (a - p) + z • (b - p) = p + (x • d + y • (a - p) + z • (b - p)) := by abel
  rw [e, h, h d]
  simp only [map_add, map_smul, smul_eq_mul, h2]
  ring

/-- Coordinates with respect to the edge `pq` and the two neighbors `a`, `b`. -/
theorem exists_coords {p q a b : ℝ³} {α β : ℝ³ →ᵃ[ℝ] ℝ} (hpq : p ≠ q) (hα : α p = 0 ∧ α q = 0 ∧ α a = 0) (hβ : β p = 0 ∧ β q = 0 ∧ β b = 0)
    (ab : α b < 0) (ba : β a < 0) :
    LinearIndependent ℝ ![q - p, a - p, b - p] ∧ ∀ v : ℝ³, ∃ x y z : ℝ, v = p + x • (q - p) + y • (a - p) + z • (b - p) := by
  have hli : LinearIndependent ℝ ![q - p, a - p, b - p] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
    have e : p + g 0 • (q - p) + g 1 • (a - p) + g 2 • (b - p) = p := by
      rw [add_assoc, add_assoc, ← add_assoc (g 0 • _), hg, add_zero]
    have e1 := aff_comb α p (q - p) a b (g 0) (g 1) (g 2)
    have e2 := aff_comb β p (q - p) a b (g 0) (g 1) (g 2)
    rw [e, add_sub_cancel, hα.1, hα.2.1, hα.2.2] at e1
    rw [e, add_sub_cancel, hβ.1, hβ.2.1, hβ.2.2] at e2
    have g2 : g 2 = 0 := by
      have : g 2 * α b = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right ab.ne
    have g1 : g 1 = 0 := by
      have : g 1 * β a = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right ba.ne
    rw [g1, g2, zero_smul, zero_smul, add_zero, add_zero] at hg
    have g0 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hpq.symm)
    intro i
    fin_cases i <;> assumption
  refine ⟨hli, fun v => ?_⟩
  have hs := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hv : v - p ∈ Submodule.span ℝ (Set.range ![q - p, a - p, b - p]) := by rw [hs]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
  exact ⟨g 0, g 1, g 2, by rw [add_assoc, add_assoc, ← add_assoc (g 0 • _), hg]; abel⟩

/-- A weight for the corner `c` of a quadrilateral. -/
theorem exists_weight {y z Y Z : ℝ} (hy : 0 < y) (hz : 0 < z) (hY : 0 < Y) (hZ : 0 < Z) (h1 : 1 < Y + Z)
    (ha : z * Y - Y - y * Z + y < 0) (hb : y * Z - Z - z * Y + z < 0) :
    ∃ s : ℝ, 0 < s ∧ s * Y < y ∧ s * Z < z ∧ y + z - 1 < s * (Y + Z - 1) := by
  have hD : 0 < Y + Z - 1 := by linarith
  obtain ⟨s, h, h'⟩ := exists_between (show max 0 ((y + z - 1) / (Y + Z - 1)) < min (y / Y) (z / Z) by
    refine max_lt (lt_min (by positivity) (by positivity)) (lt_min ?_ ?_)
    · rw [div_lt_div_iff₀ hD hY]; linarith only [ha]
    · rw [div_lt_div_iff₀ hD hZ]; linarith only [hb])
  obtain ⟨h1, h2⟩ := max_lt_iff.mp h
  obtain ⟨h3, h4⟩ := lt_min_iff.mp h'
  exact ⟨s, h1, (lt_div_iff₀ hY).mp h3, (lt_div_iff₀ hZ).mp h4, (div_lt_iff₀ hD).mp h2⟩

/-- The corner `c` lies beyond the line `ab`. -/
theorem one_lt {k kb Y Z : ℝ} (hk : k < 0) (hkb : kb < 0) (hZ : 0 < Z) (h : k * (1 - Y - Z) + Z * kb = 0) : 1 < Y + Z := by
  by_contra hn
  have h1 := mul_neg_of_pos_of_neg hZ hkb
  have h2 := mul_nonpos_of_nonpos_of_nonneg hk.le (show 0 ≤ 1 - Y - Z by linarith)
  linarith

/-- A point on the inner side of the line through `a` and `c`. -/
theorem side_neg {k kb y z Y Z : ℝ} (hk : k < 0) (hZ : 0 < Z) (h : k * (1 - Y - Z) + Z * kb = 0)
    (hv : k * (1 - y - z) + z * kb < 0) : y * Z - Z - z * Y + z < 0 := by
  have h1 := mul_neg_of_pos_of_neg hZ hv
  have h2 : k * (-(y * Z - Z - z * Y + z)) < 0 := by linear_combination h1 - z * h
  have := pos_of_mul_neg_right h2 hk.le
  linarith

/-- Four points are affinely independent if the differences are linearly independent. -/
theorem affineIndependent_four {p a b q : ℝ³} (h : LinearIndependent ℝ ![q - p, a - p, b - p]) :
    AffineIndependent ℝ ![p, a, b, q] ∧ AffineIndependent ℝ ![q, a, b, p] := by
  rw [Fintype.linearIndependent_iff] at h
  constructor <;>
  · rw [affineIndependent_iff_of_fintype]
    intro w hw h0
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at h0
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hw h0
    first
      | have h1 := h ![w 3, w 1, w 2] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val]
          rw [← h0, show w 0 = -(w 1 + w 2 + w 3) by linarith]
          module)
        have e0 := h1 0
        have e1 := h1 1
        have e2 := h1 2
        simp only [Matrix.cons_val] at e0 e1 e2
        intro i
        fin_cases i <;> simp <;> linarith
      | have h1 := h ![w 0, w 1, w 2] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val]
          rw [← h0, show w 3 = -(w 1 + w 2 + w 0) by linarith]
          module)
        have e0 := h1 0
        have e1 := h1 1
        have e2 := h1 2
        simp only [Matrix.cons_val] at e0 e1 e2
        intro i
        fin_cases i <;> simp <;> linarith

/-- The shadow along `pq` is a quadrilateral `p`, `a`, `c`, `b`, and `ab` passes above `pc`. Then one of the two theorems on such shadows applies. -/
theorem isLocallyRupert_of_inside {V : Finset ℝ³} {p q a b c : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hli : LinearIndependent ℝ ![q - p, a - p, b - p])
    {X Y Z : ℝ} (hX : X < 0) (hY : 0 < Y) (hZ : 0 < Z) (h1 : 1 < Y + Z)
    (hC : c = p + X • (q - p) + Y • (a - p) + Z • (b - p))
    (inside : ∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → v ≠ b → v ≠ c → ∃ x w₀ w₁ w₂ w₃ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
      w₀ + w₁ + w₂ + w₃ = 1 ∧ v + x • (q - p) = w₀ • p + w₁ • a + w₂ • c + w₃ • b)
    (hlow : min ⟪a, q - p⟫ ⟪b, q - p⟫ < max ⟪q, q - p⟫ ⟪c, q - p⟫)
    (hlev : ¬ (⟪a - c, q - p⟫ = 0 ∧ ⟪b - c, q - p⟫ = 0)) : IsLocallyRupert V := by
  have hS : 0 < Y + Z := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (Y + Z)⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ inv_pos.mpr hS
  have hs1 : s * (Y + Z) = 1 := hs ▸ inv_mul_cancel₀ hS.ne'
  have hs2 : s < 1 := hs ▸ inv_lt_one_of_one_lt₀ h1
  have ht : 0 < s * -X := mul_pos hs0 (neg_pos.mpr hX)
  -- the crossing of the diagonals
  have hm : (s * Y) • a + (s * Z) • b = p + s • (c - p) + (s * -X) • (q - p) := by
    have e : p = (s * (Y + Z)) • p := by rw [hs1, one_smul]
    nth_rw 1 [e]
    rw [hC]
    module
  have hab : (s * Y) • a + (s * Z) • b ∈ openSegment ℝ a b :=
    ⟨s * Y, s * Z, mul_pos hs0 hY, mul_pos hs0 hZ, by linarith, rfl⟩
  obtain ⟨i1, i2⟩ := affineIndependent_four hli
  rcases lt_or_ge (s * -X) (1 - s) with h | h
  · refine quadrilateralEdgeShadowIsLocallyRupert V p q a b c hp hq ha hb hc i1 ⟨_, hab, ?_⟩ ?_ hlev
    · have := mem_intrinsicInterior_four (c := p) (p := q) (q := c) (r := c) (show 0 < 1 - s - s * -X by linarith) ht
        (half_pos hs0) (half_pos hs0) (by ring)
      rw [show ({p, q, c, c} : Set ℝ³) = {p, q, c} by simp] at this
      convert this using 1
      rw [hm]
      module
    · intro v hv vp vq va vb vc
      obtain ⟨x, w₀, w₁, w₂, w₃, k0, k1, k2, k3, hw, e⟩ := inside v hv vp vq va vb vc
      exact ⟨x, e ▸ mem_intrinsicInterior_four k0 k1 k2 k3 hw⟩
  · refine quadrilateralCornerIsLocallyRupert V q p a c b hq ha hc hb i2
      ⟨(1 - s) • q + s • c, ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩, s * -X - (1 - s), by linarith, ?_⟩ ?_ ?_
    · convert hab using 1
      rw [hm]
      module
    · intro v hv vq va vc vb
      by_cases vp : v = p
      · refine Or.inr (Or.inl ⟨1, one_pos, Or.inl (Or.inl ?_)⟩)
        rw [vp, Set.mem_singleton_iff]
        module
      · obtain ⟨x, w₀, w₁, w₂, w₃, k0, k1, k2, k3, hw, e⟩ := inside v hv vp vq va vb vc
        refine Or.inl ⟨-(x + w₀), ?_⟩
        have := mem_intrinsicInterior_four (c := q) (p := a) (q := c) (r := b) k0 k1 k2 k3 hw
        convert this using 1
        have e' : v = w₀ • p + w₁ • a + w₂ • c + w₃ • b - x • (q - p) := eq_sub_of_add_eq e
        rw [e']
        module
    · have n : ∀ w : ℝ³, ⟪w, p - q⟫ = -⟪w, q - p⟫ := fun w => by rw [← inner_neg_right, neg_sub]
      rw [n, n, n, n, min_neg_neg, max_neg_neg]
      exact neg_lt_neg hlow

/-- A face `γ` that falls and a face `ε` that rises along `pq` have the side at `a` in common. Together they give a plane parallel to `pq`,
and this is its equation in coordinates. -/
theorem side_eq {p q a b v : ℝ³} {γ ε : ℝ³ →ᵃ[ℝ] ℝ} (γp : γ p = 0) (γa : γ a = 0) (εa : ε a = 0) {x y z : ℝ}
    (hv : v = p + x • (q - p) + y • (a - p) + z • (b - p)) :
    -γ q * ε p * (1 - y - z) + z * ((ε q - ε p) * γ b - γ q * ε b) = (ε q - ε p) * γ v - γ q * ε v := by
  have h1 := aff_comb γ p (q - p) a b x y z
  have h2 := aff_comb ε p (q - p) a b x y z
  rw [← hv, add_sub_cancel] at h1 h2
  rw [h1, h2, γp, γa, εa]
  ring

/-- The first two coordinates have the right sign. -/
theorem coord_pos {p q a b v : ℝ³} {α : ℝ³ →ᵃ[ℝ] ℝ} (αp : α p = 0) (αq : α q = 0) (αa : α a = 0) (αb : α b < 0) (αv : α v < 0) {x y z : ℝ}
    (hv : v = p + x • (q - p) + y • (a - p) + z • (b - p)) : 0 < z := by
  have h1 := aff_comb α p (q - p) a b x y z
  rw [← hv, add_sub_cancel, αp, αq, αa] at h1
  exact pos_of_mul_neg_left (by linarith : z * α b < 0) αb.le

/-- A point inside the four sides is a combination with positive weights. -/
theorem exists_rep {p q a b c v : ℝ³} {x y z X Y Z : ℝ} (hv : v = p + x • (q - p) + y • (a - p) + z • (b - p))
    (hC : c = p + X • (q - p) + Y • (a - p) + Z • (b - p)) (hy : 0 < y) (hz : 0 < z) (hY : 0 < Y) (hZ : 0 < Z) (h1 : 1 < Y + Z)
    (ha : z * Y - Y - y * Z + y < 0) (hb : y * Z - Z - z * Y + z < 0) : ∃ x w₀ w₁ w₂ w₃ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
      w₀ + w₁ + w₂ + w₃ = 1 ∧ v + x • (q - p) = w₀ • p + w₁ • a + w₂ • c + w₃ • b := by
  obtain ⟨s, s0, s1, s2, s3⟩ := exists_weight hy hz hY hZ h1 ha hb
  refine ⟨s * X - x, 1 - y - z + s * (Y + Z - 1), y - s * Y, s, z - s * Z, by linarith, by linarith, s0, by linarith, by ring, ?_⟩
  rw [hv, hC]
  module

theorem _root_.MinimalityExtra.edgeWithTwoRisingFacesIsLocallyRupert : EdgeWithTwoRisingFacesIsLocallyRupert := by
  intro V p q a b c α β γ δ ε φ hp hq ha hb hc hnd ⟨αp, αq, αa, αv⟩ ⟨βp, βq, βb, βv⟩ ⟨γp, γa, γc, γv⟩ ⟨δp, δb, δc, δv⟩
    ⟨εa, εc, εv, εd⟩ ⟨φb, φc, φv, φd⟩ hlow hlev
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨npq, npa, npb, npc⟩, ⟨nqa, nqb, nqc⟩, ⟨nab, nac⟩, nbc⟩ := hnd
  have αb := αv b hb (Ne.symm npb) (Ne.symm nqb) (Ne.symm nab)
  have αc := αv c hc (Ne.symm npc) (Ne.symm nqc) (Ne.symm nac)
  have βa := βv a ha (Ne.symm npa) (Ne.symm nqa) nab
  have βc := βv c hc (Ne.symm npc) (Ne.symm nqc) (Ne.symm nbc)
  have γq := γv q hq (Ne.symm npq) nqa nqc
  have γb := γv b hb (Ne.symm npb) (Ne.symm nab) nbc
  have δq := δv q hq (Ne.symm npq) nqb nqc
  have δa := δv a ha (Ne.symm npa) nab nac
  obtain ⟨hli, hco⟩ := exists_coords npq ⟨αp, αq, αa⟩ ⟨βp, βq, βb⟩ αb βa
  obtain ⟨X, Y, Z, hC⟩ := hco c
  have hC' : c = p + X • (q - p) + Z • (b - p) + Y • (a - p) := by rw [hC]; abel
  have hZ : 0 < Z := coord_pos αp αq αa αb αc hC
  have hY : 0 < Y := coord_pos βp βq βb βa βc hC'
  have hX : X < 0 := by
    have h := aff_comb γ p (q - p) a b X Y Z
    rw [← hC, add_sub_cancel, γp, γa, γc] at h
    have := mul_neg_of_pos_of_neg hZ γb
    exact neg_of_mul_pos_left (by linarith : 0 < X * γ q) γq.le
  have hk : -γ q * ε p < 0 := mul_neg_of_pos_of_neg (neg_pos.mpr γq) (εd.trans_le (εv q hq))
  have hl : -δ q * φ p < 0 := mul_neg_of_pos_of_neg (neg_pos.mpr δq) (φd.trans_le (φv q hq))
  -- each point below `γ` and not above `ε` is on the inner side
  have neg : ∀ {g e d d' : ℝ}, d' < d → e ≤ 0 → g < 0 → ∀ {t : ℝ}, t < 0 → (d - d') * g - t * e < 0 := fun hd he hg _ ht => by
    have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr hd) hg
    have h2 := mul_nonneg_of_nonpos_of_nonpos ht.le he
    linarith
  have eK := side_eq (ε := ε) γp γa εa hC
  rw [γc, εc, mul_zero, mul_zero, sub_zero] at eK
  have eL := side_eq (ε := φ) δp δb φb hC'
  rw [δc, φc, mul_zero, mul_zero, sub_zero] at eL
  have h1 : 1 < Y + Z := one_lt hk (neg εd (εv b hb) γb γq) hZ eK
  refine isLocallyRupert_of_inside hp hq ha hb hc hli hX hY hZ h1 hC (fun v hv vp vq va vb vc => ?_) hlow hlev
  obtain ⟨x, y, z, hx⟩ := hco v
  have hx' : v = p + x • (q - p) + z • (b - p) + y • (a - p) := by rw [hx]; abel
  refine exists_rep hx hC (coord_pos βp βq βb βa (βv v hv vp vq vb) hx') (coord_pos αp αq αa αb (αv v hv vp vq va) hx) hY hZ h1 ?_ ?_
  · refine side_neg hl hY eL ?_
    rw [side_eq δp δb φb hx']
    exact neg φd (φv v hv) (δv v hv vp vb vc) δq
  · refine side_neg hk hZ eK ?_
    rw [side_eq γp γa εa hx]
    exact neg εd (εv v hv) (γv v hv vp va vc) γq

/-- The equation of a plane through `a` parallel to `pq`, in coordinates. -/
theorem par_eq {p q a b v : ℝ³} {κ : ℝ³ →ᵃ[ℝ] ℝ} (κq : κ q = κ p) (κa : κ a = 0) {x y z : ℝ}
    (hv : v = p + x • (q - p) + y • (a - p) + z • (b - p)) : κ p * (1 - y - z) + z * κ b = κ v := by
  have h := aff_comb κ p (q - p) a b x y z
  rw [← hv, add_sub_cancel, κq, κa] at h
  rw [h]
  ring

/-- A falling and a rising face with a common edge `ac` give a plane parallel to `pq` that touches the solid only in this edge. -/
theorem exists_par {V : Finset ℝ³} {p q a c : ℝ³} {γ ε : ℝ³ →ᵃ[ℝ] ℝ} (hγ : γ a = 0 ∧ γ c = 0 ∧ γ q < γ p) (hε : ε a = 0 ∧ ε c = 0 ∧ ε p < ε q)
    (h : ∀ v ∈ V, γ v ≤ 0 ∧ ε v ≤ 0 ∧ (γ v = 0 → ε v = 0 → v = a ∨ v = c)) :
    ∃ κ : ℝ³ →ᵃ[ℝ] ℝ, κ q = κ p ∧ κ a = 0 ∧ κ c = 0 ∧ ∀ v ∈ V, v ≠ a → v ≠ c → κ v < 0 := by
  have e : ∀ v, ((ε q - ε p) • γ + (γ p - γ q) • ε) v = (ε q - ε p) * γ v + (γ p - γ q) * ε v := fun v => by simp
  refine ⟨(ε q - ε p) • γ + (γ p - γ q) • ε, ?_, ?_, ?_, fun v hv va vc => ?_⟩
  · rw [e, e]; ring
  · rw [e, hγ.1, hε.1]; ring
  · rw [e, hγ.2.1, hε.2.1]; ring
  · rw [e]
    obtain ⟨h1, h2, h3⟩ := h v hv
    have a1 := sub_pos.mpr hε.2.2
    have a2 := sub_pos.mpr hγ.2.2
    rcases h1.lt_or_eq with g | g
    · linarith [mul_neg_of_pos_of_neg a1 g, mul_nonpos_of_nonneg_of_nonpos a2.le h2]
    · have g' : ε v < 0 := h2.lt_of_ne fun g' => (h3 g g').elim va vc
      linarith [mul_neg_of_pos_of_neg a2 g', mul_nonpos_of_nonneg_of_nonpos a1.le h1]

theorem _root_.MinimalityExtra.edgeWithQuadrilateralShadowIsLocallyRupert : EdgeWithQuadrilateralShadowIsLocallyRupert := by
  intro V p q a b c α β γ δ ε φ hp hq ha hb hc hnd ⟨αp, αq, αa, αv⟩ ⟨βp, βq, βb, βv⟩ hγ hε hac hδ hφ hbc hlow hhigh hlev
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨npq, npa, npb, npc⟩, ⟨nqa, nqb, nqc⟩, ⟨nab, nac⟩, nbc⟩ := hnd
  have αb := αv b hb (Ne.symm npb) (Ne.symm nqb) (Ne.symm nab)
  have αc := αv c hc (Ne.symm npc) (Ne.symm nqc) (Ne.symm nac)
  have βa := βv a ha (Ne.symm npa) (Ne.symm nqa) nab
  have βc := βv c hc (Ne.symm npc) (Ne.symm nqc) (Ne.symm nbc)
  obtain ⟨κ, κq, κa, κc, κv⟩ := exists_par hγ hε hac
  obtain ⟨l, lq, lb, lc, lv⟩ := exists_par hδ hφ hbc
  obtain ⟨hli, hco⟩ := exists_coords npq ⟨αp, αq, αa⟩ ⟨βp, βq, βb⟩ αb βa
  obtain ⟨hli', -⟩ := exists_coords (Ne.symm npq) ⟨αq, αp, αa⟩ ⟨βq, βp, βb⟩ αb βa
  obtain ⟨X, Y, Z, hC⟩ := hco c
  have hC' : c = p + X • (q - p) + Z • (b - p) + Y • (a - p) := by rw [hC]; abel
  have hZ : 0 < Z := coord_pos αp αq αa αb αc hC
  have hY : 0 < Y := coord_pos βp βq βb βa βc hC'
  have eK := par_eq κq κa hC
  rw [κc] at eK
  have eL := par_eq lq lb hC'
  rw [lc] at eL
  have hk := κv p hp npa npc
  have hl := lv p hp npb npc
  have h1 : 1 < Y + Z := one_lt hk (κv b hb (Ne.symm nab) nbc) hZ eK
  have inside : ∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → v ≠ b → v ≠ c → ∃ x w₀ w₁ w₂ w₃ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
      w₀ + w₁ + w₂ + w₃ = 1 ∧ v + x • (q - p) = w₀ • p + w₁ • a + w₂ • c + w₃ • b := by
    intro v hv vp vq va vb vc
    obtain ⟨x, y, z, hx⟩ := hco v
    have hx' : v = p + x • (q - p) + z • (b - p) + y • (a - p) := by rw [hx]; abel
    refine exists_rep hx hC (coord_pos βp βq βb βa (βv v hv vp vq vb) hx') (coord_pos αp αq αa αb (αv v hv vp vq va) hx) hY hZ h1 ?_ ?_
    · refine side_neg hl hY eL ?_
      rw [par_eq lq lb hx']
      exact lv v hv vb vc
    · refine side_neg hk hZ eK ?_
      rw [par_eq κq κa hx]
      exact κv v hv va vc
  rcases lt_or_ge X 0 with hX | hX
  · exact isLocallyRupert_of_inside hp hq ha hb hc hli hX hY hZ h1 hC inside hlow hlev
  · -- `ab` does not pass above `pc`: exchange `p` and `q`
    have n : ∀ w : ℝ³, ⟪w, p - q⟫ = -⟪w, q - p⟫ := fun w => by rw [← inner_neg_right, neg_sub]
    refine isLocallyRupert_of_inside (X := 1 - X - Y - Z) hq hp ha hb hc hli' (by linarith) hY hZ h1 ?_ (fun v hv vq vp va vb vc => ?_) ?_ ?_
    · nth_rw 1 [hC]
      module
    · obtain ⟨x, w₀, w₁, w₂, w₃, k0, k1, k2, k3, hw, e⟩ := inside v hv vp vq va vb vc
      refine ⟨-(x + w₀), w₀, w₁, w₂, w₃, k0, k1, k2, k3, hw, ?_⟩
      rw [eq_sub_of_add_eq e]
      module
    · rw [n, n, n, n, min_neg_neg, max_neg_neg]
      exact neg_lt_neg hhigh
    · rwa [n, n, neg_eq_zero, neg_eq_zero]

end Minimality.RisingFaces
