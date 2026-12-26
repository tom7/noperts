module

public import Compact.LocalCover
public import Compact.SpecialCharts

@[expose] public section

/-!
# The regions of the special views are correct

For each region of `SpecialCharts.lean`: if the tests succeed, the identity is the only fit in the region, also with contact.
-/

namespace Compact.Local

open scoped Matrix

/-! ### The regions in the usual form -/

section
variable {p q : ℝ} {w : Fin 3 → ℝ}

theorem inRegion_M : InRegion regionM p q w ↔ (|p| ≤ 1 / 4 ∧ |q + 1| ≤ 1 / 4) ∧ |w 1| ≤ 1 / 8 ∧ |(w 0 + w 2) / 2| ≤ 1 / 8 ∧ |(w 0 - w 2) / 2| ≤ 1 / 8 := by
  simp only [InRegion, regionM, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

/-- Here `(1 + p + q) / 3` is `α`. -/
theorem inRegion_A : InRegion regionA p q w ↔ (|(1 - p) / 2| ≤ (1 + p + q) / 3 / 16 ∧ |(1 + p - 2 * q) / 6| ≤ (1 + p + q) / 3 / 16) ∧
      |(w 0 - w 1) / 2| ≤ 1 / 16 ∧ |(w 0 + w 1 - 2 * w 2) / 6| ≤ 1 / 16 ∧ |(w 0 + w 1 + w 2) / 3| ≤ 1 / 16 := by
  simp only [InRegion, regionA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

theorem inRegion_U : InRegion regionU p q w ↔ (|p| ≤ 1 / 8 ∧ -3 / 8 ≤ q ∧ q ≤ 1 / 8) ∧ |w 0| ≤ 1 / 16 ∧ |w 1| ≤ 1 / 16 ∧ |w 2| ≤ 1 / 16 := by
  simp only [InRegion, regionU, spin, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

theorem inRegion_corner : InRegion regionCorner p q w ↔ (|p| ≤ 1 / 8 ∧ |q| ≤ 1 / 8) ∧ |w 0| ≤ 1 / 16 ∧ |w 1| ≤ 1 / 16 ∧ |w 2| ≤ 1 / 16 := by
  simp only [InRegion, regionCorner, spin, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

end

/-! ### The regions are correct -/

variable {P : Solid}

theorem view_ne (p q : ℝ) : (![1, p, q] : Fin 3 → ℝ) ≠ 0 := fun h => by have := congrFun h 0; simp at this

theorem s3_low : (Symmetry.s3.low : ℝ) = -1 := by simp [Symmetry.s3]

theorem low16 {x : ℝ} (h : |x| ≤ 1) : ((-16 : ℤ) : ℝ) ≤ 16 * x := by have := (abs_le.mp h).1; push_cast; linarith

theorem sg_one {f : Fin 2} {s y : ℝ} (hs : 0 < s) (h : y = s * sg f) (hy : 0 ≤ y) : f = 0 := by
  fin_cases f
  · rfl
  · exfalso; simp [sg] at h; linarith

/-- (M) -/
theorem TestsM.regionOK (h : TestsM P) : RegionOK P.vert regionM := by
  intro p q w hd hc hN
  have hq1 := hd.low_q
  rw [s3_low] at hq1
  obtain ⟨⟨hp, hq⟩, w1, w0, w2⟩ := inRegion_M.mp hN
  rw [abs_le] at w0 w1 w2
  refine point_good (S := specM P) (a := -16) (h0 := 1) (D0 := 4) (σ := 1 / 4) (by simp [specM]) (by simp [specM]) rfl (by norm_num)
    (mirrorOK_some hc (v := (-1, 0, 1)) 1 (k := 1) (by simp [Symmetry.s3]) one_ne_zero rfl) (α := 1) one_ne_zero (y1 := p) (y2 := q + 1)
    (Z0 := 2 * w 1) (Z1 := w 0 + w 2) (Z2 := (w 0 - w 2) / 4) ?_ ?_ hp hq ?_ ?_ ?_ ?_
    (fun s x _ hx _ => low16 hx) h.c1.all ?_ ?_
  · funext j; fin_cases j <;> simp [specM, IV.R]
  · funext j; fin_cases j <;> simp [specM, IV.R, Spec.Zw] <;> ring
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · show |_| ≤ (1 / 4 : ℝ) ^ (1 + 1); rw [abs_le]; constructor <;> linarith
  · simp [specM]; linarith
  · intro f s x _ _ _ _ _ i e
    fin_cases f
    · exact h.c20.all i e
    · exact h.c21.all i e
  · intro f s x hs _ _ _ _ h2 i e _ _ _ _ _ _ _ _ _
    left
    rw [sg_one hs h2 (by linarith)]
    exact h.c22.all i e

/-- (A): two wedges, `t₁ ≤ t₂` and `t₂ ≤ t₁`, for the view `α ((1, 1, 1) + t₁ (1, -1, 0) + t₂ (1, 1, -2))`. -/
theorem TestsA.regionOK (h : TestsA P) : RegionOK P.vert regionA := by
  intro p q w hd hc hN
  have hqp := hd.sorted rfl
  have hp1 := hd.p_le
  obtain ⟨⟨h1, h2⟩, w0, w1, w2⟩ := inRegion_A.mp hN
  rw [abs_le] at w0 w1 w2 h1 h2
  obtain ⟨β, hβ⟩ : ∃ β, β = (1 + p + q) / 3 := ⟨_, rfl⟩
  rw [← hβ] at h1 h2
  have hβ0 : 0 < β := by
    rcases lt_or_ge 0 β with h0 | h0
    · exact h0
    · exfalso; linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = (1 - p) / 2 / β := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = (1 + p - 2 * q) / 6 / β := ⟨_, rfl⟩
  have e1 : β * t1 = (1 - p) / 2 := by rw [ht1]; field_simp
  have e2 : β * t2 = (1 + p - 2 * q) / 6 := by rw [ht2]; field_simp
  have a1 : 0 ≤ t1 := by rw [ht1]; exact div_nonneg (by linarith) hβ0.le
  have a2 : t1 ≤ 1 / 16 := by rw [ht1, div_le_iff₀ hβ0]; linarith
  have a3 : t2 ≤ 1 / 16 := by rw [ht2, div_le_iff₀ hβ0]; linarith
  have a4 : t1 ≤ 3 * t2 := by
    refine le_of_mul_le_mul_left ?_ hβ0
    rw [e1, show β * (3 * t2) = 3 * (β * t2) by ring, e2]; linarith
  have v0 : 1 = β * (1 + t1 + t2) := by rw [mul_add, mul_add, e1, e2]; linarith
  have v1 : p = β * (1 - t1 + t2) := by rw [mul_add, mul_sub, e1, e2]; linarith
  have v2 : q = β * (1 - 2 * t2) := by rw [mul_sub, show β * (2 * t2) = 2 * (β * t2) by ring, e2]; linarith
  have hlow : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → 0 ≤ y2 → ∀ s x : ℝ, 0 < s → |x| ≤ 1 → y1 = s * x ∨ y2 = s * x → ((0 : ℤ) : ℝ) ≤ 16 * x := by
    intro y1 y2 h1 h2 s x hs _ e
    have : 0 ≤ s * x := by rcases e with e | e <;> rw [← e] <;> assumption
    have := nonneg_of_mul_nonneg_right this hs
    push_cast; linarith
  rcases le_total t1 t2 with h12 | h12
  · have y1 : 0 ≤ t2 - t1 := by linarith
    refine point_good (S := specA1 P) (a := 0) (h0 := 1) (D0 := 16) (σ := 1 / 16) (by simp [specA1]) (by simp [specA1]) rfl (by norm_num) (mirrorOK_none rfl) (α := β⁻¹)
      (inv_ne_zero hβ0.ne') (y1 := t2 - t1) (y2 := t1) (Z0 := (w 0 - w 1) / 2) (Z1 := (w 0 + w 1 - 2 * w 2) / 6) (Z2 := (w 0 + w 1 + w 2) / 3)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [specA1]) (hlow y1 a1) h.a1.all ?_ ?_
    · rw [eq_inv_smul_iff₀ hβ0.ne']
      funext j; fin_cases j
      · simp [specA1, IV.R]; linear_combination -v0
      · simp [specA1, IV.R]; linear_combination -v1
      · simp [specA1, IV.R]; linear_combination -v2
    · funext j; fin_cases j <;> simp [specA1, IV.R, Spec.Zw] <;> ring
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · show |_| ≤ (1 / 16 : ℝ) ^ (0 + 1); rw [abs_le]; constructor <;> linarith
    · intro f s x hs _ _ f1 _ i e
      rw [sg_one hs f1 y1]; exact h.a20.all i e
    · intro f s x hs _ _ _ _ f2 i e _ _ _ _ _ _ _ _ _
      left; rw [sg_one hs f2 a1]; exact h.a22.all i e
  · have y1 : 0 ≤ (3 * t2 - t1) / 2 := by linarith
    have y2 : 0 ≤ 4 / 3 * (t1 - t2) := by linarith
    refine point_good (S := specA2 P) (a := 0) (h0 := 1) (D0 := 16) (σ := 1 / 16) (by simp [specA2]) (by simp [specA2]) rfl (by norm_num) (mirrorOK_none rfl) (α := 4 * β⁻¹)
      (mul_ne_zero (by norm_num) (inv_ne_zero hβ0.ne')) (y1 := (3 * t2 - t1) / 2) (y2 := 4 / 3 * (t1 - t2)) (Z0 := (w 0 - w 1) / 2)
      (Z1 := (w 0 + w 1 - 2 * w 2) / 6) (Z2 := (w 0 + w 1 + w 2) / 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [specA2]) (hlow y1 y2) h.b1.all ?_ ?_
    · rw [show (4 * β⁻¹) • (![1, p, q] : Fin 3 → ℝ) = β⁻¹ • ((4 : ℝ) • ![1, p, q]) by rw [smul_smul, mul_comm], eq_inv_smul_iff₀ hβ0.ne']
      funext j; fin_cases j
      · simp [specA2, IV.R]; linear_combination -4 * v0
      · simp [specA2, IV.R]; linear_combination -4 * v1
      · simp [specA2, IV.R]; linear_combination -4 * v2
    · funext j; fin_cases j <;> simp [specA2, IV.R, Spec.Zw] <;> ring
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · show |_| ≤ (1 / 16 : ℝ) ^ (0 + 1); rw [abs_le]; constructor <;> linarith
    · intro f s x hs _ _ f1 _ i e
      rw [sg_one hs f1 y1]; exact h.b20.all i e
    · intro f s x hs _ _ _ _ f2 i e _ _ _ _ _ _ _ _ _
      left; rw [sg_one hs f2 y2]; exact h.b22.all i e

theorem view_R (p q : ℝ) : (specR P).e.R + (-q) • (specR P).B2.R + p • (specR P).B1.R = (1 : ℝ) • ![1, p, q] := by
  funext j; fin_cases j <;> simp [specR, IV.R]

/-- The charts `R0`: near `(1, 0, 0)`, where the largest component of the rotation is `-z`. -/
theorem TestsCorner.arc_face (T : TestsCorner P) {p q : ℝ} {w : Fin 3 → ℝ} (hqp : q ≤ p) (hq : -1 / 8 ≤ q ∧ q ≤ 0) (hp : |p| ≤ 1 / 8) {ρ a b : ℝ} (hρ : 0 < ρ)
    (hρ8 : ρ ≤ 1 / 8) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (w0 : 2 * w 0 = ρ * a) (w1 : 2 * w 1 = ρ * b) (w2 : 2 * w 2 = -ρ) : Good P.vert ![1, p, q] 1 w := by
  have hu : ∀ j, |(![a, b, -1] : Fin 3 → ℝ) j| ≤ 1 := by intro j; fin_cases j <;> simp [ha, hb]
  have hi : (![a, b, -1] : Fin 3 → ℝ) 2 = sg (1 : Fin 2) := by simp [sg]
  have cR : ∀ c ∈ (specR P).cham, 0 ≤ (c.1 : ℝ) * -q + c.2 * p := by simp [specR]; linarith
  have hw : (specR P).w ρ ![a, b, -1] = ((specR P).q : ℝ) • w := by
    funext j; fin_cases j
    · simp [specR, IV.R, Spec.w]; linear_combination -w0
    · simp [specR, IV.R, Spec.w]; linear_combination -w1
    · simp [specR, IV.R, Spec.w]; linear_combination -w2
  have b1 : ((0 : ℤ) : ℝ) ≤ (specR P).den.x1 * -q ∧ ((specR P).den.x1 : ℝ) * -q ≤ ((1 : ℤ) : ℝ) := by
    show _ ≤ ((8 : ℕ) : ℝ) * _ ∧ ((8 : ℕ) : ℝ) * _ ≤ _; push_cast; constructor <;> linarith [hq.1, hq.2]
  have b0 : ∀ {s : ℝ}, s ≤ 1 / 8 → ((specR P).den.x0 : ℝ) * s ≤ ((1 : ℤ) : ℝ) := fun h => by
    show ((8 : ℕ) : ℝ) * _ ≤ _; push_cast; linarith
  by_cases h : |p| ≤ ρ
  · have hx : |p / ρ| ≤ 1 := by rw [abs_div, abs_of_pos hρ]; exact (div_le_one hρ).mpr h
    have hpρ : ρ * (p / ρ) = p := by field_simp
    refine cv1_good (S := specR P) (i := 2) (e := 1) (by simp [specR]) (mirrorOK_none rfl) one_ne_zero hu hi hρ (b0 hρ8) (T.corner1 5 (by decide)) (t := -q) (x := p / ρ) b1 ?_ ?_ ?_ hw
    · show _ ≤ ((16 : ℕ) : ℝ) * _ ∧ ((16 : ℕ) : ℝ) * _ ≤ _
      obtain ⟨h1, h2⟩ := abs_le.mp hx
      push_cast; constructor <;> linarith
    · rw [hpρ]; exact view_R p q
    · rw [hpρ]; exact cR
  · have hp0 : 0 < |p| := by linarith
    obtain ⟨f, hf⟩ := abs_eq_sg hp0 (a := p) rfl
    have hpf : |p| * sg f = p := by rw [← hf]; field_simp
    have hr : 0 < ρ / |p| := by positivity
    have hr1 : ρ / |p| ≤ 1 := (div_le_one hp0).mpr (by linarith)
    refine cv2_good (S := specR P) (i := 2) (e := 1) (f := f) (r := ρ / |p|) (by simp [specR]) (mirrorOK_none rfl) one_ne_zero hu hi hp0 (b0 hp) hr (x := -q) b1
      (l2 := 0) (h2 := 16) ?_ ?_ ?_ (by rw [hpf]; exact view_R p q) (by rw [hpf]; exact cR)
    · show _ ≤ ((16 : ℕ) : ℝ) * _ ∧ ((16 : ℕ) : ℝ) * _ ≤ _
      push_cast; constructor <;> linarith
    · rw [← hw]
      have e : ρ / |p| * |p| = ρ := by field_simp
      funext j
      simp only [Spec.w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      show ρ / |p| * (|p| * _ * _ + |p| * _ * _ + |p| ^ (0 + 1) * _ * _ * _) = ρ * _ * _ + ρ * _ * _ + ρ ^ (0 + 1) * _ * _ * _
      rw [zero_add, pow_one, pow_one]
      linear_combination ((![a, b, -1] : Fin 3 → ℝ) 0 * (specR P).W0.R j + (![a, b, -1] : Fin 3 → ℝ) 1 * (specR P).W1.R j + (specR P).l * (![a, b, -1] : Fin 3 → ℝ) 2 * (specR P).W2.R j) * e
    · fin_cases f
      · exact T.corner20 5 (by decide)
      · exact T.corner21 5 (by decide)

/-- (U) without the arc -/
theorem TestsCorner.regionOK (T : TestsCorner P) : RegionOK P.vert regionCorner := by
  intro p q w hd hc hN
  have hqp := hd.sorted rfl
  obtain ⟨⟨hp, hq⟩, w0, w1, w2⟩ := inRegion_corner.mp hN
  have dbl : ∀ {x : ℝ}, |x| ≤ 1 / 16 → |2 * x| ≤ 1 / 8 := fun h => by rw [abs_le] at h ⊢; constructor <;> linarith
  refine point_good (S := specU P) (a := -16) (h0 := 1) (D0 := 8) (σ := 1 / 8) (by simp [specU]) (by simp [specU]) rfl (by norm_num) (mirrorOK_none rfl) (α := 1) one_ne_zero
    (y1 := p) (y2 := q) (Z0 := 2 * w 1) (Z1 := 2 * w 2) (Z2 := w 0 / 4) ?_ ?_ hp hq (dbl w1) (dbl w2) ?_ ?_ (fun s x _ hx _ => low16 hx) T.c1.all ?_ ?_
  · funext j; fin_cases j <;> simp [specU, IV.R]
  · funext j; fin_cases j <;> simp [specU, IV.R, Spec.Zw]; ring
  · rw [abs_le] at w0; show |_| ≤ (1 / 8 : ℝ) ^ (1 + 1); rw [abs_le]; constructor <;> linarith
  · simp [specU]; linarith
  · intro f s x hs hx f3 f1 f2 i e
    fin_cases f
    · exact T.c20.all i e
    · -- `p = -s`, but `q ≤ p`
      exfalso
      have hx1 : |x| < 1 := f3.resolve_left (by decide)
      have := (abs_lt.mp hx1).1
      simp [sg] at f1
      nlinarith
  · intro f s x hs hs8 hx hx1 f1 f2 i e r u hr hr1 hu hi g0 g1 g2
    fin_cases f
    · -- `q = s`, but `q ≤ p`
      exfalso
      simp [sg] at f2
      nlinarith
    by_cases hie : i = 1 ∧ e = 1
    · right
      obtain ⟨rfl, rfl⟩ := hie
      have hu1 : u 1 = -1 := by rw [hi]; simp [sg]
      have hsr : 0 < s * r := by positivity
      have hsr8 : s * r ≤ 1 / 8 := by nlinarith
      refine T.arc_face hqp ⟨by linarith [(abs_le.mp hq).1], by simp [sg] at f2; linarith⟩ hp hsr hsr8 (a := 8 * s * u 2) (b := u 0) ?_ (hu 0) ?_ g0 (by rw [g1, hu1]; ring)
      · rw [abs_mul, abs_of_pos (by positivity)]
        have := hu 2; have := abs_nonneg (u 2); nlinarith
      · have g2 : w 0 / 4 = s ^ (1 + 1) * r * u 2 := g2
        linear_combination 8 * g2
    · left; exact T.c23 _ ((by decide : ∀ (i : Fin 3) (e : Fin 2), ¬(i = 1 ∧ e = 1) → 2 * (i : ℕ) + e ∈ [0, 1, 2, 4, 5]) i e hie)

/-- (U) and the arc -/
theorem TestsU.regionOK (T : TestsU P) : RegionOK P.vert regionU := by
  intro p q w hd hc hN
  obtain ⟨⟨hp, hq1, hq2⟩, w0, w1, w2⟩ := inRegion_U.mp hN
  rcases le_total q (-1 / 8) with hq | hq
  · have dbl : ∀ {x : ℝ}, |x| ≤ 1 / 16 → |2 * x| ≤ 1 / 8 := fun h => by rw [abs_le] at h ⊢; constructor <;> linarith
    have wR : (specR P).Zw (2 * w 0) (2 * w 1) (2 * w 2) = ((specR P).q : ℝ) • w := by
      funext j; fin_cases j <;> simp [specR, IV.R, Spec.Zw]
    have cR : ∀ c ∈ (specR P).cham, 0 ≤ (c.1 : ℝ) * -q + c.2 * p := by simp [specR]; linarith [hd.sorted rfl]
    refine curve_good (S := specR P) (h0 := 1) (D0 := 8) (D1 := 8) (t0 := 1) (t1 := 3) (σ := 1 / 8) (by simp [specR]) rfl rfl (by norm_num) (mirrorOK_none rfl) one_ne_zero
      (view_R p q) wR (by push_cast; constructor <;> linarith) hp (dbl w0) (dbl w1) (dbl w2) cR (fun i e _ => T.arc1.all i e) ?_
    intro f i e _
    fin_cases f
    · exact T.arc20.all i e
    · exact T.arc21.all i e
  · exact T.toTestsCorner.regionOK p q w hd hc (inRegion_corner.mpr ⟨⟨hp, abs_le.mpr ⟨by linarith, hq2⟩⟩, w0, w1, w2⟩)

/-! ### Other views and curves -/

/-- `n·v`, for a view. -/
def IV.dot (v : IV) (n : Fin 3 → ℝ) : ℝ := v.a0 * n 0 + v.a1 * n 1 + v.a2 * n 2

theorem row_dot (v w : IV) (c d : ℤ) (p q : ℝ) :
    ((v.row c d w).1 : ℝ) + (v.row c d w).2.1 * p + (v.row c d w).2.2 * q = c * v.dot ![1, p, q] + d * w.dot ![1, p, q] := by
  simp [IV.row, IV.dot]; ring

/-- The coordinates of a view with `n·a₀ ≥ 0`. -/
theorem Frame.coordinates {F : Frame} (hF : F.Pos) {n : Fin 3 → ℝ} (hn : n ≠ 0) (h0 : 0 ≤ F.a0.dot n)
    (h : F.a0.dot n = 0 → F.a1.dot n = 0 ∧ F.a2.dot n = 0) :
    ∃ α y1 y2 : ℝ, α ≠ 0 ∧ 0 < F.a0.dot n ∧ F.e.R + y1 • F.B1.R + y2 • F.B2.R = α • n ∧ F.a1.dot n = y1 * F.a0.dot n ∧ F.a2.dot n = y2 * F.a0.dot n := by
  obtain ⟨D, hD⟩ : ∃ D, D = (F.e.a0 : ℝ) * F.a0.a0 + F.e.a1 * F.a0.a1 + F.e.a2 * F.a0.a2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; exact_mod_cast hF
  have cramer : F.a0.dot n • F.e.R + F.a1.dot n • F.B1.R + F.a2.dot n • F.B2.R = D • n := by
    subst hD
    funext j; fin_cases j <;> simp [IV.dot, IV.R, Frame.a0, Frame.a1, Frame.a2, IV.cross] <;> ring
  have pos : 0 < F.a0.dot n := h0.lt_of_ne fun h1 => hn <| by
    obtain ⟨h2, h3⟩ := h h1.symm
    rw [← h1, h2, h3] at cramer
    simpa [hD0.ne'] using cramer.symm
  refine ⟨D / F.a0.dot n, F.a1.dot n / F.a0.dot n, F.a2.dot n / F.a0.dot n, (div_pos hD0 pos).ne', pos, ?_, by field_simp, by field_simp⟩
  refine smul_right_injective _ pos.ne' ?_
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ pos.ne']
  exact cramer

/-- The rotations, multiplied by `q`. -/
theorem spin_le {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {w : Fin 3 → ℝ}
    (h : ∀ x ∈ spin (q * k), |(x.1 : ℝ) * w 0 + x.2.1 * w 1 + x.2.2.1 * w 2| ≤ x.2.2.2) (i : Fin 3) : |q * w i| ≤ 1 / k := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [spin, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  have e : |(q * k : ℝ) * w i| ≤ 1 := by fin_cases i <;> [simpa using h.1; simpa using h.2.1; simpa using h.2.2]
  rw [le_div_iff₀ hk', ← abs_of_pos hk', ← abs_mul]
  convert e using 2; ring

theorem Frame.spec_w (F : Frame) (P : Solid) (q : ℕ) (den : V5 ℕ) (w : Fin 3 → ℝ) :
    (F.spec P q den).Zw (q * w 0) (q * w 1) (q * w 2) = ((F.spec P q den).q : ℝ) • w := by
  funext j; fin_cases j <;> simp [Frame.spec, IV.R, Spec.Zw]

theorem abs_le_of_mul {y a : ℝ} {k : ℕ} (hk : 0 < k) (ha : 0 < a) (h1 : 0 ≤ a - k * (y * a)) (h2 : 0 ≤ a + k * (y * a)) : |y| ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk', ← abs_of_pos hk', ← abs_mul, abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ ha <;> linarith

/-- **A special view.** -/
theorem Point.Tests.regionOK {V : Point} {S : Symmetry} (h : V.Tests P) (hV : V.Pos ∧ 0 < V.k := by decide) : RegionOK P.vert V.region S := by
  intro p q w _ _ ⟨hv, hw⟩
  have hk' : (0 : ℝ) < V.k := by exact_mod_cast hV.2
  simp only [Point.region, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, row_dot] at hv
  push_cast at hv
  obtain ⟨h1, h2, h3, h4⟩ := hv
  obtain ⟨α, y1, y2, hα, ha, hn, e1, e2⟩ := V.coordinates hV.1 (view_ne p q) (by linarith) fun h0 => by
    rw [h0] at h1 h2 h3 h4
    constructor <;> refine (mul_eq_zero.mp (le_antisymm ?_ ?_)).resolve_left hk'.ne' <;> linarith
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  have s := spin_le two_pos hV.2 hw.1
  refine point_good (S := V.charts P) (a := -16) (h0 := 1) (D0 := V.k) (σ := 1 / V.k) two_pos (Nat.zero_le _) rfl
    (by rw [mul_one_div_cancel hk'.ne']; simp) (mirrorOK_none rfl) hα hn
    (V.spec_w P 2 _ w) (abs_le_of_mul hV.2 ha (by linarith) (by linarith)) (abs_le_of_mul hV.2 ha (by linarith) (by linarith))
    (s 0) (s 1) (by simpa [Point.charts, Frame.spec] using s 2)
    (by simp [Point.charts, Frame.spec]) (fun s x _ hx _ => low16 hx) h.c1.all ?_ ?_
  · intro f s x _ _ _ _ _ i e
    fin_cases f
    · exact h.c20.all i e
    · exact h.c21.all i e
  · intro f s x _ _ _ _ _ _ i e _ _ _ _ _ _ _ _ _
    left; fin_cases f
    · exact h.c22.all i e
    · exact h.c23.all i e

/-- **A curve of special views.** -/
theorem Curve.Tests.regionOK {V : Curve} {S : Symmetry} (h : V.Tests P) (hV : V.Pos ∧ 0 < V.k ∧ 0 < V.q ∧ 0 < V.d := by decide) : RegionOK P.vert V.region S := by
  intro p q w _ _ ⟨hv, hw⟩
  have hk' : (0 : ℝ) < V.k := by exact_mod_cast hV.2.1
  have hd' : (0 : ℝ) < V.d := by exact_mod_cast hV.2.2.2
  simp only [Curve.region, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, row_dot] at hv
  push_cast at hv
  obtain ⟨h1, h2, h3, h4⟩ := hv
  obtain ⟨α, y, t, hα, ha, hn, e1, e2⟩ := V.coordinates hV.1 (view_ne p q) (by linarith) fun h0 => by
    rw [h0] at h1 h2 h3 h4
    constructor
    · refine (mul_eq_zero.mp (le_antisymm ?_ ?_)).resolve_left hk'.ne' <;> linarith
    · refine (mul_eq_zero.mp (le_antisymm ?_ ?_)).resolve_left hd'.ne' <;> linarith
  rw [e1] at h3 h4
  rw [e2] at h1 h2
  have s := spin_le hV.2.2.1 hV.2.1 hw.1
  refine curve_good (S := V.charts P) (h0 := 1) (D0 := V.k) (D1 := V.d) (t0 := V.t0) (t1 := V.t1) (σ := 1 / V.k) hV.2.2.1 rfl rfl
    (by rw [mul_one_div_cancel hk'.ne']; simp) (mirrorOK_none rfl) hα ((add_right_comm _ _ _).trans hn) (V.spec_w P V.q _ w) ⟨le_of_mul_le_mul_right ?_ ha, le_of_mul_le_mul_right ?_ ha⟩
    (abs_le_of_mul hV.2.1 ha (by linarith) (by linarith)) (s 0) (s 1) (s 2) (by simp [Curve.charts, Frame.spec]) (fun i e _ => h.c1.all i e) ?_
  · linarith
  · linarith
  · intro f i e _
    fin_cases f
    · exact h.c20.all i e
    · exact h.c21.all i e

end Compact.Local

end
