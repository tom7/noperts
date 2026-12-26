module

public import CompactSeptopert.LocalCover
public import CompactSeptopert.LocalCert
public import CompactSeptopert.Nbhd

@[expose] public section

/-!
# The five neighbourhoods

`localOK : ∀ k, LocalOK k`: the charts cover the neighbourhoods of the special views.
-/

namespace CompactSeptopert.Local

attribute [local instance] septopert

open scoped Matrix

theorem view_ne (p q : ℝ) : (![1, p, q] : Fin 3 → ℝ) ≠ 0 := fun h => by have := congrFun h 0; simp at this

theorem low16 {x : ℝ} (h : |x| ≤ 1) : ((-16 : ℤ) : ℝ) ≤ 16 * x := by have := (abs_le.mp h).1; push_cast; linarith

theorem sg_one {f : Fin 2} {s y : ℝ} (hs : 0 < s) (h : y = s * sg f) (hy : 0 ≤ y) : f = 0 := by
  fin_cases f
  · rfl
  · exfalso; simp [sg] at h; linarith

/-- (G) -/
theorem local_G : LocalOK 4 := by
  intro p q w _ _ _ hc hN
  obtain ⟨⟨hp, hq⟩, w0, w1, w2⟩ := nbhd_G.mp hN
  rw [abs_le] at w0 w1 w2
  refine point_good (S := specG) (a := -16) (h0 := 1) (D0 := 16) (σ := 1 / 16) (by decide) (by decide) rfl (by norm_num) (view_ne p q) hc (α := 11) (by norm_num)
    (y1 := p - 4 / 11) (y2 := q + 3 / 11) (Z0 := 2 * w 0) (Z1 := 2 * w 1) (Z2 := 2 * w 2) ?_ ?_ hp hq ?_ ?_ ?_ (by simp [specG])
    (fun s x _ hx _ => low16 hx) cG_1.all ?_ ?_
  · funext j; fin_cases j <;> simp [specG, IV.R] <;> ring
  · funext j; fin_cases j <;> simp [specG, IV.R, Spec.Zw]
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · show |_| ≤ (1 / 16 : ℝ) ^ (0 + 1); rw [abs_le]; constructor <;> linarith
  · intro f s x _ _ _ _ _ i e
    fin_cases f
    · exact cG_20.all i e
    · exact cG_21.all i e
  · intro f s x _ _ _ _ _ _ i e _ _ _ _ _ _ _ _ _
    left; fin_cases f
    · exact cG_22.all i e
    · exact cG_23.all i e

/-- (M) -/
theorem local_M : LocalOK 0 := by
  intro p q w hq1 _ _ hc hN
  obtain ⟨⟨hp, hq⟩, w1, w0, w2⟩ := nbhd_M.mp hN
  rw [abs_le] at w0 w1 w2
  refine point_good (S := specM) (a := -16) (h0 := 1) (D0 := 4) (σ := 1 / 4) (by decide) (by decide) rfl (by norm_num) (view_ne p q) hc (α := 1) one_ne_zero
    (y1 := p) (y2 := q + 1) (Z0 := 2 * w 1) (Z1 := w 0 + w 2) (Z2 := (w 0 - w 2) / 4) ?_ ?_ hp hq ?_ ?_ ?_ ?_
    (fun s x _ hx _ => low16 hx) cM_1.all ?_ ?_
  · funext j; fin_cases j <;> simp [specM, IV.R]
  · funext j; fin_cases j <;> simp [specM, IV.R, Spec.Zw] <;> ring
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · show |_| ≤ (1 / 4 : ℝ) ^ (1 + 1); rw [abs_le]; constructor <;> linarith
  · simp [specM]; linarith
  · intro f s x _ _ _ _ _ i e
    fin_cases f
    · exact cM_20.all i e
    · exact cM_21.all i e
  · intro f s x hs _ _ _ _ h2 i e _ _ _ _ _ _ _ _ _
    left
    rw [sg_one hs h2 (by linarith)]
    exact cM_22.all i e

/-- (A): two wedges, `t₁ ≤ t₂` and `t₂ ≤ t₁`, for the view `α ((1, 1, 1) + t₁ (1, -1, 0) + t₂ (1, 1, -2))`. -/
theorem local_A : LocalOK 1 := by
  intro p q w _ hqp hp1 hc hN
  obtain ⟨⟨h1, h2⟩, w0, w1, w2⟩ := nbhd_A.mp hN
  rw [abs_le] at w0 w1 w2 h1 h2
  obtain ⟨β, hβ⟩ : ∃ β, β = (1 + p + q) / 3 := ⟨_, rfl⟩
  rw [← hβ] at h1 h2
  have hβ0 : 0 < β := by
    rcases lt_or_ge 0 β with h | h
    · exact h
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
    intro y1 y2 h1 h2 s x hs _ h
    have : 0 ≤ s * x := by rcases h with h | h <;> rw [← h] <;> assumption
    have := nonneg_of_mul_nonneg_right this hs
    push_cast; linarith
  rcases le_total t1 t2 with h | h
  · have y1 : 0 ≤ t2 - t1 := by linarith
    refine point_good (S := specA1) (a := 0) (h0 := 1) (D0 := 16) (σ := 1 / 16) (by decide) (by decide) rfl (by norm_num) (view_ne p q) hc (α := β⁻¹)
      (inv_ne_zero hβ0.ne') (y1 := t2 - t1) (y2 := t1) (Z0 := (w 0 - w 1) / 2) (Z1 := (w 0 + w 1 - 2 * w 2) / 6) (Z2 := (w 0 + w 1 + w 2) / 3)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [specA1]) (hlow y1 a1) cA1_1.all ?_ ?_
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
      rw [sg_one hs f1 y1]; exact cA1_20.all i e
    · intro f s x hs _ _ _ _ f2 i e _ _ _ _ _ _ _ _ _
      left; rw [sg_one hs f2 a1]; exact cA1_22.all i e
  · have y1 : 0 ≤ (3 * t2 - t1) / 2 := by linarith
    have y2 : 0 ≤ 4 / 3 * (t1 - t2) := by linarith
    refine point_good (S := specA2) (a := 0) (h0 := 1) (D0 := 16) (σ := 1 / 16) (by decide) (by decide) rfl (by norm_num) (view_ne p q) hc (α := 4 * β⁻¹)
      (mul_ne_zero (by norm_num) (inv_ne_zero hβ0.ne')) (y1 := (3 * t2 - t1) / 2) (y2 := 4 / 3 * (t1 - t2)) (Z0 := (w 0 - w 1) / 2)
      (Z1 := (w 0 + w 1 - 2 * w 2) / 6) (Z2 := (w 0 + w 1 + w 2) / 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [specA2]) (hlow y1 y2) cA2_1.all ?_ ?_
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
      rw [sg_one hs f1 y1]; exact cA2_20.all i e
    · intro f s x hs _ _ _ _ f2 i e _ _ _ _ _ _ _ _ _
      left; rw [sg_one hs f2 y2]; exact cA2_22.all i e

/-- (P) -/
theorem local_P : LocalOK 3 := by
  intro p q w _ _ _ hc hN
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, w0, w1, w2⟩ := nbhd_P.mp hN
  rw [abs_le] at h3
  obtain ⟨β, hβ⟩ : ∃ β, β = (2 + p) / 5 := ⟨_, rfl⟩
  rw [← hβ] at h1 h2 h3
  have hβ0 : 0 < β := by linarith [h3.1, h3.2]
  have e1 : β * ((-1 + 2 * p + 5 * q) / 30 / β) = (-1 + 2 * p + 5 * q) / 30 := by field_simp
  have e2 : β * ((1 - 2 * p + q) / 6 / β) = (1 - 2 * p + q) / 6 := by field_simp
  refine curve_good (S := specP) (h0 := 4) (D0 := 64) (D1 := 256) (t0 := -8) (t1 := 32) (σ := 1 / 16) (by decide) rfl rfl (by norm_num) (view_ne p q) hc (α := β⁻¹)
    (inv_ne_zero hβ0.ne') (t := (-1 + 2 * p + 5 * q) / 30 / β) (y := (1 - 2 * p + q) / 6 / β) (Z0 := w 0) (Z1 := w 1) (Z2 := w 2) ?_ ?_ ?_ ?_ w0 w1 w2
    (by simp [specP]) (fun i e _ => cP_1.all i e) ?_
  · rw [eq_inv_smul_iff₀ hβ0.ne']
    generalize (-1 + 2 * p + 5 * q) / 30 / β = t at e1 ⊢
    generalize (1 - 2 * p + q) / 6 / β = y at e2 ⊢
    funext j; fin_cases j
    · simp [specP, IV.R]; linear_combination -e1 + e2 + 2 * hβ
    · simp [specP, IV.R]; linear_combination 2 * e1 - 2 * e2 + hβ
    · simp [specP, IV.R]; linear_combination 5 * e1 + e2
  · funext j; fin_cases j <;> simp [specP, IV.R, Spec.Zw]
  · push_cast
    constructor
    · rw [← div_le_iff₀' (by norm_num), le_div_iff₀ hβ0]; linarith
    · rw [← le_div_iff₀' (by norm_num), div_le_iff₀ hβ0]; linarith
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ hβ0]; linarith [h3.1]
    · rw [div_le_iff₀ hβ0]; linarith [h3.2]
  · intro f i e _
    fin_cases f
    · exact cP_20.all i e
    · exact cP_21.all i e

theorem view_R (p q : ℝ) : specR.e.R + (-q) • specR.B2.R + p • specR.B1.R = (1 : ℝ) • ![1, p, q] := by
  funext j; fin_cases j <;> simp [specR, IV.R]

/-- The charts `R0`: near `(1, 0, 0)`, where the largest component of the rotation is `-z`. -/
theorem corner_U {p q : ℝ} {w : Fin 3 → ℝ} (hqp : q ≤ p) (hq : -1 / 8 ≤ q ∧ q ≤ 0) (hp : |p| ≤ 1 / 8) (hc : Cell ![1, p, q] 1 w) {ρ a b : ℝ} (hρ : 0 < ρ)
    (hρ8 : ρ ≤ 1 / 8) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (w0 : 2 * w 0 = ρ * a) (w1 : 2 * w 1 = ρ * b) (w2 : 2 * w 2 = -ρ) : Good ![1, p, q] 1 w := by
  have hu : ∀ j, |(![a, b, -1] : Fin 3 → ℝ) j| ≤ 1 := by intro j; fin_cases j <;> simp [ha, hb]
  have hi : (![a, b, -1] : Fin 3 → ℝ) 2 = sg (1 : Fin 2) := by simp [sg]
  have cR : ∀ c ∈ specR.cham, 0 ≤ (c.1 : ℝ) * -q + c.2 * p := by simp [specR]; linarith
  have hw : specR.w ρ ![a, b, -1] = (specR.q : ℝ) • w := by
    funext j; fin_cases j
    · simp [specR, IV.R, Spec.w]; linear_combination -w0
    · simp [specR, IV.R, Spec.w]; linear_combination -w1
    · simp [specR, IV.R, Spec.w]; linear_combination -w2
  have b1 : ((0 : ℤ) : ℝ) ≤ specR.den.x1 * -q ∧ (specR.den.x1 : ℝ) * -q ≤ ((1 : ℤ) : ℝ) := by
    show _ ≤ ((8 : ℕ) : ℝ) * _ ∧ ((8 : ℕ) : ℝ) * _ ≤ _; push_cast; constructor <;> linarith [hq.1, hq.2]
  have b0 : ∀ {s : ℝ}, s ≤ 1 / 8 → (specR.den.x0 : ℝ) * s ≤ ((1 : ℤ) : ℝ) := fun h => by
    show ((8 : ℕ) : ℝ) * _ ≤ _; push_cast; linarith
  by_cases h : |p| ≤ ρ
  · have hx : |p / ρ| ≤ 1 := by rw [abs_div, abs_of_pos hρ]; exact (div_le_one hρ).mpr h
    have hpρ : ρ * (p / ρ) = p := by field_simp
    refine cv1_good (S := specR) (i := 2) (e := 1) (by decide) (view_ne p q) hc one_ne_zero hu hi hρ (b0 hρ8) (cR0_1 5 (by decide)) (t := -q) (x := p / ρ) b1 ?_ ?_ ?_ hw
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
    refine cv2_good (S := specR) (i := 2) (e := 1) (f := f) (r := ρ / |p|) (by decide) (view_ne p q) hc one_ne_zero hu hi hp0 (b0 hp) hr (x := -q) b1
      (l2 := 0) (h2 := 16) ?_ ?_ ?_ (by rw [hpf]; exact view_R p q) (by rw [hpf]; exact cR)
    · show _ ≤ ((16 : ℕ) : ℝ) * _ ∧ ((16 : ℕ) : ℝ) * _ ≤ _
      push_cast; constructor <;> linarith
    · rw [← hw]
      have e : ρ / |p| * |p| = ρ := by field_simp
      funext j
      simp only [Spec.w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      show ρ / |p| * (|p| * _ * _ + |p| * _ * _ + |p| ^ (0 + 1) * _ * _ * _) = ρ * _ * _ + ρ * _ * _ + ρ ^ (0 + 1) * _ * _ * _
      rw [zero_add, pow_one, pow_one]
      linear_combination ((![a, b, -1] : Fin 3 → ℝ) 0 * specR.W0.R j + (![a, b, -1] : Fin 3 → ℝ) 1 * specR.W1.R j + specR.l * (![a, b, -1] : Fin 3 → ℝ) 2 * specR.W2.R j) * e
    · fin_cases f
      · exact cR0_20 5 (by decide)
      · exact cR0_21 5 (by decide)

/-- (arc and U) -/
theorem local_U : LocalOK 2 := by
  intro p q w _ hqp _ hc hN
  obtain ⟨⟨hp, hq1, hq2⟩, w0, w1, w2⟩ := nbhd_U.mp hN
  have dbl : ∀ {x : ℝ}, |x| ≤ 1 / 16 → |2 * x| ≤ 1 / 8 := fun h => by rw [abs_le] at h ⊢; constructor <;> linarith
  have wR : specR.Zw (2 * w 0) (2 * w 1) (2 * w 2) = (specR.q : ℝ) • w := by
    funext j; fin_cases j <;> simp [specR, IV.R, Spec.Zw]
  have cR : ∀ c ∈ specR.cham, 0 ≤ (c.1 : ℝ) * -q + c.2 * p := by simp [specR]; linarith
  rcases le_total q (-1 / 8) with hq | hq
  · refine curve_good (S := specR) (h0 := 1) (D0 := 8) (D1 := 8) (t0 := 1) (t1 := 3) (σ := 1 / 8) (by decide) rfl rfl (by norm_num) (view_ne p q) hc one_ne_zero
      (view_R p q) wR (by push_cast; constructor <;> linarith) hp (dbl w0) (dbl w1) (dbl w2) cR (fun i e _ => cR_1.all i e) ?_
    intro f i e _
    fin_cases f
    · exact cR_20.all i e
    · exact cR_21.all i e
  · have hq' : |q| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, hq2⟩
    refine point_good (S := specU) (a := -16) (h0 := 1) (D0 := 8) (σ := 1 / 8) (by decide) (by decide) rfl (by norm_num) (view_ne p q) hc (α := 1) one_ne_zero
      (y1 := p) (y2 := q) (Z0 := 2 * w 1) (Z1 := 2 * w 2) (Z2 := w 0 / 4) ?_ ?_ hp hq' (dbl w1) (dbl w2) ?_ ?_ (fun s x _ hx _ => low16 hx) cU_1.all ?_ ?_
    · funext j; fin_cases j <;> simp [specU, IV.R]
    · funext j; fin_cases j <;> simp [specU, IV.R, Spec.Zw]; ring
    · rw [abs_le] at w0; show |_| ≤ (1 / 8 : ℝ) ^ (1 + 1); rw [abs_le]; constructor <;> linarith
    · simp [specU]; linarith
    · intro f s x hs hx f3 f1 f2 i e
      fin_cases f
      · exact cU_20.all i e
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
        refine corner_U hqp ⟨hq, by simp [sg] at f2; linarith⟩ hp hc hsr hsr8 (a := 8 * s * u 2) (b := u 0) ?_ (hu 0) ?_ g0 (by rw [g1, hu1]; ring)
        · rw [abs_mul, abs_of_pos (by positivity)]
          have := hu 2; have := abs_nonneg (u 2); nlinarith
        · have g2 : w 0 / 4 = s ^ (1 + 1) * r * u 2 := g2
          linear_combination 8 * g2
      · left; exact cU_23 _ ((by decide : ∀ (i : Fin 3) (e : Fin 2), ¬(i = 1 ∧ e = 1) → 2 * (i : ℕ) + e ∈ [0, 1, 2, 4, 5]) i e hie)

theorem localOK (k : Fin 5) : LocalOK k := by
  fin_cases k
  · exact local_M
  · exact local_A
  · exact local_U
  · exact local_P
  · exact local_G

end CompactSeptopert.Local

end
