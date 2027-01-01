module

public import MinimalityExtra.TricappedInequalities.CornerOne.Numbers
public import MinimalityExtra.TricappedInequalities.CornerOne.FirstCase
public import MinimalityExtra.TricappedInequalities.CornerOne.Certificate1
public import MinimalityExtra.TricappedInequalities.CornerOne.Certificate2

/-!
# The corner `1` above the cap `5`: the polynomials are not negative

Every shape is in the image of one of the charts, and the divisions in `CornerOne.Certificate1`, `CornerOne.Certificate2` give the signs.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCornerOne

open KroneckerFiveBox

/-- The values of the letters. -/
def letters (q r s a D t w x : ℝ) : Le → ℝ
  | .q => q
  | .r => r
  | .s => s
  | .a => a
  | .D => D
  | .t => t
  | .w => w
  | .x => x

/-- The numbers are in the image of a chart, at a point with the given first coordinate. -/
def Charted (t : Pol Ix) (σ : Le → Fr) (w : ℝ) (y : Le → ℝ) : Prop :=
  ∃ v : Ix → ℝ, v .a = w ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ 0 < (v1 - t).val v ∧ ∀ i, (σ i).Is (v1 - t) v (y i)

theorem pick_nums {t : Pol Ix} {σ : Le → Fr} {v : Ix → ℝ} {y : Le → ℝ} (s0 : 0 < (v1 - t).val v) (h : ∀ i, (σ i).Is (v1 - t) v (y i)) :
    ∀ (l : List (Pol Le)) (k : ℕ), 0 ≤ (pick (nums t σ l) k).val v → ∃ e ∈ l, 0 ≤ e.val y
  | [], k, h0 => by
    have : (pick (nums t σ []) k).val v = -1 := by simp [nums, pick, Pol.val]
    rw [this] at h0; norm_num at h0
  | e :: l, 0, h0 => ⟨e, List.mem_cons_self, (Pol.fr_val h e).nonneg s0 h0⟩
  | e :: l, k + 1, h0 => by
    obtain ⟨f, hf, h1⟩ := pick_nums s0 h l k h0
    exact ⟨f, List.mem_cons_of_mem _ hf, h1⟩

/-- The division of a box gives a sign. -/
theorem Charted.sign {t : Pol Ix} {σ : Le → Fr} {w : ℝ} {y : Le → ℝ} (H : Charted t σ w y) {T : Tree} {l : List (Pol Le)} {m p : ℕ}
    (h : T.check (nums t σ l) ⟨⟨m, 0, 0, 0, 0⟩, ⟨p, 1, 1, 1, 1⟩⟩ = true) (p0 : 0 < p) (h1 : (m : ℝ) ≤ p * w) (h2 : p * w ≤ m + 1) : ∃ e ∈ l,
        0 ≤ e.val y := by
  obtain ⟨v, rfl, hv, s0, hy⟩ := H
  obtain ⟨k, hk⟩ := T.sound _ h (x := v) fun i => by
    cases i
    · exact ⟨p0, h1, h2⟩
    all_goals simpa [Five.get] using hv _
  exact pick_nums s0 hy l k hk

namespace Shape

variable {p q r s D t a b w x h P J G M c L S N K₀ Fz : ℝ} (H : Shape p q r s D t a b w x h P J G M c L S N K₀ Fz)
include H

/-! ### The charts -/

/-- The point with given coordinates. -/
theorem charted {τ : Pol Ix} {D' q' x' : Fr} {ξ l f : ℝ} (hξ : 0 ≤ ξ ∧ ξ ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (hv : ∀ v : Ix → ℝ, v .a = w → v .b = ξ → v .c = l → v .d = a / t → v .e = f → τ.val v = t ∧ (τ.val v = t → D'.Is (v1 - τ) v D ∧
        q'.Is (v1 - τ) v q ∧ x'.Is (v1 - τ) v x)) :
    Charted τ (chart τ D' q' x') w (letters q r s a D t w x) := by
  obtain ⟨v, va, vb, vc, vd, ve⟩ : ∃ v : Ix → ℝ, v .a = w ∧ v .b = ξ ∧ v .c = l ∧ v .d = a / t ∧ v .e = f :=
    ⟨fun | .a => w | .b => ξ | .c => l | .d => a / t | .e => f, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ht, hh⟩ := hv v va vb vc vd ve
  obtain ⟨h1, h2, h3⟩ := hh ht
  have hs : (v1 - τ).val v = s := by rw [Pol.val_sub, ht, H.ht]; simp [v1, Pol.val]
  refine ⟨v, va, fun i => ?_, by rw [hs]; exact H.s0, fun i => ?_⟩
  · cases i
    · rw [va]; exact ⟨H.w0.le, by linarith [H.hw, H.r0]⟩
    · rw [vb]; exact hξ
    · rw [vc]; exact hl
    · rw [vd]; exact ⟨(div_pos H.a0 H.t0).le, ((div_lt_one H.t0).2 H.at').le⟩
    · rw [ve]; exact hf
  · cases i
    · exact h2
    · simp [chart, letters, Fr.Is, vr, v1, vw, Pol.val_sub, Pol.val_num, Pol.val_var, va, H.hw]
    · simpa [chart, letters, Fr.Is] using hs
    · simp [chart, letters, Fr.Is, vg, Pol.val_mul, Pol.val_var, vd, ht, div_mul_cancel₀ _ H.t0.ne']
    · exact h1
    · simpa [chart, letters, Fr.Is] using ht
    · simp [chart, letters, Fr.Is, vw, Pol.val_var, va]
    · exact h3

/-- The slack of the wall. -/
theorem slack (rD : r ≤ D) : ∃ f, (0 ≤ f ∧ f ≤ 1) ∧ s * D = r * s + f * (a * r + p * t * w) := by
  have n0 : 0 < a * r + p * t * w := add_pos (mul_pos H.a0 H.r0) (mul_pos (mul_pos H.p0 H.t0) H.w0)
  refine ⟨(s * D - r * s) / (a * r + p * t * w), ⟨div_nonneg (by linarith [mul_le_mul_of_nonneg_left rD H.s0.le]) n0.le, (div_le_one n0).2 ?_⟩, ?_⟩
  · have e : a * r + p * t * w = p * b - r * s := by rw [H.ha, H.hw, H.hb, H.ht]; ring
    linarith [H.sD]
  · rw [div_mul_cancel₀ _ n0.ne']; ring

omit H in
/-- The value of the numerator of `D`. -/
theorem sD_val {τ : Pol Ix} {v : Ix → ℝ} {w f g t : ℝ} (va : v .a = w) (vd : v .d = g) (ve : v .e = f) (vt : τ.val v = t) :
    (TricappedCornerOne.sD τ).val v = (1 - w) * (1 - t) + f * (g * t * (1 - w) + (1 - t + g * t) * t * w) := by
  simp only [TricappedCornerOne.sD, vr, v1, vf, vg, vw, Pol.val_add, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, va, vd, ve, vt, Nat.cast_one]

theorem chart1 (rD : r ≤ D) : Charted t₁ σ₁ w (letters q r s a D t w x) := by
  obtain ⟨f, hf, e⟩ := H.slack rD
  have hl := mul_pos H.r0 (div_pos H.x0 H.D0)
  have hg := div_mul_cancel₀ a H.t0.ne'
  refine H.charted (ξ := x / D) (l := t / (r * (x / D))) ⟨(div_pos H.x0 H.D0).le, ((div_lt_one H.D0).2 H.xD).le⟩
    ⟨(div_pos H.t0 hl).le, (div_le_one hl).2 ?_⟩ hf fun v va vb vc vd ve => ⟨?_, fun vt => ?_⟩
  · have := (le_div_iff₀ H.D0).2 (mul_le_of_le_one_right H.x0.le H.D1.le)
    exact H.lev.le.trans (mul_le_mul_of_nonneg_left this H.r0.le)
  · simp only [t₁, vl, vr, v1, vw, vξ, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, va, vb, vc, Nat.cast_one]
    rw [show 1 - w = r by rw [H.hw]; ring, mul_assoc, div_mul_cancel₀ _ hl.ne']
  · have vD := sD_val va vd ve vt
    rw [hg, show 1 - w = r by rw [H.hw]; ring, show 1 - t = s by rw [H.ht]; ring, show s + a = p by rw [H.ha]; ring, ← e] at vD
    have hx := div_mul_cancel₀ x H.D0.ne'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Fr.Is, pow_one, v1, vξ, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, vD, vt, vb, Nat.cast_one]
    · rw [H.ht]; ring
    · rw [H.hx, H.ht] at *; linear_combination s * hx
    · rw [H.ht]; linear_combination s * hx

theorem chart2 (Dr : D ≤ r) : Charted t₂ σ₂ w (letters q r s a D t w x) := by
  have r0 := H.r0
  have xr : x < r := H.xD.trans_le Dr
  have hl : 0 < r * x := mul_pos r0 H.x0
  have n0 := sub_pos.2 xr
  refine H.charted (ξ := x / r) (l := t / (r * x)) (f := (r - D) / (r - x)) ⟨(div_pos H.x0 r0).le, ((div_lt_one r0).2 xr).le⟩
    ⟨(div_pos H.t0 hl).le, ((div_lt_one hl).2 H.lev).le⟩ ⟨div_nonneg (sub_nonneg.2 Dr) n0.le, (div_le_one n0).2 (by linarith [H.xD])⟩
    fun v va vb vc vd ve => ?_
  have hw : 1 - w = r := by rw [H.hw]; ring
  have hx := div_mul_cancel₀ x r0.ne'
  have hf := div_mul_cancel₀ (r - D) n0.ne'
  have ht := div_mul_cancel₀ t hl.ne'
  refine ⟨?_, fun _ => ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [t₂, Fr.Is, pow_zero, one_mul, vl, vr, v1, vw, vξ, vf, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, va, vb, vc, ve, hw,
        Nat.cast_one]
  · linear_combination ht + t / (r * x) * r * hx
  · linear_combination (-1 : ℝ) * hf + (r - D) / (r - x) * hx
  · linear_combination hx + hf - (r - D) / (r - x) * hx + H.hx
  · linear_combination hx

theorem chart3 (rD : r ≤ D) : Charted t₁ σ₃ w (letters q r s a D t w x) := by
  obtain ⟨f, hf, e⟩ := H.slack rD
  have hl := mul_pos H.r0 H.x0
  have hg := div_mul_cancel₀ a H.t0.ne'
  refine H.charted (ξ := x) (l := t / (r * x)) ⟨H.x0.le, (H.xD.trans H.D1).le⟩
    ⟨(div_pos H.t0 hl).le, ((div_lt_one hl).2 H.lev).le⟩ hf fun v va vb vc vd ve => ⟨?_, fun vt => ?_⟩
  · simp only [t₁, vl, vr, v1, vw, vξ, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, va, vb, vc, Nat.cast_one]
    rw [show 1 - w = r by rw [H.hw]; ring, mul_assoc, div_mul_cancel₀ _ hl.ne']
  · have vD := sD_val va vd ve vt
    rw [hg, show 1 - w = r by rw [H.hw]; ring, show 1 - t = s by rw [H.ht]; ring, show s + a = p by rw [H.ha]; ring, ← e] at vD
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Fr.Is, pow_one, pow_zero, one_mul, v1, vξ, Pol.val_add, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, vD, vt, vb, Nat.cast_one]
    · rw [H.ht]; ring
    · rw [H.hx, H.ht]; ring

theorem chart5 (rD : r ≤ D) (r4 : 4 * r ≤ 1) : Charted t₅ σ₅ w (letters q r s a D t w x) := by
  obtain ⟨f, hf, e⟩ := H.slack rD
  have r0 := H.r0
  have D2 : D ≤ r * (1 + 2 * r) := by
    by_contra hh
    have h1 := not_le.1 hh
    have h2 : s * (D - r) < t := by
      have := mul_pos (sub_pos.2 H.p1) H.b0
      linarith [H.sD, H.hb]
    have h3 : (D - r) < r * D * (1 + D - r) := by
      have := mul_lt_mul_of_pos_right H.trD (show 0 < 1 + D - r by linarith)
      rw [H.ht] at h2 this
      linarith
    have h4 : 0 < (D - r * (1 + 2 * r)) * (1 - D) := mul_pos (sub_pos.2 h1) (sub_pos.2 H.D1)
    have h5 := mul_pos r0 h4
    have h6 : 0 ≤ (D - r) * (r * (1 - 4 * r)) := mul_nonneg (sub_nonneg.2 rD) (mul_nonneg r0.le (by linarith))
    nlinarith [mul_pos r0 r0, mul_pos (mul_pos r0 r0) r0, mul_nonneg (mul_pos r0 r0).le (sub_nonneg.2 r4),
        mul_nonneg (mul_pos (mul_pos r0 r0) r0).le (sub_nonneg.2 r4)]
  have hr : 0 < r * (1 + 2 * r) := mul_pos r0 (by linarith)
  have hl := mul_pos r0 H.x0
  have hg := div_mul_cancel₀ a H.t0.ne'
  have hw : 1 - w = r := by rw [H.hw]; ring
  have hx := div_mul_cancel₀ x hr.ne'
  have ht := div_mul_cancel₀ t hl.ne'
  refine H.charted (ξ := x / (r * (1 + 2 * r))) (l := t / (r * x)) ⟨(div_pos H.x0 hr).le, ((div_le_one hr).2 (H.xD.le.trans D2))⟩
    ⟨(div_pos H.t0 hl).le, ((div_lt_one hl).2 H.lev).le⟩ hf fun v va vb vc vd ve => ⟨?_, fun vt => ?_⟩
  · simp only [t₅, vl, vr, v1, vw, vξ, Pol.val_add, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, va, vb, vc, hw, Nat.cast_one, Nat.cast_ofNat]
    linear_combination ht + t / (r * x) * r * hx
  · have vD := sD_val va vd ve vt
    rw [hg, hw, show 1 - t = s by rw [H.ht]; ring, show s + a = p by rw [H.ha]; ring, ← e] at vD
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Fr.Is, pow_one, pow_zero, one_mul, vr, vw, v1, vξ, Pol.val_add, Pol.val_sub, Pol.val_mul, Pol.val_num, Pol.val_var, vD, va, vt, vb,
          hw, Nat.cast_one,
        Nat.cast_ofNat]
    · rw [H.ht]; ring
    · rw [show 1 - t = s by rw [H.ht]; ring]; linear_combination s * hx + s * H.hx
    · linear_combination hx

/-! ### The signs -/

/-- **The signs of the polynomials.** -/
theorem tests : Tests p q r s D t a b w x h P J G M c L S N K₀ Fz := by
  obtain ⟨y, hy⟩ : ∃ y, y = letters q r s a D t w x := ⟨_, rfl⟩
  have vq : eq.val y = q := by rw [hy]; rfl
  have vr : er.val y = r := by rw [hy]; rfl
  have vs : es.val y = s := by rw [hy]; rfl
  have va : ea.val y = a := by rw [hy]; rfl
  have vD : eD.val y = D := by rw [hy]; rfl
  have vt : et.val y = t := by rw [hy]; rfl
  have vw : ew.val y = w := by rw [hy]; rfl
  have vx : ex.val y = x := by rw [hy]; rfl
  have v1 : one.val y = 1 := Nat.cast_one
  have v2 : two.val y = 2 := Nat.cast_ofNat
  have vp : ep.val y = p := by rw [ep, Pol.val_add, vs, va, H.ha]; ring
  have vb : eb.val y = b := by rw [eb, Pol.val_add, Pol.val_mul, vt, vr, vs, H.hb]
  have vh : eh.val y = h := by rw [eh, Pol.val_sub, vq, vt, H.hh]
  have vk : ek.val y = p + q - 1 := by rw [ek, Pol.val_sub, Pol.val_add, va, vq, vt, H.ha, H.ht]; ring
  have vP : eP.val y = P := by rw [eP, Pol.val_add, vk, vD, H.hP]
  have vJ : eJ.val y = J := by rw [eJ, Pol.val_add, Pol.val_mul, vq, vr, vs, H.hJ]
  have vG : eG.val y = G := by rw [eG, Pol.val_add, Pol.val_mul, vr, vq, vw, H.hG]
  have vM : eM.val y = M := by rw [eM, Pol.val_sub, Pol.val_mul, Pol.val_mul, vs, vq, vp, vt, H.hM]
  have vc : ec.val y = c := by rw [ec, Pol.val_add, Pol.val_mul, vM, vs, vD, H.hc]
  have vL : eL.val y = L := by rw [eL, Pol.val_add, Pol.val_sub, Pol.val_mul, Pol.val_mul, vM, vt, vD, va, vr, H.hL]
  have vS : eS.val y = S := by rw [eS, Pol.val_add, vs, vx, H.hS]
  have vN : eN.val y = N := by rw [eN, Pol.val_add, Pol.val_mul, Pol.val_mul, va, vt, vs, vD, H.hN]
  have vK : eK.val y = K₀ := by rw [eK, Pol.val_add, Pol.val_mul, Pol.val_mul, Pol.val_add, va, vp, vq, vD, H.hK]
  have vF : eF.val y = Fz := by
    rw [H.hF]; simp only [eF, Pol.val_add, Pol.val_sub, Pol.val_mul, vb, va, vp, vP, vc, vM, vK, vs, vL]
  have vU : eU.val y = p * D * N - c * (p * s * D - M * b) := by
    simp only [eU, Pol.val_sub, Pol.val_mul, vp, vD, vN, vc, vs, vM, vb]
  have nX : ¬ 0 ≤ wallX.val y := by
    rw [wallX, Pol.val_sub, Pol.val_mul, vt, vr, vx]; linarith [H.lev]
  have nG : ¬ 0 ≤ wallG.val y := by
    rw [wallG, Pol.val_sub, Pol.val_mul, Pol.val_mul, Pol.val_mul, vq, vb, vD, vM, vG]; linarith [H.wall]
  have nQ : ¬ 0 ≤ wallQ.val y := by
    rw [wallQ, Pol.val_sub, vq, v1]; linarith [H.q1]
  have w1 : w < 1 := by linarith [H.hw, H.r0]
  have w0 := H.w0
  -- the three charts together
  have key : ∀ {T₁ T₂ T₃ : Tree} {l₁ l₂ l₃ : List (Pol Le)} {Q : Prop}, T₁.check (nums t₁ σ₁ l₁) W₁ = true → T₂.check (nums t₂ σ₂ l₂) W₀ = true →
      T₃.check (nums t₁ σ₃ l₃) W₂ = true → ((∃ e ∈ l₁, 0 ≤ e.val y) → Q) → ((∃ e ∈ l₂, 0 ≤ e.val y) → Q) → ((∃ e ∈ l₃, 0 ≤ e.val y) → Q) → Q := by
    intro T₁ T₂ T₃ l₁ l₂ l₃ Q h1 h2 h3 k1 k2 k3
    rw [hy] at k1 k2 k3
    rcases le_total D r with Dr | rD
    · exact k2 ((H.chart2 Dr).sign h2 one_pos (by simpa using w0.le) (by simpa using w1.le))
    · rcases le_total (2 * w) 1 with hw | hw
      · exact k1 ((H.chart1 rD).sign h1 two_pos (by simpa using w0.le) (by simpa using hw))
      · exact k3 ((H.chart3 rD).sign h3 two_pos (by simpa using hw) (by norm_num; linarith))
  constructor
  · rw [← vU]
    exact key cl1_1 cl1_2 cl1_3 (by simp) (by simp [nG]) (by simp)
  · rw [← vU, ← vF, ← vD, ← vP]
    exact key (Q := 0 ≤ tPh5.val y) cph5_1 cph5_2 cph5_3 (by simp [nX]) (by simp [nG]) (by simp)
  · have e : tCo.val y = (p + q - 1) * b * c - s * D * L := by simp only [tCo, Pol.val_sub, Pol.val_mul, vk, vb, vc, vs, vD, vL]
    rw [← e]
    exact key cco_1 cco_2 cco_3 (by simp [nX, nG]) (by simp [nG]) (by simp)
  · linarith [H.cp, H.p0]
  · have e : tG0.val y = a * p * P * (h * s * L + S * (t * J + h * r * (s - t))) - (q * S - h * t + h * a) * (K₀ * s * L - c * M * b) := by
      simp only [tG0, Pol.val_add, Pol.val_sub, Pol.val_mul, va, vp, vP, vh, vs, vL, vS, vt, vJ, vr, vq, vK, vc, vM, vb]
    rw [← e, hy]
    have g : ∀ {y : Le → ℝ}, (∃ e ∈ [tG0], 0 ≤ e.val y) → 0 ≤ tG0.val y := by simp
    rcases le_total D r with Dr | rD
    · exact g ((H.chart2 Dr).sign cG0_2 one_pos (by simpa using w0.le) (by simpa using w1.le))
    · rcases le_total (2 * w) 1 with hw | hw
      · exact g ((H.chart1 rD).sign cG0_1 two_pos (by simpa using w0.le) (by simpa using hw))
      · rcases le_total (4 * w) 3 with hw' | hw'
        · exact g ((H.chart3 rD).sign cG0_3 four_pos (by norm_num; linarith) (by norm_num; linarith))
        · exact g ((H.chart5 rD (by linarith [H.hw])).sign cG0_5 four_pos (by norm_num; linarith) (by norm_num; linarith))
  · have e : tG1.val y = a * p * (D * (s * (q * a) * s * L + S * (t * (p - s * q) * J + s * (q * a) * r * (s - t))) - S * t * (1 - q) * M * c) -
        (t * (p - s * q) * S + s * (q * a) * (S - t) + s * (q * a) * a) * (p * s * D * L - c * M * b) := by
      simp only [tG1, Pol.val_add, Pol.val_sub, Pol.val_mul, va, vp, vD, vs, vL, vS, vt, vJ, vr, vq, v1, vc, vM, vb]
    rw [← e, hy]
    rw [hy] at nX
    rcases le_total D r with Dr | rD
    · simpa using (H.chart2 Dr).sign cG1_2 one_pos (by simpa using w0.le) (by simpa using w1.le)
    · rcases le_total (2 * w) 1 with hw | hw
      · simpa using (H.chart1 rD).sign cG1_1 two_pos (by simpa using w0.le) (by simpa using hw)
      · simpa [nX] using (H.chart1 rD).sign cG1_1b two_pos (by simpa using hw) (by norm_num; linarith)
  all_goals
    intro F0
    have nF : ¬ 0 ≤ eF.val y := by rw [vF]; exact not_le.2 F0
  · have e : tY2.val y = p * D + c * b - s * K₀ := by simp only [tY2, Pol.val_add, Pol.val_sub, Pol.val_mul, vp, vD, vc, vb, vs, vK]
    rw [← e]
    exact key cY2_1 cY2_2 cY2_3 (by simp [nX, nF]) (by simp [nF]) (by simp)
  · have e : tZ3.val y = K₀ * (s * D * D - s * c * (b * r + D * w)) + M * D * (p * D + b * c) := by
      simp only [tZ3, Pol.val_add, Pol.val_sub, Pol.val_mul, vK, vs, vD, vc, vb, vr, vw, vM, vp]
    rw [← e]
    exact key cZ3_1 cZ3_2 cZ3_3 (by simp [nX, nF]) (by simp [nF]) (by simp [nX, nQ, nF])
  · have e : tZ4.val y = K₀ * (D * (c + p) - c * s * r) + c * M * D := by
      simp only [tZ4, Pol.val_add, Pol.val_sub, Pol.val_mul, vK, vs, vD, vc, vr, vM, vp]
    rw [← e]
    exact key cZ4_1 cZ4_2 cZ4_3 (by simp) (by simp [nF]) (by simp)
  · have e : tT0.val y = D * (t * S * K₀ + h * (S * K₀ - t * K₀ - a * M * S)) * p * s - c * P * S * (t * (1 - q) * K₀ + p * s * a * b * h) := by
      simp only [tT0, Pol.val_add, Pol.val_sub, Pol.val_mul, vK, vs, vD, vc, vt, vS, vh, va, vM, vp, vP, v1, vq, vb]
    rw [← e]
    exact key cT0_1 cT0_2 cT0_3 (by simp [nX, nF]) (by simp [nF]) (by simp)
  · have e : tT5.val y = D * (t * (2 * p * s - M) * S * K₀ + s * (2 * p * h - M) * (S * K₀ - t * K₀ - a * M * S)) * p * s -
        c * P * S * (t * (1 - q) * (2 * p * s) * K₀ + p * s * a * b * (s * (2 * p * h - M))) := by
      simp only [tT5, Pol.val_add, Pol.val_sub, Pol.val_mul, vK, vs, vD, vc, vt, vS, vh, va, vM, vp, vP, v1, v2, vq, vb]
    rw [← e]
    exact key cT5_1 cT5_2 cT5_3 (by simp [nX, nF]) (by simp [nF]) (by simp)

end Shape

end MinimalityExtra.TricappedCornerOne
