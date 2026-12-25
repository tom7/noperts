module

public import CompactSeptopert.LocalTree
public import CompactSeptopert.LocalCharts

@[expose] public section

/-!
# From a pose to the coordinates of a chart

* `good_identity`: the rotation `1` is not a passage. This case has `s = 0` or `r = 0` in the charts.
* `transport`: view and quaternion can be multiplied by numbers.
* `chart_good`: a pose with coordinates in the root box of a correct chart is good.
* `decompose`: for a view offset `y` and a rotation `Z`, not 0, the coordinates of one of the regions.
-/

namespace CompactSeptopert.Local

open scoped Matrix

/-! ### The identity, and scaling -/

theorem good_identity (n : Fin 3 → ℝ) (hn : n ≠ 0) {q : ℝ} (hq : q ≠ 0) : Good n q 0 := by
  rintro ⟨τ, h⟩
  have hq2 : 0 < q ^ 2 := by positivity
  have ht : ∀ x, turn q 0 x = q ^ 2 • x := fun x => by unfold turn; simp
  have hs : qsq q 0 = q ^ 2 := by unfold qsq; simp
  -- a direction perpendicular to the view
  obtain ⟨d, hd, hd0⟩ : ∃ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 ∧ d ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have a := hcon ![n 1, -n 0, 0] (by simp [dotProduct, Fin.sum_univ_three]; ring)
    have b := hcon ![0, n 2, -n 1] (by simp [dotProduct, Fin.sum_univ_three]; ring)
    have a0 := congrFun a 0
    have a1 := congrFun a 1
    have b1 := congrFun b 1
    simp at a0 a1 b1
    exact hn (by funext i; fin_cases i <;> simp [a0, a1, b1])
  have key : ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → d ⬝ᵥ τ < 0 := by
    intro d hd hd0
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) (fun j => d ⬝ᵥ vR j) Finset.univ_nonempty
    obtain ⟨j, hj⟩ := h d hd hd0 i
    rw [ht, hs, dotProduct_smul, smul_eq_mul] at hj
    have := mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) hq2.le
    linarith
  have h1 := key d hd hd0
  have h2 := key (-d) (by rw [neg_dotProduct, hd, neg_zero]) (neg_ne_zero.mpr hd0)
  rw [neg_dotProduct] at h2
  linarith

theorem transport {n n' w u : Fin 3 → ℝ} {α q : ℝ} (hα : α ≠ 0) (hq : 0 < q) (hn : n' = α • n) (hu : u = q • w) (h : Cell n' q u → Good n' q u)
    (hc : Cell n 1 w) : Good n 1 w := by
  subst hn hu
  have hq2 : 0 < q ^ 2 := by positivity
  have hα2 : 0 < α ^ 2 := by positivity
  have hG : Good (α • n) q (q • w) := by
    refine h ⟨?_, fun i => ?_⟩
    · have := hc.sum
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, abs_mul, abs_one] at this ⊢
      nlinarith [abs_nonneg q]
    · have := mul_le_mul_of_nonneg_left (hc.mirror i) (mul_pos hq2 hα2).le
      have e1 : (q * (α • n ⬝ᵥ mir i) + q • w ⬝ᵥ (mir i ⨯₃ (α • n))) ^ 2 = q ^ 2 * α ^ 2 * (1 * (n ⬝ᵥ mir i) + w ⬝ᵥ (mir i ⨯₃ n)) ^ 2 := by
        simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have e2 : 2 * q ^ 2 * (α • n ⬝ᵥ α • n) = q ^ 2 * α ^ 2 * (2 * 1 ^ 2 * (n ⬝ᵥ n)) := by
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [e1, e2]; exact this
  rintro ⟨τ, hP⟩
  refine hG ⟨q ^ 2 • τ, fun d hd hd0 i => ?_⟩
  rw [dotProduct_smul, smul_eq_mul] at hd
  obtain ⟨j, hj⟩ := hP d ((mul_eq_zero.mp hd).resolve_left hα) hd0 i
  refine ⟨j, ?_⟩
  have e1 : turn q (q • w) (vR i) = q ^ 2 • turn 1 w (vR i) := by
    unfold turn; funext j
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply]
    ring
  have e2 : qsq q (q • w) = q ^ 2 * qsq 1 w := by
    unfold qsq; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e1, e2, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have := mul_lt_mul_of_pos_left hj hq2
  nlinarith

/-! ### The coordinates of a chart -/

def IV.R (v : IV) : Fin 3 → ℝ := ![v.a0, v.a1, v.a2]

/-- The rotation of a chart, without the factor `r`. -/
def Spec.w (S : Spec) (s : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := (s * u 0) • S.W0.R + (s * u 1) • S.W1.R + (s ^ (S.k + 1) * S.l * u 2) • S.W2.R

theorem rot_eq (S : Spec) {rf : ℕ} {c0 c1 c2 : ℤ} {p0 q0 p1 q1 p2 q2 : ℕ} (t0 : rface rf 0 = (c0, (p0, q0))) (t1 : rface rf 1 = (c1, (p1, q1)))
    (t2 : rface rf 2 = (c2, (p2, q2))) (s x1 x2 a b : ℝ) (r : ℕ) :
    ![evTR ⟨s, x1, x2, a, b⟩ 0 (S.rot rf r), evTR ⟨s, x1, x2, a, b⟩ 1 (S.rot rf r), evTR ⟨s, x1, x2, a, b⟩ 2 (S.rot rf r)] =
      x2 ^ r • S.w s ![c0 * (a ^ p0 * b ^ q0), c1 * (a ^ p1 * b ^ q1), c2 * (a ^ p2 * b ^ q2)] := by
  funext j
  fin_cases j <;> simp [Spec.rot, rterm, t0, t1, t2, evTR, mon, IV.term, IV.smul, IV.R, Term.v, Spec.w] <;> ring

/-- The rotation face `2 i + e` is `u i = 1` or `u i = -1`; the other two components are `a` and `b`. -/
theorem rot_face (S : Spec) {u : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ 1) {i : Fin 3} {e : Fin 2} (hi : u i = sg e) :
    ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∀ (s x1 x2 : ℝ) (r : ℕ), ![evTR ⟨s, x1, x2, a, b⟩ 0 (S.rot (2 * i + e) r), evTR ⟨s, x1, x2, a, b⟩ 1 (S.rot (2 * i + e) r),
      evTR ⟨s, x1, x2, a, b⟩ 2 (S.rot (2 * i + e) r)] = x2 ^ r • S.w s u := by
  have fin : ∀ {a b : ℝ} {rf : ℕ} {c0 c1 c2 : ℤ} {p0 q0 p1 q1 p2 q2 : ℕ}, rface rf 0 = (c0, (p0, q0)) → rface rf 1 = (c1, (p1, q1)) → rface rf 2 = (c2, (p2, q2)) →
      |a| ≤ 1 → |b| ≤ 1 → u = ![c0 * (a ^ p0 * b ^ q0), c1 * (a ^ p1 * b ^ q1), c2 * (a ^ p2 * b ^ q2)] → ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∀ (s x1 x2 : ℝ) (r : ℕ),
        ![evTR ⟨s, x1, x2, a, b⟩ 0 (S.rot rf r), evTR ⟨s, x1, x2, a, b⟩ 1 (S.rot rf r), evTR ⟨s, x1, x2, a, b⟩ 2 (S.rot rf r)] = x2 ^ r • S.w s u :=
    fun {a b} _ _ _ _ _ _ _ _ _ _ t0 t1 t2 ha hb h => ⟨a, b, ha, hb, fun s x1 x2 r => by rw [h]; exact rot_eq S t0 t1 t2 s x1 x2 a b r⟩
  fin_cases i <;> fin_cases e
  · exact fin (c0 := 1) (c1 := 1) (c2 := 1) (p0 := 0) (q0 := 0) (p1 := 1) (q1 := 0) (p2 := 0) (q2 := 1) rfl rfl rfl (hu 1) (hu 2)
      (by have hi : u 0 = ((1 : ℤ) : ℝ) := hi; funext j; fin_cases j <;> simp [hi])
  · exact fin (c0 := -1) (c1 := 1) (c2 := 1) (p0 := 0) (q0 := 0) (p1 := 1) (q1 := 0) (p2 := 0) (q2 := 1) rfl rfl rfl (hu 1) (hu 2)
      (by have hi : u 0 = ((-1 : ℤ) : ℝ) := hi; funext j; fin_cases j <;> simp [hi])
  · exact fin (c0 := 1) (c1 := 1) (c2 := 1) (p0 := 1) (q0 := 0) (p1 := 0) (q1 := 0) (p2 := 0) (q2 := 1) rfl rfl rfl (hu 0) (hu 2)
      (by have hi : u 1 = ((1 : ℤ) : ℝ) := hi; funext j; fin_cases j <;> simp [hi])
  · exact fin (c0 := 1) (c1 := -1) (c2 := 1) (p0 := 1) (q0 := 0) (p1 := 0) (q1 := 0) (p2 := 0) (q2 := 1) rfl rfl rfl (hu 0) (hu 2)
      (by have hi : u 1 = ((-1 : ℤ) : ℝ) := hi; funext j; fin_cases j <;> simp [hi])
  · exact fin (c0 := 1) (c1 := 1) (c2 := 1) (p0 := 1) (q0 := 0) (p1 := 0) (q1 := 1) (p2 := 0) (q2 := 0) rfl rfl rfl (hu 0) (hu 1)
      (by have hi : u 2 = ((1 : ℤ) : ℝ) := hi; funext j; fin_cases j <;> simp [hi])
  · exact fin (c0 := 1) (c1 := 1) (c2 := -1) (p0 := 1) (q0 := 0) (p1 := 0) (q1 := 1) (p2 := 0) (q2 := 0) rfl rfl rfl (hu 0) (hu 1)
      (by have hi : u 2 = ((-1 : ℤ) : ℝ) := hi; funext j; fin_cases j <;> simp [hi])

/-- **A pose with coordinates in the root box of a correct chart is good.** -/
theorem chart_good {S : Spec} (hq : 0 < S.q) {nl : List Term} {dn : Deg} {ch : List (List STerm)} {i : Fin 3} {e : Fin 2} {r : ℕ} {l1 l2 h0 h1 h2 : ℤ}
    (h : Ok (S.chart nl dn ch (2 * i + e) r) ⟨0, l1, l2, -S.den.x3, -S.den.x4⟩ ⟨h0, h1, h2, S.den.x3, S.den.x4⟩)
    {s x1 x2 : ℝ} (hs : 0 < s) (b0 : S.den.x0 * s ≤ h0) (b1 : (l1 : ℝ) ≤ S.den.x1 * x1 ∧ S.den.x1 * x1 ≤ h1) (b2 : (l2 : ℝ) ≤ S.den.x2 * x2 ∧ S.den.x2 * x2 ≤ h2)
    (hr : 0 ≤ x2 ^ r) {u : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ 1) (hi : u i = sg e) {n w : Fin 3 → ℝ} (hn0 : n ≠ 0) {α : ℝ} (hα : α ≠ 0)
    (hn : ∀ a b, ![evTR ⟨s, x1, x2, a, b⟩ 0 nl, evTR ⟨s, x1, x2, a, b⟩ 1 nl, evTR ⟨s, x1, x2, a, b⟩ 2 nl] = α • n)
    (hch : ∀ a b, ∀ l ∈ ch, 0 ≤ evSR ⟨s, x1, x2, a, b⟩ l) (hw : x2 ^ r • S.w s u = (S.q : ℝ) • w) (hc : Cell n 1 w) : Good n 1 w := by
  obtain ⟨a, b, ha, hb, hrot⟩ := rot_face S hu hi
  have hq' : (0 : ℝ) < S.q := by exact_mod_cast hq
  have ab : ∀ {d : ℕ} {a : ℝ}, |a| ≤ 1 → ((-(d : ℤ) : ℤ) : ℝ) ≤ d * a ∧ (d : ℝ) * a ≤ (d : ℤ) := fun {d a} h => by
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    push_cast; constructor <;> nlinarith
  refine transport hα hq' (n' := (S.chart nl dn ch (2 * i + e) r).nR ⟨s, x1, x2, a, b⟩) (u := (S.chart nl dn ch (2 * i + e) r).uR ⟨s, x1, x2, a, b⟩)
    (hn a b) ((hrot s x1 x2 r).trans hw) (fun hc' => ?_) hc
  refine good_of_test h (fun j => ?_) hs hr ?_ (hch a b) hc'
  · fin_cases j
    · exact ⟨by have : (0 : ℝ) ≤ S.den.x0 := Nat.cast_nonneg _
                show ((0 : ℤ) : ℝ) ≤ S.den.x0 * s; push_cast; positivity, b0⟩
    · exact b1
    · exact b2
    · exact ab ha
    · exact ab hb
  · have : (S.chart nl dn ch (2 * i + e) r).nR ⟨s, x1, x2, a, b⟩ = α • n := hn a b
    rw [this]; exact smul_ne_zero hα hn0

/-! ### The scale -/

theorem abs_eq_sg {a s : ℝ} (hs : 0 < s) (h : |a| = s) : ∃ e : Fin 2, a / s = sg e := by
  rcases abs_choice a with h' | h'
  · refine ⟨0, ?_⟩; rw [h'] at h; rw [h, div_self hs.ne']; simp [sg]
  · refine ⟨1, ?_⟩; rw [h'] at h; rw [show a = -s by linarith, neg_div, div_self hs.ne']; simp [sg]

/-- The scale of a rotation, where the third component has the weight `k + 1`. -/
theorem scale {k : ℕ} (hk : k ≤ 1) {Z0 Z1 Z2 : ℝ} (hZ : ¬(Z0 = 0 ∧ Z1 = 0 ∧ Z2 = 0)) : ∃ (s : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) (e : Fin 2), 0 < s ∧ (∀ j, |u j| ≤ 1) ∧
    u i = sg e ∧ Z0 = s * u 0 ∧ Z1 = s * u 1 ∧ Z2 = s ^ (k + 1) * u 2 ∧ ∀ σ, |Z0| ≤ σ → |Z1| ≤ σ → |Z2| ≤ σ ^ (k + 1) → s ≤ σ := by
  obtain ⟨t, ht, htk, htm⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ (k + 1) = |Z2| ∧ ∀ σ, 0 ≤ σ → |Z2| ≤ σ ^ (k + 1) → t ≤ σ := by
    interval_cases k
    · exact ⟨|Z2|, abs_nonneg _, by simp, fun σ _ h => by simpa using h⟩
    · exact ⟨√|Z2|, Real.sqrt_nonneg _, Real.sq_sqrt (abs_nonneg _), fun σ hσ h => Real.sqrt_le_iff.mpr ⟨hσ, h⟩⟩
  set s := max (max |Z0| |Z1|) t with hs
  have s0 : |Z0| ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have s1 : |Z1| ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have s2 : t ≤ s := le_max_right _ _
  have hpos : 0 < s := by
    by_contra hcon
    have h0 := abs_nonneg Z0
    have h1 := abs_nonneg Z1
    have t0 : t = 0 := by linarith
    rw [t0, zero_pow (by omega)] at htk
    exact hZ ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith), abs_eq_zero.mp htk.symm⟩
  have hp2 : 0 < s ^ (k + 1) := by positivity
  have s2' : |Z2| ≤ s ^ (k + 1) := htk ▸ pow_le_pow_left₀ ht s2 _
  have hu : ∀ j, |(![Z0 / s, Z1 / s, Z2 / s ^ (k + 1)] : Fin 3 → ℝ) j| ≤ 1 := by
    intro j; fin_cases j
    · show |Z0 / s| ≤ 1; rw [abs_div, abs_of_pos hpos]; exact (div_le_one hpos).mpr s0
    · show |Z1 / s| ≤ 1; rw [abs_div, abs_of_pos hpos]; exact (div_le_one hpos).mpr s1
    · show |Z2 / s ^ (k + 1)| ≤ 1; rw [abs_div, abs_of_pos hp2]; exact (div_le_one hp2).mpr s2'
  have hface : ∃ (i : Fin 3) (e : Fin 2), (![Z0 / s, Z1 / s, Z2 / s ^ (k + 1)] : Fin 3 → ℝ) i = sg e := by
    rcases max_choice (max |Z0| |Z1|) t with h | h
    · rcases max_choice |Z0| |Z1| with h' | h'
      · obtain ⟨e, he⟩ := abs_eq_sg hpos (a := Z0) (by rw [hs, h, h'])
        exact ⟨0, e, he⟩
      · obtain ⟨e, he⟩ := abs_eq_sg hpos (a := Z1) (by rw [hs, h, h'])
        exact ⟨1, e, he⟩
    · obtain ⟨e, he⟩ := abs_eq_sg hp2 (a := Z2) (by rw [← htk, hs, h])
      exact ⟨2, e, he⟩
  obtain ⟨i, e, he⟩ := hface
  refine ⟨s, _, i, e, hpos, hu, he, ?_, ?_, ?_, fun σ h0 h1 h2 => max_le (max_le h0 h1) (htm σ ((abs_nonneg _).trans h0) h2)⟩
  · show Z0 = s * (Z0 / s); field_simp
  · show Z1 = s * (Z1 / s); field_simp
  · show Z2 = s ^ (k + 1) * (Z2 / s ^ (k + 1)); field_simp

/-- **The regions.** `y` is the offset of the view and `Z` the rotation. In region 1 the scale is that of the rotation, in region 2 that of the offset.
At a corner of region 2 the face is the first one of `y1 = s`, `y2 = ± s`, `y1 = -s`. -/
theorem decompose {k : ℕ} (hk : k ≤ 1) {σ y1 y2 Z0 Z1 Z2 : ℝ} (hy1 : |y1| ≤ σ) (hy2 : |y2| ≤ σ) (h0 : |Z0| ≤ σ) (h1 : |Z1| ≤ σ) (h2 : |Z2| ≤ σ ^ (k + 1))
    (hZ : ¬(Z0 = 0 ∧ Z1 = 0 ∧ Z2 = 0)) : ∃ (s : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) (e : Fin 2), 0 < s ∧ s ≤ σ ∧ (∀ j, |u j| ≤ 1) ∧ u i = sg e ∧
      ((∃ x1 x2, |x1| ≤ 1 ∧ |x2| ≤ 1 ∧ y1 = s * x1 ∧ y2 = s * x2 ∧ Z0 = s * u 0 ∧ Z1 = s * u 1 ∧ Z2 = s ^ (k + 1) * u 2) ∨
        ∃ r x, 0 < r ∧ r ≤ 1 ∧ |x| ≤ 1 ∧ (∃ f : Fin 2, (y1 = s * sg f ∧ y2 = s * x ∧ (f = 0 ∨ |x| < 1)) ∨ (y1 = s * x ∧ y2 = s * sg f ∧ x < 1)) ∧
          Z0 = s * r * u 0 ∧ Z1 = s * r * u 1 ∧ Z2 = s ^ (k + 1) * r * u 2) := by
  obtain ⟨s, u, i, e, hs, hu, hi, e0, e1, e2, hm⟩ := scale hk hZ
  have quot : ∀ {y S : ℝ}, 0 < S → |y| ≤ S → |y / S| ≤ 1 ∧ y = S * (y / S) := fun {y S} hS h =>
    ⟨by rw [abs_div, abs_of_pos hS]; exact (div_le_one hS).mpr h, by field_simp⟩
  by_cases hY : |y1| ≤ s ∧ |y2| ≤ s
  · obtain ⟨a1, b1⟩ := quot hs hY.1
    obtain ⟨a2, b2⟩ := quot hs hY.2
    exact ⟨s, u, i, e, hs, hm σ h0 h1 h2, hu, hi, Or.inl ⟨_, _, a1, a2, b1, b2, e0, e1, e2⟩⟩
  · set S := max |y1| |y2| with hS
    have hsS : s < S := by
      by_contra hcon
      exact hY ⟨(le_max_left _ _).trans (not_lt.mp hcon), (le_max_right _ _).trans (not_lt.mp hcon)⟩
    have hS0 : 0 < S := hs.trans hsS
    have hp : 0 < S ^ (k + 1) := by positivity
    have mu : ∀ {j : Fin 3} {t : ℝ}, 0 < t → t ≤ S → |t * u j| ≤ S := fun {j t} ht h => by
      rw [abs_mul, abs_of_pos ht]; have := hu j; have := abs_nonneg (u j); nlinarith
    have z0 : |Z0 / S| ≤ 1 := (quot hS0 (e0 ▸ mu hs hsS.le)).1
    have z1 : |Z1 / S| ≤ 1 := (quot hS0 (e1 ▸ mu hs hsS.le)).1
    have z2 : |Z2 / S ^ (k + 1)| ≤ 1 := by
      refine (quot hp ?_).1
      rw [e2, abs_mul, abs_of_pos (by positivity : 0 < s ^ (k + 1))]
      have h3 := pow_le_pow_left₀ hs.le hsS.le (k + 1)
      have := hu 2; have := abs_nonneg (u 2)
      have h4 : 0 < s ^ (k + 1) := by positivity
      nlinarith
    obtain ⟨r, u', i', e', hr, hu', hi', f0, f1, f2, hm'⟩ := scale (k := 0) (by omega) (Z0 := Z0 / S) (Z1 := Z1 / S) (Z2 := Z2 / S ^ (k + 1)) (fun h => hZ (by
      obtain ⟨a, b, c⟩ := h
      exact ⟨(div_eq_zero_iff.mp a).resolve_right hS0.ne', (div_eq_zero_iff.mp b).resolve_right hS0.ne', (div_eq_zero_iff.mp c).resolve_right hp.ne'⟩))
    have g0 : Z0 = S * r * u' 0 := by rw [mul_assoc, ← f0]; field_simp
    have g1 : Z1 = S * r * u' 1 := by rw [mul_assoc, ← f1]; field_simp
    have g2 : Z2 = S ^ (k + 1) * r * u' 2 := by rw [zero_add, pow_one] at f2; rw [mul_assoc, ← f2]; field_simp
    have hr1 : r ≤ 1 := hm' 1 z0 z1 (by simpa using z2)
    refine ⟨S, u', i', e', hS0, max_le hy1 hy2, hu', hi', Or.inr ?_⟩
    obtain ⟨a1, b1⟩ := quot hS0 (le_max_left |y1| |y2|)
    obtain ⟨a2, b2⟩ := quot hS0 (le_max_right |y1| |y2|)
    by_cases hc1 : y1 = S
    · exact ⟨r, _, hr, hr1, a2, ⟨0, Or.inl ⟨by simp [sg, hc1], b2, Or.inl rfl⟩⟩, g0, g1, g2⟩
    by_cases hc2 : |y2| = S
    · obtain ⟨f, hf⟩ := abs_eq_sg hS0 hc2
      refine ⟨r, _, hr, hr1, a1, ⟨f, Or.inr ⟨b1, by rw [← hf]; exact b2, ?_⟩⟩, g0, g1, g2⟩
      exact lt_of_le_of_ne (abs_le.mp a1).2 fun h => hc1 ((div_eq_one_iff_eq hS0.ne').mp h)
    · have h : |y1| = S := by
        rcases max_choice |y1| |y2| with h | h
        · rw [hS, h]
        · exact absurd (by rw [hS, h]) hc2
      obtain ⟨f, hf⟩ := abs_eq_sg hS0 h
      refine ⟨r, _, hr, hr1, a2, ⟨f, Or.inl ⟨by rw [← hf]; exact b1, b2, Or.inr ?_⟩⟩, g0, g1, g2⟩
      rw [abs_div, abs_of_pos hS0]
      exact (div_lt_one hS0).mpr (lt_of_le_of_ne (le_max_right _ _) hc2)

/-! ### Point charts and curve charts -/

section
variable {S : Spec} (hq : 0 < S.q) {i : Fin 3} {e f : Fin 2} {n w : Fin 3 → ℝ} (hn0 : n ≠ 0) (hc : Cell n 1 w) {α : ℝ} (hα : α ≠ 0) {u : Fin 3 → ℝ}
  (hu : ∀ j, |u j| ≤ 1) (hi : u i = sg e) {l1 l2 h0 h1 h2 : ℤ} {s : ℝ} (hs : 0 < s) (b0 : S.den.x0 * s ≤ h0)
include hq hn0 hc hα hu hi hs b0

theorem pt1_good (h : Ok (S.pt1 (2 * i + e)) ⟨0, l1, l2, -S.den.x3, -S.den.x4⟩ ⟨h0, h1, h2, S.den.x3, S.den.x4⟩) {x1 x2 : ℝ}
    (b1 : (l1 : ℝ) ≤ S.den.x1 * x1 ∧ S.den.x1 * x1 ≤ h1) (b2 : (l2 : ℝ) ≤ S.den.x2 * x2 ∧ S.den.x2 * x2 ≤ h2)
    (hn : S.e.R + (s * x1) • S.B1.R + (s * x2) • S.B2.R = α • n) (hch : ∀ c ∈ S.cham, 0 ≤ (c.1 : ℝ) * (s * x1) + c.2 * (s * x2))
    (hw : S.w s u = (S.q : ℝ) • w) : Good n 1 w := by
  refine chart_good hq h hs b0 b1 b2 (by simp) hu hi hn0 hα (fun a b => ?_) (fun a b l hl => ?_) (by rw [pow_zero, one_smul]; exact hw) hc
  · rw [← hn]; funext j
    fin_cases j <;> simp [evTR, mon, IV.term, IV.R, Term.v] <;> ring
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have := hch c hc
    have e : evSR ⟨s, x1, x2, a, b⟩ [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨0, 0, 1, 0, 0⟩, c.2⟩] = c.1 * x1 + c.2 * x2 := by simp [evSR, mon]
    rw [e]; refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ s * _) hs; linarith

variable {r x : ℝ} (hr : 0 < r) (b1 : (l1 : ℝ) ≤ S.den.x1 * x ∧ S.den.x1 * x ≤ h1) (b2 : (l2 : ℝ) ≤ S.den.x2 * r ∧ S.den.x2 * r ≤ h2)
  (hw : r • S.w s u = (S.q : ℝ) • w)
include hr b1 b2 hw

theorem pt2a_good (h : Ok (S.pt2 f (2 * i + e)) ⟨0, l1, l2, -S.den.x3, -S.den.x4⟩ ⟨h0, h1, h2, S.den.x3, S.den.x4⟩)
    (hn : S.e.R + (s * sg f) • S.B1.R + (s * x) • S.B2.R = α • n) (hch : ∀ c ∈ S.cham, 0 ≤ (c.1 : ℝ) * (s * sg f) + c.2 * (s * x)) : Good n 1 w := by
  have hd : S.pt2 f (2 * i + e) = S.chart [S.e.term ⟨0, 0, 0, 0, 0⟩, (S.B1.smul (sg f)).term ⟨1, 0, 0, 0, 0⟩, S.B2.term ⟨1, 1, 0, 0, 0⟩] ⟨1, 1, 0, 0, 0⟩
      (S.cham.map fun c => [⟨⟨0, 0, 0, 0, 0⟩, Int.mul (sg f) c.1⟩, ⟨⟨0, 1, 0, 0, 0⟩, c.2⟩]) (2 * i + e) 1 := by fin_cases f <;> rfl
  rw [hd] at h
  refine chart_good hq h hs b0 b1 b2 (by simpa using hr.le) hu hi hn0 hα (fun a b => ?_) (fun a b l hl => ?_) (by rw [pow_one]; exact hw) hc
  · rw [← hn]; funext j
    fin_cases j <;> simp only [evTR, mon, IV.term, IV.smul, IV.R, Term.v] <;> simp <;> ring
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have := hch c hc
    have e : evSR ⟨s, x, r, a, b⟩ [⟨⟨0, 0, 0, 0, 0⟩, Int.mul (sg f) c.1⟩, ⟨⟨0, 1, 0, 0, 0⟩, c.2⟩] = sg f * c.1 + c.2 * x := by
      simp only [evSR, mon]; simp
    rw [e]; refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ s * _) hs; linarith

theorem pt2b_good (h : Ok (S.pt2 (2 + f) (2 * i + e)) ⟨0, l1, l2, -S.den.x3, -S.den.x4⟩ ⟨h0, h1, h2, S.den.x3, S.den.x4⟩)
    (hn : S.e.R + (s * x) • S.B1.R + (s * sg f) • S.B2.R = α • n) (hch : ∀ c ∈ S.cham, 0 ≤ (c.1 : ℝ) * (s * x) + c.2 * (s * sg f)) : Good n 1 w := by
  have hd : S.pt2 (2 + f) (2 * i + e) = S.chart [S.e.term ⟨0, 0, 0, 0, 0⟩, S.B1.term ⟨1, 1, 0, 0, 0⟩, (S.B2.smul (sg f)).term ⟨1, 0, 0, 0, 0⟩] ⟨1, 1, 0, 0, 0⟩
      (S.cham.map fun c => [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨0, 0, 0, 0, 0⟩, Int.mul (sg f) c.2⟩]) (2 * i + e) 1 := by fin_cases f <;> rfl
  rw [hd] at h
  refine chart_good hq h hs b0 b1 b2 (by simpa using hr.le) hu hi hn0 hα (fun a b => ?_) (fun a b l hl => ?_) (by rw [pow_one]; exact hw) hc
  · rw [← hn]; funext j
    fin_cases j <;> simp only [evTR, mon, IV.term, IV.smul, IV.R, Term.v] <;> simp <;> ring
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have := hch c hc
    have e : evSR ⟨s, x, r, a, b⟩ [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨0, 0, 0, 0, 0⟩, Int.mul (sg f) c.2⟩] = c.1 * x + sg f * c.2 := by
      simp only [evSR, mon]; simp
    rw [e]; refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ s * _) hs; linarith

/-- Here `x` is the coordinate on the curve. -/
theorem cv2_good (h : Ok (S.cv2 f (2 * i + e)) ⟨0, l1, l2, -S.den.x3, -S.den.x4⟩ ⟨h0, h1, h2, S.den.x3, S.den.x4⟩)
    (hn : S.e.R + x • S.B2.R + (s * sg f) • S.B1.R = α • n) (hch : ∀ c ∈ S.cham, 0 ≤ (c.1 : ℝ) * x + c.2 * (s * sg f)) : Good n 1 w := by
  refine chart_good hq h hs b0 b1 b2 (by simpa using hr.le) hu hi hn0 hα (fun a b => ?_) (fun a b l hl => ?_) (by rw [pow_one]; exact hw) hc
  · rw [← hn]; funext j
    fin_cases j <;> simp only [evTR, mon, IV.term, IV.smul, IV.R, Term.v] <;> simp <;> ring
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have := hch c hc
    have e : evSR ⟨s, x, r, a, b⟩ [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨1, 0, 0, 0, 0⟩, Int.mul (sg f) c.2⟩] = c.1 * x + sg f * c.2 * s := by
      simp only [evSR, mon]; simp
    rw [e]; linarith

omit hr b1 b2 hw

theorem cv1_good (h : Ok (S.cv1 (2 * i + e)) ⟨0, l1, l2, -S.den.x3, -S.den.x4⟩ ⟨h0, h1, h2, S.den.x3, S.den.x4⟩) {t x : ℝ}
    (b1 : (l1 : ℝ) ≤ S.den.x1 * t ∧ S.den.x1 * t ≤ h1) (b2 : (l2 : ℝ) ≤ S.den.x2 * x ∧ S.den.x2 * x ≤ h2)
    (hn : S.e.R + t • S.B2.R + (s * x) • S.B1.R = α • n) (hch : ∀ c ∈ S.cham, 0 ≤ (c.1 : ℝ) * t + c.2 * (s * x))
    (hw : S.w s u = (S.q : ℝ) • w) : Good n 1 w := by
  refine chart_good hq h hs b0 b1 b2 (by simp) hu hi hn0 hα (fun a b => ?_) (fun a b l hl => ?_) (by rw [pow_zero, one_smul]; exact hw) hc
  · rw [← hn]; funext j
    fin_cases j <;> simp [evTR, mon, IV.term, IV.R, Term.v] <;> ring
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have := hch c hc
    have e : evSR ⟨s, t, x, a, b⟩ [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨1, 0, 1, 0, 0⟩, c.2⟩] = c.1 * t + c.2 * (s * x) := by simp [evSR, mon]
    rw [e]; exact this

end

/-- The rotation in the basis of the chart; `Z` is multiplied by `q`, and the third component divided by `l`. -/
def Spec.Zw (S : Spec) (Z0 Z1 Z2 : ℝ) : Fin 3 → ℝ := Z0 • S.W0.R + Z1 • S.W1.R + (S.l * Z2) • S.W2.R

theorem Zw_ne {S : Spec} {n w : Fin 3 → ℝ} (hn0 : n ≠ 0) (hq : 0 < S.q) {Z0 Z1 Z2 : ℝ} (hw : S.Zw Z0 Z1 Z2 = (S.q : ℝ) • w) :
    Good n 1 w ∨ ¬(Z0 = 0 ∧ Z1 = 0 ∧ Z2 = 0) := by
  by_cases h : Z0 = 0 ∧ Z1 = 0 ∧ Z2 = 0
  · left
    obtain ⟨rfl, rfl, rfl⟩ := h
    have h1 : (S.q : ℝ) • w = 0 := by rw [← hw]; simp [Spec.Zw]
    rw [(smul_eq_zero.mp h1).resolve_left (by exact_mod_cast hq.ne')]
    exact good_identity n hn0 one_ne_zero
  · exact Or.inr h

/-- **Point charts.** The charts `H1` of region 1 and `H2`, `H3` of region 2 cover the product of the views `|y| ≤ σ` and the rotations with `|Z₀|, |Z₁| ≤ σ`,
`|Z₂| ≤ σ ^ (k + 1)`. A face of region 2 has to be correct only if it is needed; or the pose is good for another reason. -/
theorem point_good {S : Spec} (hq : 0 < S.q) (hk : S.k ≤ 1) {D0 : ℕ} (hden : S.den = ⟨D0, 16, 16, 16, 16⟩) {a h0 : ℤ} {σ : ℝ} (hσ : D0 * σ ≤ h0)
    {n w : Fin 3 → ℝ} (hn0 : n ≠ 0) (hc : Cell n 1 w) {α : ℝ} (hα : α ≠ 0) {y1 y2 Z0 Z1 Z2 : ℝ}
    (hn : S.e.R + y1 • S.B1.R + y2 • S.B2.R = α • n) (hw : S.Zw Z0 Z1 Z2 = (S.q : ℝ) • w)
    (hy1 : |y1| ≤ σ) (hy2 : |y2| ≤ σ) (z0 : |Z0| ≤ σ) (z1 : |Z1| ≤ σ) (z2 : |Z2| ≤ σ ^ (S.k + 1)) (hch : ∀ c ∈ S.cham, 0 ≤ (c.1 : ℝ) * y1 + c.2 * y2)
    (hlow : ∀ s x : ℝ, 0 < s → |x| ≤ 1 → y1 = s * x ∨ y2 = s * x → (a : ℝ) ≤ 16 * x)
    (H1 : ∀ (i : Fin 3) (e : Fin 2), Ok (S.pt1 (2 * i + e)) ⟨0, a, a, -16, -16⟩ ⟨h0, 16, 16, 16, 16⟩)
    (H2 : ∀ (f : Fin 2) (s x : ℝ), 0 < s → |x| ≤ 1 → (f = 0 ∨ |x| < 1) → y1 = s * sg f → y2 = s * x → ∀ (i : Fin 3) (e : Fin 2),
      Ok (S.pt2 f (2 * i + e)) ⟨0, a, 0, -16, -16⟩ ⟨h0, 16, 16, 16, 16⟩)
    (H3 : ∀ (f : Fin 2) (s x : ℝ), 0 < s → s ≤ σ → |x| ≤ 1 → x < 1 → y1 = s * x → y2 = s * sg f → ∀ (i : Fin 3) (e : Fin 2) (r : ℝ) (u : Fin 3 → ℝ), 0 < r → r ≤ 1 →
      (∀ j, |u j| ≤ 1) → u i = sg e → Z0 = s * r * u 0 → Z1 = s * r * u 1 → Z2 = s ^ (S.k + 1) * r * u 2 →
      Ok (S.pt2 (2 + f) (2 * i + e)) ⟨0, a, 0, -16, -16⟩ ⟨h0, 16, 16, 16, 16⟩ ∨ Good n 1 w) : Good n 1 w := by
  rcases Zw_ne hn0 hq hw with h | hZ
  · exact h
  obtain ⟨s, u, i, e, hs, hsσ, hu, hi, hreg⟩ := decompose hk hy1 hy2 z0 z1 z2 hZ
  have b0 : (S.den.x0 : ℝ) * s ≤ h0 := by
    rw [hden]; have : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left hsσ this).trans hσ
  have e1 : (S.den.x1 : ℝ) = 16 := by rw [hden]; norm_num
  have e2 : (S.den.x2 : ℝ) = 16 := by rw [hden]; norm_num
  have e3 : S.den.x3 = 16 := by rw [hden]
  have e4 : S.den.x4 = 16 := by rw [hden]
  have up : ∀ {x : ℝ}, |x| ≤ 1 → (16 : ℝ) * x ≤ ((16 : ℤ) : ℝ) := fun h => by have := (abs_le.mp h).2; push_cast; linarith
  rcases hreg with ⟨x1, x2, hx1, hx2, rfl, rfl, rfl, rfl, rfl⟩ | ⟨r, x, hr, hr1, hx, ⟨f, hf⟩, g0, g1, g2⟩
  · refine pt1_good hq hn0 hc hα hu hi hs b0 (l1 := a) (l2 := a) (h1 := 16) (h2 := 16) (by rw [e3, e4]; exact H1 i e) ?_ ?_ hn hch ?_
    · rw [e1]; exact ⟨hlow s x1 hs hx1 (Or.inl rfl), up hx1⟩
    · rw [e2]; exact ⟨hlow s x2 hs hx2 (Or.inr rfl), up hx2⟩
    · rw [← hw]; unfold Spec.w Spec.Zw; funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hw' : r • S.w s u = (S.q : ℝ) • w := by
      rw [← hw, g0, g1, g2]; unfold Spec.w Spec.Zw; funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have b2 : ((0 : ℤ) : ℝ) ≤ S.den.x2 * r ∧ (S.den.x2 : ℝ) * r ≤ ((16 : ℤ) : ℝ) := by rw [e2]; push_cast; constructor <;> linarith
    rcases hf with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
    · have b1 : (a : ℝ) ≤ S.den.x1 * x ∧ (S.den.x1 : ℝ) * x ≤ ((16 : ℤ) : ℝ) := by rw [e1]; exact ⟨hlow s x hs hx (Or.inr f2), up hx⟩
      exact pt2a_good hq hn0 hc hα hu hi hs b0 hr b1 b2 hw' (by rw [e3, e4]; exact H2 f s x hs hx f3 f1 f2 i e) (by rw [← f1, ← f2]; exact hn)
        (by rw [← f1, ← f2]; exact hch)
    · have b1 : (a : ℝ) ≤ S.den.x1 * x ∧ (S.den.x1 : ℝ) * x ≤ ((16 : ℤ) : ℝ) := by rw [e1]; exact ⟨hlow s x hs hx (Or.inl f1), up hx⟩
      rcases H3 f s x hs hsσ hx f3 f1 f2 i e r u hr hr1 hu hi g0 g1 g2 with h | h
      · exact pt2b_good hq hn0 hc hα hu hi hs b0 hr b1 b2 hw' (by rw [e3, e4]; exact h) (by rw [← f1, ← f2]; exact hn) (by rw [← f1, ← f2]; exact hch)
      · exact h

/-- **Curve charts.** `t` is the coordinate on the curve and `y` the offset. -/
theorem curve_good {S : Spec} (hq : 0 < S.q) (hk : S.k = 0) {D0 D1 : ℕ} (hden : S.den = ⟨D0, D1, 16, 16, 16⟩) {t0 t1 h0 : ℤ} {σ : ℝ} (hσ : D0 * σ ≤ h0)
    {n w : Fin 3 → ℝ} (hn0 : n ≠ 0) (hc : Cell n 1 w) {α : ℝ} (hα : α ≠ 0) {t y Z0 Z1 Z2 : ℝ}
    (hn : S.e.R + t • S.B2.R + y • S.B1.R = α • n) (hw : S.Zw Z0 Z1 Z2 = (S.q : ℝ) • w) (ht : (t0 : ℝ) ≤ D1 * t ∧ D1 * t ≤ t1)
    (hy : |y| ≤ σ) (z0 : |Z0| ≤ σ) (z1 : |Z1| ≤ σ) (z2 : |Z2| ≤ σ) (hch : ∀ c ∈ S.cham, 0 ≤ (c.1 : ℝ) * t + c.2 * y)
    (H1 : ∀ (i : Fin 3) (e : Fin 2), (∃ (s : ℝ) (u : Fin 3 → ℝ), 0 < s ∧ (∀ j, |u j| ≤ 1) ∧ u i = sg e ∧ Z0 = s * u 0 ∧ Z1 = s * u 1 ∧ Z2 = s * u 2) →
      Ok (S.cv1 (2 * i + e)) ⟨0, t0, -16, -16, -16⟩ ⟨h0, t1, 16, 16, 16⟩)
    (H2 : ∀ (f : Fin 2) (i : Fin 3) (e : Fin 2), (∃ (s : ℝ) (u : Fin 3 → ℝ), 0 < s ∧ (∀ j, |u j| ≤ 1) ∧ u i = sg e ∧ Z0 = s * u 0 ∧ Z1 = s * u 1 ∧ Z2 = s * u 2) →
      Ok (S.cv2 f (2 * i + e)) ⟨0, t0, 0, -16, -16⟩ ⟨h0, t1, 16, 16, 16⟩) : Good n 1 w := by
  rcases Zw_ne hn0 hq hw with h | hZ
  · exact h
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans hy
  obtain ⟨s, u, i, e, hs, hsσ, hu, hi, hreg⟩ := decompose (k := S.k) (by omega) hy (y2 := 0) (by simpa using hσ0) z0 z1 (by rw [hk]; simpa using z2) hZ
  have b0 : (S.den.x0 : ℝ) * s ≤ h0 := by
    rw [hden]; have : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left hsσ this).trans hσ
  have e1 : (S.den.x1 : ℝ) = D1 := by rw [hden]
  have e2 : (S.den.x2 : ℝ) = 16 := by rw [hden]; norm_num
  have e3 : S.den.x3 = 16 := by rw [hden]
  have e4 : S.den.x4 = 16 := by rw [hden]
  rcases hreg with ⟨x1, x2, hx1, hx2, rfl, -, g0, g1, g2⟩ | ⟨r, x, hr, hr1, hx, ⟨f, hf⟩, g0, g1, g2⟩
  · refine cv1_good hq hn0 hc hα hu hi hs b0 (l1 := t0) (l2 := -16) (h1 := t1) (h2 := 16)
      (by rw [e3, e4]; exact H1 i e ⟨s, u, hs, hu, hi, g0, g1, by rw [g2, hk]; ring⟩) (by rw [e1]; exact ht) ?_ hn hch ?_
    · rw [e2]; obtain ⟨h3, h4⟩ := abs_le.mp hx1; push_cast; constructor <;> linarith
    · rw [← hw, g0, g1, g2]; unfold Spec.w Spec.Zw; funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hw' : r • S.w s u = (S.q : ℝ) • w := by
      rw [← hw, g0, g1, g2]; unfold Spec.w Spec.Zw; funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have b2 : ((0 : ℤ) : ℝ) ≤ S.den.x2 * r ∧ (S.den.x2 : ℝ) * r ≤ ((16 : ℤ) : ℝ) := by rw [e2]; push_cast; constructor <;> linarith
    rcases hf with ⟨f1, -⟩ | ⟨-, f2, -⟩
    · exact cv2_good hq hn0 hc hα hu hi hs b0 hr (by rw [e1]; exact ht) b2 hw'
        (by rw [e3, e4]; exact H2 f i e ⟨s * r, u, by positivity, hu, hi, g0, g1, by rw [g2, hk]; ring⟩)
        (by rw [← f1]; exact hn) (by rw [← f1]; exact hch)
    · exfalso
      rcases mul_eq_zero.mp f2.symm with h | h
      · exact hs.ne' h
      · fin_cases f <;> norm_num [sg] at h

end CompactSeptopert.Local

end
