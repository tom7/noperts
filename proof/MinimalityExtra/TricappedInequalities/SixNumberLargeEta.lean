module

public import MinimalityExtra.TricappedInequalities.SixNumberInequality

/-!
# The inequality in six numbers for `p + q - 1 < e`

Here `e ≤ j`. For `j = e` all tests are affine in `e`, so it is enough to look at `e = p + q - 1` and `e = s`. The polynomials at these two ends have
low degrees, and a
division of the cube into 23 boxes shows that the tests of one of the two corners are positive.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck

/-! ## The certificate -/

/-- The value at the first corner for `e = j = v`. -/
def V' (v : Poly4) : Poly4 := (one + v) * M - p * s * w * v
/-- The slope and the value at the second corner for `e = j = v`. -/
def T' (v N O : Poly4) : Poly4 := (b + v) * O - p * N * (w * v)
@[inherit_doc T'] def U' (v N O : Poly4) : Poly4 := T' v N O + N * M * w

/-- The lists for `e = j`. -/
def lists' : List Goal :=
  [⟨⟨2, 3, 2, 1⟩, [wall]⟩, ⟨⟨1, 1, 1, 1⟩, [k - s]⟩, ⟨⟨3, 4, 3, 2⟩, [M1, V' k, V' s]⟩,
   ⟨⟨4, 7, 4, 3⟩, [T' k N0 O0, U' k N0 O0, T' k N1 O1, U' k N1 O1, T' s N0 O0, U' s N0 O0, T' s N1 O1, U' s N1 O1]⟩]

/-- The division of the unit cube for `e = j`. -/
def tree' : Tree4 :=
  (.N (.N (.L 0) (.L 3)) (.N (.N (.L 2) (.N (.L 2) (.N (.N (.L 0) (.N (.L 2) (.N (.N (.L 0) (.L 2)) (.N (.L 0) (.N (.L 0) (.L 3)))))) (.N (.L 0) (.N
      (.L 2) (.N (.N (.N (.L 0) (.L 3)) (.N (.L 0) (.L 3))) (.N (.N (.L 0) (.L 3)) (.N (.L 2) (.L 1))))))))) (.N (.L 2) (.L 3))))

theorem tree'_check : tree'.check lists' .a Box.unit = true := by decide +kernel

/-! ## The tests -/

/-- An affine function is positive between two points where it is positive. -/
theorem pos_between_ends {f : ℝ → ℝ} (a₀ a₁ : ℝ) (hf : ∀ x, f x = a₀ + a₁ * x) {u v x : ℝ} (hu : 0 < f u) (hv : 0 < f v) (h : u ≤ x) (h' : x ≤ v) : 0
    < f x := by
  rw [hf] at hu hv ⊢
  rcases le_total 0 a₁ with k | k
  · linarith [mul_le_mul_of_nonneg_left h k]
  · linarith [mul_le_mul_of_nonpos_left h' k]

/-- One of the two corners has all its tests positive, for `p + q - 1 < e ≤ j`. -/
theorem corner_tests_large {p q r s D e j : ℝ} (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hq : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hr1 : r < 1) (he : 0 <
    e) (hes : e < s)
    (hek : p + q - 1 < e) (hD : s * D ≤ p * Shape.b r s) (hD0 : 1 - q + (1 - s) / r ≤ D) (hD1 : D < 1) (hj : e ≤ j) :
    (0 < Shape.value₁ p q r s e j ∧ 0 < Shape.slope₁ p q r s e j) ∨
      (0 < Shape.value₂ p q r s D e j ∧ 0 < Shape.slope₂ p q r s D e j ∧ 0 < Shape.edge₂ p q r s D e j ∧ 0 < Shape.height₂ p q r s D e j) := by
  have s1 := hsp.trans hp
  have p0 := hs.trans hsp
  have t0 := sub_pos.2 s1
  have w0 := sub_pos.2 hr1
  have a0 := sub_pos.2 hsp
  have tr : 1 - s < (1 - s) / r := by rw [lt_div_iff₀ hr]; exact mul_lt_of_lt_one_right t0 hr1
  have hh : 0 < Shape.h q s := by rw [Shape.h]; linarith
  have tD : 1 - s < D := by linarith
  have D0' : 0 < D := t0.trans tD
  have b0 := Shape.b_pos hr hs s1
  have J0 := Shape.J_pos hr hs hq
  have hN : 0 < Shape.N p q r s D := by rw [Shape.N]; positivity
  obtain ⟨x, x0, x1, hx⟩ := exists_fits hsp hp hq hq1 hr hr1 (hD0.trans_lt hD1)
  obtain ⟨o1, o2⟩ := origin_tests hx x0 x1 hD0 hD1.le
  have ray : e * e ≤ e * j := mul_le_mul_of_nonneg_left hj he.le
  have eV : ∀ v, (V' v).val x = (1 + v.val x) * Shape.M p q s - p * s * (1 - r) * v.val x := fun v => by
    have : (V' v).val x = (SixNumbers.one.val x + v.val x) * SixNumbers.M.val x - SixNumbers.p.val x * SixNumbers.s.val x * w.val x * v.val x := rfl
    rw [this, hx.v_one, hx.v_M, hx.v_p, hx.v_s, hx.v_w]
  obtain ⟨eO0, eO1⟩ := O_val hx
  have eT : ∀ v N' O', (T' v N' O').val x = (Shape.b r s + v.val x) * O'.val x - p * N'.val x * ((1 - r) * v.val x) := fun v N' O' => by
    have : (T' v N' O').val x = (SixNumbers.b.val x + v.val x) * O'.val x - SixNumbers.p.val x * N'.val x * (w.val x * v.val x) := rfl
    rw [this, hx.v_b, hx.v_p, hx.v_w]
  have eU : ∀ v N' O', (U' v N' O').val x = (Shape.b r s + v.val x) * O'.val x - p * N'.val x * ((1 - r) * v.val x) + N'.val x * Shape.M p q s * (1 -
      r) := fun v N' O' => by
    have : (U' v N' O').val x = (T' v N' O').val x + N'.val x * SixNumbers.M.val x * w.val x := rfl
    rw [this, eT, hx.v_M, hx.v_w]
  have inD : ∀ v c : ℝ, 0 < (Shape.b r s + v) * (p * (1 - q + (1 - s) / r) * Shape.G q r + r * Shape.b r s * Shape.M p q s) -
        p * Shape.N p q r s (1 - q + (1 - s) / r) * ((1 - r) * v) + Shape.N p q r s (1 - q + (1 - s) / r) * c →
      0 < (Shape.b r s + v) * (p * 1 * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q r s 1 * ((1 - r) * v) + Shape.N p q r s 1 * c
          →
      0 < (Shape.b r s + v) * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q r s D * ((1 - r) * v) + Shape.N p q r s D * c
          := fun v c h0 h1 =>
    Shape.pos_between (f := fun D => (Shape.b r s + v) * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q r s D * ((1 - r) *
        v) + Shape.N p q r s D * c)
      (fun D => by simp only [Shape.N]; ring) h0 h1 hD0 hD1.le
  have inE : ∀ c : ℝ, 0 < (Shape.b r s + (p + q - 1)) * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q r s D * ((1 - r) *
      (p + q - 1)) + c →
      0 < (Shape.b r s + s) * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q r s D * ((1 - r) * s) + c →
      0 < (Shape.b r s + e) * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q r s D * ((1 - r) * e) + c := fun c h0 h1 =>
    pos_between_ends (f := fun e => (Shape.b r s + e) * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q r s D * ((1 - r) *
        e) + c)
      (Shape.b r s * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) + c) (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s - p * Shape.N
          p q r s D * (1 - r))
      (fun e => by ring) h0 h1 hek.le hes.le
  obtain ⟨n, hn⟩ := Tree4.sound tree'_check x0 x1
  rcases n with _ | _ | _ | _ | n
  · simp only [lists', pick, List.forall_mem_cons] at hn
    have e1 : wall.val x = SixNumbers.s.val x * SixNumbers.D0.val x - SixNumbers.p.val x * SixNumbers.b.val x := rfl
    rw [hx.v_s, hx.v_D0, hx.v_p, hx.v_b] at e1
    have := hn.1
    rw [e1] at this
    have := mul_le_mul_of_nonneg_left hD0 hs.le
    linarith
  · simp only [lists', pick, List.forall_mem_cons] at hn
    have e1 : (k - SixNumbers.s).val x = k.val x - SixNumbers.s.val x := rfl
    have := hn.1
    rw [e1, hx.v_k, hx.v_s] at this
    linarith
  · simp only [lists', pick, List.forall_mem_cons] at hn
    obtain ⟨h1, h2, h3, -⟩ := hn
    have M0 : 0 < Shape.M p q s := by rw [← hx.v_M]; exact mul_pos (x0 .a) h1
    rw [eV, hx.v_k] at h2
    rw [eV, hx.v_s] at h3
    have h4 := pos_between_ends (f := fun e => (1 + e) * Shape.M p q s - p * s * (1 - r) * e) (Shape.M p q s) (Shape.M p q s - p * s * (1 - r)) (fun e
        => by ring) h2 h3 hek.le hes.le
    refine .inl (Shape.first_of_ray hs p0 s1 hq hr he he.le le_rfl ray M0 ?_ ?_)
    · have : Shape.value₁ p q r s e e = Shape.b r s * ((1 + e) * Shape.M p q s - p * s * (1 - r) * e) := by
          simp only [Shape.value₁, Shape.C, Shape.b]; ring
      rw [this]; exact mul_pos b0 h4
    · have : Shape.slope₁ p q r s e e = Shape.b r s * (q * Shape.M p q s + p * s * r * e) := by
          simp only [Shape.slope₁, Shape.h, Shape.J, Shape.b]; ring
      rw [this]; positivity
  · simp only [lists', pick, List.forall_mem_cons] at hn
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, -⟩ := hn
    rw [eT, hx.v_k, hx.v_N0, eO0] at a1
    rw [eU, hx.v_k, hx.v_N0, eO0, mul_assoc (Shape.N _ _ _ _ _)] at a2
    rw [eT, hx.v_k, hx.v_N1, eO1] at a3
    rw [eU, hx.v_k, hx.v_N1, eO1, mul_assoc (Shape.N _ _ _ _ _)] at a4
    rw [eT, hx.v_s, hx.v_N0, eO0] at b1
    rw [eU, hx.v_s, hx.v_N0, eO0, mul_assoc (Shape.N _ _ _ _ _)] at b2
    rw [eT, hx.v_s, hx.v_N1, eO1] at b3
    rw [eU, hx.v_s, hx.v_N1, eO1, mul_assoc (Shape.N _ _ _ _ _)] at b4
    have hT := inE _ (inD _ 0 (by
        rw [mul_zero, add_zero]; exact a1) (by
        rw [mul_zero, add_zero]; exact a3)) (inD _ 0 (by rw [mul_zero, add_zero]; exact b1) (by rw [mul_zero, add_zero]; exact b3))
    have hU := inE _ (inD _ _ a2 a4) (inD _ _ b2 b4)
    have m1 : 0 < p * D + Shape.M p q s := by rw [Shape.M]; nlinarith [mul_pos hs hq, mul_pos p0 (sub_pos.2 tD)]
    refine .inr (Shape.second_of_ray hs hsp hp hq hr hr1 hh tD he he.le le_rfl ray o1 o2 ?_ ?_ ?_ ?_)
    · have : Shape.value₂ p q r s D e e = Shape.b r s * ((Shape.b r s + e) * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) - p * Shape.N p q
          r s D * ((1 - r) * e) +
          Shape.N p q r s D * (Shape.M p q s * (1 - r))) := by simp only [Shape.value₂, Shape.slope₂, Shape.C]; ring
      rw [this]; exact mul_pos b0 hU
    · refine hT.trans_eq ?_
      rw [Shape.slope₂]; ring
    · have : Shape.edge₂ p q r s D e e = Shape.b r s * (1 - r) * Shape.N p q r s D + r * (Shape.b r s + e) * Shape.b r s ^ 2 := by
          simp only [Shape.edge₂, Shape.C]; ring
      rw [this]; positivity
    · have : Shape.height₂ p q r s D e e = p * (Shape.b r s * (1 - r)) * Shape.N p q r s D + Shape.b r s * r * (Shape.b r s + e) * (p * D + Shape.M p
          q s) := by
        simp only [Shape.height₂, Shape.C]; ring
      rw [this]; positivity
  · have := hn (.num 0) (by simp [lists', pick])
    simp [Poly4.val] at this

end SixNumbers
