module

public import MinimalityExtra.PiercingSum
public import MinimalityExtra.PiercingSumLargeCertificates
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# The sum of the piercing numbers at a right-angled tip is larger than 3/4

The solids are those of `MinimalityExtra.PiercingSum`. If the sum of the `c i` is at most `3 / 4`, then all six inequalities `view` hold, and the slide with `r = 4 / 5` succeeds for the order `i`, `j`, `k` in which `c i - al i j` is smallest.

- `Rows.low`: each `c i` is at least `3 / 32`.
- `Reduced`: the conditions for this order. `Reduced.fails`: the certificates.
- `Rows.exists_slide_large`: the slide.
- `lowerBoundForTheSumOfPiercingNumbers`: the statement about the solid.
-/

@[expose] public section

namespace MinimalityExtra.PiercingSum

open BoxCertificate Term

variable {c W : Fin 3 → ℝ} {al : Fin 3 → Fin 3 → ℝ}

/-- The numbers `al` in one of the six inequalities can be replaced by upper bounds. -/
theorem view_mono {p q X Y Z a b u v : ℝ} (hX : 0 < X) (hZ : 0 < Z) (hp : 0 < p) (hP : Y * q ≤ Z * (1 - q - p)) (ha : 0 < a) (hb : 0 < b) (hu : a ≤ u) (hv : b ≤ v) (h : Y * q * (1 - p + a) ≤ Z * a * (1 - q + b) + X * p * b) :
    Y * q * (1 - p + u) ≤ Z * u * (1 - q + v) + X * p * v := by
  have h1 : 0 ≤ Z * (1 - q + v) - Y * q := by nlinarith [mul_pos hZ hp, mul_pos hZ (hb.trans_le hv)]
  have h2 : 0 ≤ Z * a + X * p := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hu) h1, mul_nonneg (sub_nonneg.2 hv) h2]

theorem Rows.mono (H : Rows c W al) (V : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ view c W al i j k) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {u v : ℝ} (hu : al i k ≤ u) (hv : al j i ≤ v) :
    W j * c j * (1 - c i + u) ≤ W k * u * (1 - c j + v) + W i * c i * v :=
  view_mono (H.length_pos i) (H.length_pos k) (H.pos hij) (H.pierce j i k hij.symm hik hjk) (H.alt_pos i k hik) (H.alt_pos j i hij.symm) hu hv (by linarith [V i j k hij hjk hik, view.eq_1 c W al i j k])

/-! ## A lower bound for the piercing numbers -/

theorem low_aux {p q : ℝ} (h1 : q ≤ p) (h2 : p + q ≤ 3 / 4) (h3 : 49 / 160 ≤ p + q) (hq : 0 < q) : 3 / 32 * (1 + p * q) ^ 2 < p * (1 - p) * (1 - q) := by
  rcases le_total p (3 / 8) with h | h
  · have e1 : 0 ≤ (p - 49 / 320) * (3 / 8 - p) := mul_nonneg (by linarith) (by linarith)
    have e2 : p * (1 - p) * (1 - p) ≤ p * (1 - p) * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
    have e3 : p * q ≤ p * p := mul_le_mul_of_nonneg_left h1 (by linarith)
    have e4 : p * p ≤ 9 / 64 := by nlinarith
    have e5 : (1 + p * q) ^ 2 ≤ (1 + p * p) ^ 2 := pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    have e6 : (p * p) * (p * p) ≤ 9 / 64 * (p * p) := mul_le_mul_of_nonneg_right e4 (mul_self_nonneg p)
    nlinarith [mul_nonneg e1 (by linarith : 0 ≤ p)]
  · have e1 : p * (1 - p) * (1 / 4 + p) ≤ p * (1 - p) * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
    have e2 : p * q ≤ 9 / 64 := by nlinarith [sq_nonneg (p - q)]
    have e3 : (1 + p * q) ^ 2 ≤ (73 / 64) ^ 2 := pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    have e4 : 0 ≤ (p - 3 / 8) * (3 / 4 - p) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg e4 (by linarith : 0 ≤ p)]

theorem low_first {p q s X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (h1 : s ≤ q) (h2 : q ≤ p) (hS : p + q + s ≤ 3 / 4) (hS' : 2 / 5 ≤ p + q + s)
    (a1 : X * p ≤ s * (Y + p * Z)) (a2 : Z * s ≤ q * (X + s * Y)) (b1 : Y * q ≤ s * (X + q * Z)) (b2 : Z * s ≤ p * (Y + s * X)) : 3 / 32 ≤ s := by
  by_contra hc
  push Not at hc
  have L1 : X * (p * (1 - q)) ≤ Y * (s * (1 + p * q)) := by nlinarith [mul_le_mul_of_nonneg_left a2 hp.le]
  have L2 : Y * (q * (1 - p)) ≤ X * (s * (1 + p * q)) := by nlinarith [mul_le_mul_of_nonneg_left b2 hq.le]
  have m := mul_le_mul L1 L2 (mul_nonneg hY.le (mul_nonneg hq.le (by linarith))) (by positivity)
  have m1 : p * (1 - q) * (q * (1 - p)) ≤ s * (1 + p * q) * (s * (1 + p * q)) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hX hY)
    linarith
  have m2 : q * (p * (1 - p) * (1 - q)) ≤ q * (s * (1 + p * q) ^ 2) := by
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hs.le (sq_nonneg (1 + p * q)))
    linarith
  have m3 := le_of_mul_le_mul_left m2 hq
  have m4 := low_aux h2 (by linarith) (by linarith) hq
  have m5 := mul_le_mul_of_nonneg_right hc.le (sq_nonneg (1 + p * q))
  linarith

/-- All piercing numbers are at least `3 / 32`. -/
theorem Rows.low (H : Rows c W al) (V : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ view c W al i j k) : ∀ i, 3 / 32 ≤ c i := by
  have E : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → W j * c j ≤ c i * (W k + c j * W i) := fun hij hjk hik => H.view_le hij hjk hik (V _ _ _ hij hjk hik)
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c k ≤ c j → c j ≤ c i → 3 / 32 ≤ c k := fun i j k hij hjk hik h1 h2 =>
    low_first (H.length_pos i) (H.length_pos j) (H.pos hij) (H.pos hjk) (H.pos hik.symm) h1 h2 (H.sum hij hjk hik).1 (H.sum hij hjk hik).2 (E hik.symm hij hjk.symm) (E hjk hik.symm hij.symm) (E hjk.symm hij.symm hik.symm) (E hik hjk.symm hij)
  have k0 : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c j ≤ c i → 3 / 32 ≤ c k := fun i j k hij hjk hik h => by
    rcases le_total (c k) (c j) with h' | h'
    · exact key i j k hij hjk hik h' h
    · rcases le_total (c k) (c i) with h2 | h2
      · exact (key i k j hik hjk.symm hij h' h2).trans h'
      · exact (key k i j hik.symm hij hjk.symm h h2).trans h'
  have k1 : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 3 / 32 ≤ c k := fun i j k hij hjk hik =>
    (le_total (c j) (c i)).elim (k0 i j k hij hjk hik) (k0 j i k hij.symm hik hjk)
  intro i
  fin_cases i
  exacts [k1 1 2 0 (by decide) (by decide) (by decide), k1 0 2 1 (by decide) (by decide) (by decide), k1 0 1 2 (by decide) (by decide) (by decide)]

/-! ## The four conditions of the slide -/

/-- The conditions for the order `i`, `j`, `k` with the smallest difference `m`. -/
structure Reduced (X Y Z p q s m a b : ℝ) : Prop where
  weights : 0 < X ∧ 0 < Y ∧ 0 < Z
  low : 3 / 32 ≤ p ∧ 3 / 32 ≤ q ∧ 3 / 32 ≤ s
  sum : p + q + s ≤ 3 / 4
  small : 0 ≤ m ∧ m ≤ 1 / 4
  ends : 0 ≤ a ∧ a ≤ p - m ∧ 0 ≤ b ∧ b ≤ q - m
  f1 : Y * q * (1 - p + a) ≤ Z * a * (1 - m) + X * p * (q - m)
  f2 : X * p * (1 - q + b) ≤ Z * b * (1 - m) + Y * q * (p - m)
  f3 : Z * s * (1 - m) ≤ Y * (p - m) * (1 - m) + X * p * (s - m)
  f4 : Z * s * (1 - m) ≤ X * (q - m) * (1 - m) + Y * q * (s - m)
  f5 : X * p * (1 - m) ≤ Y * (s - m) * (1 - p + a) + Z * s * a
  f6 : Y * q * (1 - m) ≤ X * (s - m) * (1 - q + b) + Z * s * b
  g1 : Y * q * (1 - m) ≤ Z * (p - m) * (1 - m) + X * p * (q - m)
  g2 : X * p * (1 - m) ≤ Z * (q - m) * (1 - m) + Y * q * (p - m)
  g5 : X * p * (1 - m) ≤ Y * (s - m) * (1 - m) + Z * s * (p - m)
  g6 : Y * q * (1 - m) ≤ X * (s - m) * (1 - m) + Z * s * (q - m)
  p1 : X * p ≤ Y * (1 - p - s)
  p2 : Z * s ≤ Y * (1 - s - p)
  p3 : Y * q ≤ X * (1 - q - s)
  p4 : Z * s ≤ X * (1 - s - q)

theorem Reduced.fails {X Y Z p q s m a b : ℝ} (H : Reduced X Y Z p q s m a b) {fail : Row} {C : Cover}
    (hC : C.check 512 (2 ^ 60) (rowsSlide fail) (fun _ => num 1) [(48, 288), (48, 288), (48, 288), (0, 128), (0, 288), (0, 288)] = true) : fail.val (fun i => [p, q, s, m, a, b].getD i 0) ![X, Y, Z] < 0 := by
  obtain ⟨⟨hX, hY, hZ⟩, ⟨hp, hq, hs⟩, hS, ⟨m0, m1⟩, ⟨a0, a1, b0, b1⟩, f1, f2, f3, f4, f5, f6, g1, g2, g5, g6, p1, p2, p3, p4⟩ := H
  have c1 : 0 ≤ X * (p * (q * s - m * (1 - m + s))) + Y * (q * (s * p - m * (1 - m + p))) + Z * (s * (p * q - m * (1 - m + q))) := by
    linarith [mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ s), mul_le_mul_of_nonneg_left f4 (by linarith : 0 ≤ p), mul_le_mul_of_nonneg_left g5 (by linarith : 0 ≤ q)]
  have c2 : 0 ≤ X * (p * (q * s - m * (1 - m + q))) + Y * (q * (s * p - m * (1 - m + s))) + Z * (s * (p * q - m * (1 - m + p))) := by
    linarith [mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ s), mul_le_mul_of_nonneg_left f3 (by linarith : 0 ≤ q), mul_le_mul_of_nonneg_left g6 (by linarith : 0 ≤ p)]
  have t0 : 0 ≤ 3 - 4 * (p + q + s) := by linarith
  have ta := sub_nonneg.2 a1
  have tb := sub_nonneg.2 b1
  by_contra! hf
  have key := C.sound (D := 512) (W := ![X, Y, Z]) (z := [p, q, s, m, a, b]) (by norm_num) (fun l => by fin_cases l; exacts [hX.le, hY.le, hZ.le]) hC
    (by simp only [InBox]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> constructor <;> linarith) (by
      simp only [rowsSlide, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨hf, (sub_nonneg.2 f1).trans_eq ?_, (sub_nonneg.2 f2).trans_eq ?_, (sub_nonneg.2 f3).trans_eq ?_, (sub_nonneg.2 f4).trans_eq ?_, (sub_nonneg.2 f5).trans_eq ?_, (sub_nonneg.2 f6).trans_eq ?_,
        (sub_nonneg.2 p1).trans_eq ?_, (sub_nonneg.2 p2).trans_eq ?_, (sub_nonneg.2 p3).trans_eq ?_, (sub_nonneg.2 p4).trans_eq ?_, c1.trans_eq ?_, c2.trans_eq ?_,
        (mul_nonneg hX.le t0).trans_eq ?_, (mul_nonneg hY.le t0).trans_eq ?_, (mul_nonneg hZ.le t0).trans_eq ?_, (mul_nonneg hX.le ta).trans_eq ?_, (mul_nonneg hY.le ta).trans_eq ?_, (mul_nonneg hZ.le ta).trans_eq ?_,
        (mul_nonneg hX.le tb).trans_eq ?_, (mul_nonneg hY.le tb).trans_eq ?_, (mul_nonneg hZ.le tb).trans_eq ?_⟩
      all_goals simp [Row.val]
      all_goals ring)
  simp [Row.val] at key
  linarith

/-- For the smallest of the six differences `c i - al i j`, the conditions `Reduced` hold. -/
theorem Rows.exists_reduced (H : Rows c W al) (V : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ view c W al i j k) : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Reduced (W i) (W j) (W k) (c i) (c j) (c k) (c i - al i j) (al i k) (al j k) := by
  obtain ⟨⟨i, j⟩, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun e : Fin 3 × Fin 3 => e.1 ≠ e.2) (fun e => c e.1 - al e.1 e.2) ⟨(0, 1), by decide⟩
  have hij : i ≠ j := by simpa using hm
  obtain ⟨k, hjk, hik⟩ : ∃ k, j ≠ k ∧ i ≠ k := by clear hm hmin; revert i j; decide
  obtain ⟨m, hm'⟩ : ∃ m, m = c i - al i j := ⟨_, rfl⟩
  have A : ∀ {u v : Fin 3}, u ≠ v → al u v ≤ c u - m := fun {u v} h => by
    have := hmin (u, v) (by simpa using h)
    simp only at this
    linarith
  have e := (H.sum hij hjk hik).1
  have l := H.low V
  have li := l i; have lj := l j; have lk := l k
  have k1 := H.alt_le i j hij
  have k2 := H.alt_pos j i hij.symm
  have k3 := H.alt_pos k i hik.symm
  have k4 := A hij.symm
  have k5 := A hik.symm
  have k6 := H.alt_pos i j hij
  refine ⟨i, j, k, hij, hjk, hik, hm' ▸ ?_⟩
  have f1 := H.mono V hij hjk hik le_rfl (A hij.symm)
  have f2 := H.mono V hij.symm hik hjk le_rfl (A hij)
  have f3 := H.mono V hik hjk.symm hij (A hij) (A hik.symm)
  have f4 := H.mono V hjk hik.symm hij.symm (A hij.symm) (A hjk.symm)
  have f5 := H.mono V hik.symm hij hjk.symm (A hjk.symm) le_rfl
  have f6 := H.mono V hjk.symm hij.symm hik.symm (A hik.symm) le_rfl
  have g1 := H.mono V hij hjk hik (A hik) (A hij.symm)
  have g2 := H.mono V hij.symm hik hjk (A hjk) (A hij)
  have g5 := H.mono V hik.symm hij hjk.symm (A hjk.symm) (A hik)
  have g6 := H.mono V hjk.symm hij.symm hik.symm (A hik.symm) (A hjk)
  exact {
    weights := ⟨H.length_pos i, H.length_pos j, H.length_pos k⟩
    low := ⟨li, lj, lk⟩
    sum := e
    small := ⟨by linarith, by linarith⟩
    ends := ⟨(H.alt_pos i k hik).le, A hik, (H.alt_pos j k hjk).le, A hjk⟩
    f1 := by linarith
    f2 := by linarith
    f3 := by linarith
    f4 := by linarith
    f5 := by linarith
    f6 := by linarith
    g1 := by linarith
    g2 := by linarith
    g5 := by linarith
    g6 := by linarith
    p1 := H.pierce i k j hik hjk.symm hij
    p2 := H.pierce k i j hik.symm hij hjk.symm
    p3 := H.pierce j k i hjk hik.symm hij.symm
    p4 := H.pierce k j i hjk.symm hij.symm hik.symm }

/-- **The slide.** If the sum is at most `3 / 4` and all six inequalities hold, the slide with `r = 4 / 5` succeeds. -/
theorem Rows.exists_slide_large (H : Rows c W al) (V : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ view c W al i j k) : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Slide c W al (4 / 5) i j k := by
  obtain ⟨i, j, k, hij, hjk, hik, h⟩ := H.exists_reduced V
  have h1 := h.fails checkSlide1
  have h2 := h.fails checkSlide2
  have h3 := h.fails checkSlide3
  have h4 := h.fails checkSlide4
  simp [Row.val, fail1] at h1
  simp [Row.val, fail2] at h2
  simp [Row.val, fail3] at h3
  simp [Row.val, fail4] at h4
  exact ⟨i, j, k, hij, hjk, hik, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- The conditions of `Rows.exists_slide_large` have a solution: equal lengths, `c i = 1 / 4`, and `al i j = 9 / 40`. -/
theorem rows_example : Rows (fun _ => 1 / 4) (fun _ => 1) (fun _ _ => 9 / 40) ∧ ∀ i j k, 0 ≤ view (fun _ => 1 / 4) (fun _ => 1) (fun _ _ => 9 / 40) i j k := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> intros <;> norm_num [view]

/-! ## The solid -/

theorem _root_.MinimalityExtra.lowerBoundForTheSumOfPiercingNumbers : LowerBoundForTheSumOfPiercingNumbers := by
  intro x q R c h1 h2 h3 h4 h5 h6 h7
  by_contra! S
  have T : Tip x q R c := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have H := T.rows S
  obtain ⟨i, j, k, hij, hjk, hik, h⟩ := H.exists_slide_large fun i j k hij hjk hik => H.view_nonneg (fun _ _ _ a b d h => T.view_nonneg a b d h) hij hjk hik
  exact T.no_slide (by norm_num) (by norm_num) hij hjk hik h

end MinimalityExtra.PiercingSum
