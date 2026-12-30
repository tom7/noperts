module

public import Mathlib.Tactic

/-!
# A four-letter inequality: the boxes

`n a l t` are the letters of the case in which the maximum of the second end is on the other side. `B` is a lower bound
for the height letter and `D` the height of the first bracket. `Cell` is the inequality on a box, `Cell.split_*` cut
a box, and the leaves are closed by monotonicity in each letter.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.FourLetters

noncomputable def delta (n l t : ℝ) : ℝ := t / (1 + t) * ((n + 1) * t - 1) + t * l / n

noncomputable def Dmax (n a l t : ℝ) : ℝ := (1 + a + t) * (n - a * ((1 - l) / (1 + a))) - 1 - (1 - l) / max 1 (n + l)

/-- The hypotheses on the four letters. -/
structure Adm (n a l t B D : ℝ) : Prop where
  a0 : 0 ≤ a
  an : a < n
  l0 : 0 ≤ l
  l1 : l < 1
  t0 : 0 ≤ t
  B0 : 0 ≤ B
  Bp : 0 ≤ delta n l t → n + delta n l t ≤ B
  Bn : delta n l t < 0 → n + delta n l t / (1 - t) ≤ B
  Bc : a * (1 + a) + a ^ 2 * B ≤ n
  D0 : 0 < D
  D1 : D ≤ Dmax n a l t

/-- The quantity that has to be at least `16/9`. -/
noncomputable def value (n a l t B D : ℝ) : ℝ :=
  (1 + t) / (1 + t + a) * (1 - a / n) *
    (B * ((1 + D) * (1 + (n + l) / D)) / ((1 - l) * (n + l)) + 1 / ((1 - l) * (n + l + (1 - l) / (1 + a))))

def Cell (n0 n1 a0 a1 l0 l1 t0 t1 : ℝ) : Prop :=
  ∀ n a l t B D : ℝ, Adm n a l t B D → n0 ≤ n → n ≤ n1 → a0 ≤ a → a ≤ a1 → l0 ≤ l → l ≤ l1 → t0 ≤ t → t ≤ t1 →
    16 / 9 ≤ value n a l t B D

variable {n0 n1 a0 a1 l0 l1 t0 t1 : ℝ}

theorem Cell.split_n (m : ℝ) (h1 : Cell n0 m a0 a1 l0 l1 t0 t1) (h2 : Cell m n1 a0 a1 l0 l1 t0 t1) :
    Cell n0 n1 a0 a1 l0 l1 t0 t1 := fun n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8 =>
  (le_total n m).elim (fun h => h1 n a l t B D A q1 h q3 q4 q5 q6 q7 q8) fun h => h2 n a l t B D A h q2 q3 q4 q5 q6 q7 q8

theorem Cell.split_a (m : ℝ) (h1 : Cell n0 n1 a0 m l0 l1 t0 t1) (h2 : Cell n0 n1 m a1 l0 l1 t0 t1) :
    Cell n0 n1 a0 a1 l0 l1 t0 t1 := fun n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8 =>
  (le_total a m).elim (fun h => h1 n a l t B D A q1 q2 q3 h q5 q6 q7 q8) fun h => h2 n a l t B D A q1 q2 h q4 q5 q6 q7 q8

theorem Cell.split_l (m : ℝ) (h1 : Cell n0 n1 a0 a1 l0 m t0 t1) (h2 : Cell n0 n1 a0 a1 m l1 t0 t1) :
    Cell n0 n1 a0 a1 l0 l1 t0 t1 := fun n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8 =>
  (le_total l m).elim (fun h => h1 n a l t B D A q1 q2 q3 q4 q5 h q7 q8) fun h => h2 n a l t B D A q1 q2 q3 q4 h q6 q7 q8

theorem Cell.split_t (m : ℝ) (h1 : Cell n0 n1 a0 a1 l0 l1 t0 m) (h2 : Cell n0 n1 a0 a1 l0 l1 m t1) :
    Cell n0 n1 a0 a1 l0 l1 t0 t1 := fun n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8 =>
  (le_total t m).elim (fun h => h1 n a l t B D A q1 q2 q3 q4 q5 q6 q7 h) fun h => h2 n a l t B D A q1 q2 q3 q4 q5 q6 h q8

/-- A lower bound for `B` on the box. -/
def BLo (n0 n1 a0 a1 l0 l1 t0 t1 B' : ℝ) : Prop :=
  ∀ n a l t B D : ℝ, Adm n a l t B D → n0 ≤ n → n ≤ n1 → a0 ≤ a → a ≤ a1 → l0 ≤ l → l ≤ l1 → t0 ≤ t → t ≤ t1 → B' ≤ B

theorem blo_zero : BLo n0 n1 a0 a1 l0 l1 t0 t1 0 := fun _ _ _ _ _ _ A _ _ _ _ _ _ _ _ => A.B0

theorem delta_lo {n l t V : ℝ} (hn : 0 < n0) (hl : 0 ≤ l0) (ht : 0 ≤ t0) (q1 : n0 ≤ n) (q2 : n ≤ n1) (q5 : l0 ≤ l)
    (q7 : t0 ≤ t) (q8 : t ≤ t1) (V1 : V ≤ 1)
    (hV : (0 ≤ (n0 + 1) * t0 - 1 ∧ V * (1 + t0) ≤ t0) ∨ ((n0 + 1) * t0 - 1 ≤ 0 ∧ t1 ≤ V * (1 + t1))) :
    V * ((n0 + 1) * t0 - 1) + t0 * l0 / n1 ≤ delta n l t := by
  have t00 : 0 ≤ t := ht.trans q7
  have h1t : 0 < 1 + t := by linarith
  have w : (n0 + 1) * t0 - 1 ≤ (n + 1) * t - 1 := by
    have := mul_le_mul (show n0 + 1 ≤ n + 1 by linarith) q7 ht (show (0 : ℝ) ≤ n + 1 by linarith)
    linarith
  have h2 : t0 * l0 / n1 ≤ t * l / n :=
    div_le_div₀ (mul_nonneg t00 (hl.trans q5)) (mul_le_mul q7 q5 hl t00) (hn.trans_le q1) q2
  have h1 : V * ((n0 + 1) * t0 - 1) ≤ t / (1 + t) * ((n + 1) * t - 1) := by
    have r0 : 0 ≤ t / (1 + t) := div_nonneg t00 h1t.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w r0)
    rcases hV with ⟨s, h⟩ | ⟨s, h⟩
    · refine mul_le_mul_of_nonneg_right ?_ s
      rw [le_div_iff₀ h1t]
      have := mul_nonneg (sub_nonneg.2 V1) (sub_nonneg.2 q7)
      linarith
    · refine mul_le_mul_of_nonpos_right ?_ s
      rw [div_le_iff₀ h1t]
      have := mul_nonneg (sub_nonneg.2 V1) (sub_nonneg.2 q8)
      linarith
  unfold delta; linarith

theorem blo_pos (B' V : ℝ) (hn : 0 < n0) (hl : 0 ≤ l0) (ht : 0 ≤ t0) (V1 : V ≤ 1)
    (hV : (0 ≤ (n0 + 1) * t0 - 1 ∧ V * (1 + t0) ≤ t0) ∨ ((n0 + 1) * t0 - 1 ≤ 0 ∧ t1 ≤ V * (1 + t1)))
    (d0 : 0 ≤ V * ((n0 + 1) * t0 - 1) + t0 * l0 / n1) (hB : B' ≤ n0 + (V * ((n0 + 1) * t0 - 1) + t0 * l0 / n1)) :
    BLo n0 n1 a0 a1 l0 l1 t0 t1 B' := by
  intro n a l t B D A q1 q2 _ _ q5 _ q7 q8
  have h := delta_lo (t1 := t1) hn hl ht q1 q2 q5 q7 q8 V1 hV
  have := A.Bp (d0.trans h)
  linarith

theorem blo_neg (B' V : ℝ) (hn : 0 < n0) (hl : 0 ≤ l0) (ht : 0 ≤ t0) (t11 : t1 < 1) (V1 : V ≤ 1)
    (hV : (0 ≤ (n0 + 1) * t0 - 1 ∧ V * (1 + t0) ≤ t0) ∨ ((n0 + 1) * t0 - 1 ≤ 0 ∧ t1 ≤ V * (1 + t1)))
    (d0 : V * ((n0 + 1) * t0 - 1) + t0 * l0 / n1 ≤ 0)
    (hB : B' ≤ n0 + (V * ((n0 + 1) * t0 - 1) + t0 * l0 / n1) / (1 - t1)) :
    BLo n0 n1 a0 a1 l0 l1 t0 t1 B' := by
  intro n a l t B D A q1 q2 _ _ q5 _ q7 q8
  have h := delta_lo (t1 := t1) hn hl ht q1 q2 q5 q7 q8 V1 hV
  have t1' : 0 < 1 - t1 := by linarith
  rcases le_or_gt 0 (delta n l t) with d | d
  · have := A.Bp d
    have := div_nonpos_of_nonpos_of_nonneg d0 t1'.le
    linarith
  · have := A.Bn d
    have t' : 0 < 1 - t := by linarith
    have h1 : (V * ((n0 + 1) * t0 - 1) + t0 * l0 / n1) / (1 - t1) ≤ delta n l t / (1 - t) := by
      rw [div_le_div_iff₀ t1' t']
      have h2 := mul_le_mul_of_nonpos_left (show 1 - t1 ≤ 1 - t by linarith) d0
      have h3 := mul_le_mul_of_nonneg_right h t1'.le
      linarith
    linarith

/-- The upper bound of `Dmax` on the box. -/
theorem Dmax_le {n a l t : ℝ} (ha : 0 ≤ a0) (l11 : l1 ≤ 1) (ht : 0 ≤ t0) (A0 : 0 ≤ a)
    (q2 : n ≤ n1) (q3 : a0 ≤ a) (q4 : a ≤ a1) (q6 : l ≤ l1) (q7 : t0 ≤ t) (q8 : t ≤ t1)
    (pos : 0 ≤ Dmax n a l t + 1) :
    Dmax n a l t ≤ (1 + a1 + t1) * (n1 - a0 * ((1 - l1) / (1 + a0))) - 1 - (1 - l1) / max 1 (n1 + l1) := by
  have t00 : 0 ≤ t := ht.trans q7
  have h1 : a0 * ((1 - l1) / (1 + a0)) ≤ a * ((1 - l) / (1 + a)) := by
    have e1 : a0 / (1 + a0) ≤ a / (1 + a) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have := mul_le_mul e1 (show 1 - l1 ≤ 1 - l by linarith) (by linarith) (div_nonneg A0 (by linarith))
    calc a0 * ((1 - l1) / (1 + a0)) = a0 / (1 + a0) * (1 - l1) := by ring
      _ ≤ a / (1 + a) * (1 - l) := this
      _ = a * ((1 - l) / (1 + a)) := by ring
  have h2 : (1 - l1) / max 1 (n1 + l1) ≤ (1 - l) / max 1 (n + l) :=
    div_le_div₀ (by linarith) (by linarith) (lt_of_lt_of_le one_pos (le_max_left _ _))
      (max_le_max le_rfl (by linarith))
  have h3 : 0 ≤ (1 - l) / max 1 (n + l) := div_nonneg (by linarith) (le_trans zero_le_one (le_max_left _ _))
  have c0 : 0 < 1 + a + t := by linarith
  have X : 0 ≤ n - a * ((1 - l) / (1 + a)) := by
    refine nonneg_of_mul_nonneg_right ?_ c0
    unfold Dmax at pos; linarith
  have h4 := mul_le_mul (show 1 + a + t ≤ 1 + a1 + t1 by linarith) (show n - a * ((1 - l) / (1 + a)) ≤
    n1 - a0 * ((1 - l1) / (1 + a0)) by linarith) X (by linarith)
  unfold Dmax; linarith

theorem disc_c (B' : ℝ) (lo : BLo n0 n1 a0 a1 l0 l1 t0 t1 B') (ha : 0 ≤ a0) (B0 : 0 ≤ B')
    (h : n1 < a0 * (1 + a0) + a0 ^ 2 * B') : Cell n0 n1 a0 a1 l0 l1 t0 t1 := by
  intro n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8
  have hB := lo n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8
  have h1 : a0 * (1 + a0) ≤ a * (1 + a) := mul_le_mul q3 (by linarith) (by linarith) (ha.trans q3)
  have h2 : a0 ^ 2 * B' ≤ a ^ 2 * B := mul_le_mul (pow_le_pow_left₀ ha q3 2) hB B0 (sq_nonneg a)
  have := A.Bc
  linarith

theorem disc_D (ha : 0 ≤ a0) (l11 : l1 ≤ 1) (ht : 0 ≤ t0)
    (h : (1 + a1 + t1) * (n1 - a0 * ((1 - l1) / (1 + a0))) - 1 - (1 - l1) / max 1 (n1 + l1) ≤ 0) :
    Cell n0 n1 a0 a1 l0 l1 t0 t1 := by
  intro n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8
  have h1 := A.D0.trans_le A.D1
  have := Dmax_le ha l11 ht A.a0 q2 q3 q4 q6 q7 q8 (by linarith)
  linarith

/-- A lower bound for the bracket `(1 + D)(1 + f/D)` on the box. -/
def ZLo (n0 n1 a0 a1 l0 l1 t0 t1 Z : ℝ) : Prop :=
  ∀ n a l t B D : ℝ, Adm n a l t B D → n0 ≤ n → n ≤ n1 → a0 ≤ a → a ≤ a1 → l0 ≤ l → l ≤ l1 → t0 ≤ t → t ≤ t1 →
    Z ≤ (1 + D) * (1 + (n + l) / D)

theorem bracket_eq {D f : ℝ} (D0 : 0 < D) : (1 + D) * (1 + f / D) = 1 + f + D + f / D := by
  have := D0.ne'
  field_simp
  ring

theorem zlo_sqrt (r : ℝ) (h : r ^ 2 ≤ n0 + l0) : ZLo n0 n1 a0 a1 l0 l1 t0 t1 ((1 + r) ^ 2) := by
  intro n a l t B D A q1 _ _ _ q5 _ _ _
  have D0 := A.D0
  rw [bracket_eq D0]
  have hf : r ^ 2 ≤ n + l := by linarith
  have h1 : 2 * r - D ≤ (n + l) / D := by
    rw [le_div_iff₀ D0]
    have := sq_nonneg (D - r)
    linarith
  linarith

theorem zlo_D (E : ℝ) (ha : 0 ≤ a0) (l11 : l1 ≤ 1) (ht : 0 ≤ t0)
    (hE : (1 + a1 + t1) * (n1 - a0 * ((1 - l1) / (1 + a0))) - 1 - (1 - l1) / max 1 (n1 + l1) ≤ E) (E0 : 0 < E)
    (h : E ^ 2 ≤ n0 + l0) : ZLo n0 n1 a0 a1 l0 l1 t0 t1 ((1 + E) * (1 + (n0 + l0) / E)) := by
  intro n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8
  have D0 := A.D0
  have h1 := A.D0.trans_le A.D1
  have DE : D ≤ E := A.D1.trans ((Dmax_le ha l11 ht A.a0 q2 q3 q4 q6 q7 q8 (by linarith)).trans hE)
  rw [bracket_eq D0, bracket_eq E0]
  have f0 : n0 + l0 ≤ n + l := by linarith
  have h2 : (n0 + l0) / D ≤ (n + l) / D := div_le_div_of_nonneg_right f0 D0.le
  have h3 : E + (n0 + l0) / E ≤ D + (n0 + l0) / D := by
    have e : D + (n0 + l0) / D - (E + (n0 + l0) / E) = (E - D) * (n0 + l0 - D * E) / (D * E) := by
      have := D0.ne'
      have := E0.ne'
      field_simp
      ring
    have k : D * E ≤ n0 + l0 := by
      have := mul_le_mul_of_nonneg_right DE E0.le
      linarith
    have := div_nonneg (mul_nonneg (sub_nonneg.2 DE) (sub_nonneg.2 k)) (mul_pos D0 E0).le
    linarith
  linarith

/-- An upper bound for `g f`. -/
def GHi (n0 n1 l0 l1 G : ℝ) : Prop :=
  ∀ n l : ℝ, n0 ≤ n → n ≤ n1 → l0 ≤ l → l ≤ l1 → l < 1 → 0 ≤ l → (1 - l) * (n + l) ≤ G

theorem ghi_left (h : 1 - n0 ≤ 2 * l0) : GHi n0 n1 l0 l1 ((1 - l0) * (n1 + l0)) := by
  intro n l q1 q2 q5 _ l1' _
  have h1 : (1 - l) * (n + l) ≤ (1 - l) * (n1 + l) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 := mul_nonneg (sub_nonneg.2 q5) (show 0 ≤ l + l0 + n1 - 1 by linarith)
  linarith

theorem ghi_mid : GHi n0 n1 l0 l1 ((1 + n1) ^ 2 / 4) := by
  intro n l _ q2 _ _ l1' _
  have h1 : (1 - l) * (n + l) ≤ (1 - l) * (n1 + l) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 := sq_nonneg (1 - n1 - 2 * l)
  linarith

theorem leaf (B' Z G : ℝ) (lo : BLo n0 n1 a0 a1 l0 l1 t0 t1 B') (zl : ZLo n0 n1 a0 a1 l0 l1 t0 t1 Z) (gh : GHi n0 n1 l0 l1 G)
    (hn : 0 < n0) (ha : 0 ≤ a0) (hl : 0 ≤ l0) (ht : 0 ≤ t0) (a11 : a1 ≤ n0) (l00 : l0 < 1) (l11 : l1 ≤ 1) (B0 : 0 ≤ B') (Z0 : 0 ≤ Z)
    (h : 16 / 9 ≤ (1 + t0) / (1 + t0 + a1) * (1 - a1 / n0) *
      (B' * Z / G + 1 / ((1 - l0) * (n1 + l1 + (1 - l1) / (1 + a0))))) :
    Cell n0 n1 a0 a1 l0 l1 t0 t1 := by
  intro n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8
  have hB := lo n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8
  have hZ := zl n a l t B D A q1 q2 q3 q4 q5 q6 q7 q8
  have hG := gh n l q1 q2 q5 q6 A.l1 A.l0
  have a00 := A.a0
  have t00 := A.t0
  have l1' := A.l1
  have l0' := A.l0
  have n00 : 0 < n := hn.trans_le q1
  have f0 : 0 < n + l := by linarith
  have gf : 0 < (1 - l) * (n + l) := mul_pos (by linarith) f0
  have a1n : 0 ≤ a1 := a00.trans q4
  have H : (1 + t0) / (1 + t0 + a1) ≤ (1 + t) / (1 + t + a) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul q4 (show 1 + t0 ≤ 1 + t by linarith) (by linarith) a1n
    linarith
  have R : 1 - a1 / n0 ≤ 1 - a / n := by
    have : a / n ≤ a1 / n0 := div_le_div₀ a1n q4 hn q1
    linarith
  have R0 : 0 ≤ 1 - a1 / n0 := by
    have : a1 / n0 ≤ 1 := (div_le_one hn).2 a11
    linarith
  have H0 : 0 ≤ (1 + t0) / (1 + t0 + a1) := div_nonneg (by linarith) (by linarith)
  have X : B' * Z / G ≤ B * ((1 + D) * (1 + (n + l) / D)) / ((1 - l) * (n + l)) :=
    div_le_div₀ (mul_nonneg A.B0 (Z0.trans hZ)) (mul_le_mul hB hZ Z0 A.B0) gf hG
  have e : (1 - l) / (1 + a) ≤ 1 - l := div_le_self (by linarith) (by linarith)
  have P : 0 < (1 - l) * (n + l + (1 - l) / (1 + a)) :=
    mul_pos (by linarith) (add_pos_of_pos_of_nonneg f0 (div_nonneg (by linarith) (by linarith)))
  have Y : 1 / ((1 - l0) * (n1 + l1 + (1 - l1) / (1 + a0))) ≤ 1 / ((1 - l) * (n + l + (1 - l) / (1 + a))) := by
    refine one_div_le_one_div_of_le P (mul_le_mul (by linarith) ?_ ?_ (by linarith))
    · have h1 : (1 - l) / (1 + a) ≤ (1 - l) / (1 + a0) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have h2 : (1 - l) / (1 + a0) - (1 - l1) / (1 + a0) ≤ l1 - l := by
        rw [div_sub_div_same]
        have := div_le_self (show (0 : ℝ) ≤ l1 - l by linarith) (show (1 : ℝ) ≤ 1 + a0 by linarith)
        calc ((1 - l) - (1 - l1)) / (1 + a0) = (l1 - l) / (1 + a0) := by ring
          _ ≤ l1 - l := this
      linarith
    · exact add_nonneg f0.le (div_nonneg (by linarith) (by linarith))
  have G0 : 0 < G := gf.trans_le hG
  have P1 : 0 ≤ 1 / ((1 - l0) * (n1 + l1 + (1 - l1) / (1 + a0))) := by
    refine one_div_nonneg.2 (mul_nonneg (by linarith) (add_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))))
  have W0 : 0 ≤ B' * Z / G + 1 / ((1 - l0) * (n1 + l1 + (1 - l1) / (1 + a0))) :=
    add_nonneg (div_nonneg (mul_nonneg B0 Z0) G0.le) P1
  refine h.trans ?_
  unfold value
  exact mul_le_mul (mul_le_mul H R R0 (H0.trans H)) (add_le_add X Y) W0 (mul_nonneg (H0.trans H) (R0.trans R))

end MinimalityExtra.PentagonalBipyramid.FourLetters
