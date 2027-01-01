module

public import MinimalityExtra.NearSide.AngleYLetters

/-!
# One wrong sign on the near side: what the covers prove

`sig_is`: the fractions have the right values. `check_sound`, `checkZero_sound`: the signs that follow from a cover.
-/

@[expose] public section

namespace MinimalityExtra.NearSideY

open KroneckerSixBox
open KroneckerFiveBox (Pol)
open KroneckerFiveBox.Pol (val val_add val_sub val_mul val_num val_var)

/-- The point with the given coordinates. -/
def pt (p f h y r s : ℝ) : Ix → ℝ
  | .a => p
  | .b => f
  | .c => h
  | .d => y
  | .r => r
  | .e => s

/-- The letters as functions of the six coordinates. -/
noncomputable def lv (p f h y r s : ℝ) : Lt → ℝ :=
  let γ := p * f * h * y
  let n := 1 - r * p * γ
  let Q := r * p * γ / n
  let o := γ / n
  let g := s * (p * f * (1 - h))
  let u := 1 / f - p
  let μ := 1 / h - 1
  let rr := u / (p * h)
  let L := μ - (1 + rr) * Q
  let Z := 1 + g * o
  let e := Z - o
  let W := 1 / f * e * Z - L * o
  fun
  | .p => p
  | .c => 1 / f
  | .u => u
  | .v => 1 - p
  | .P => 1 / f - 1
  | .Q => Q
  | .g => g
  | .o => o
  | .tau => 1 / γ - 1
  | .mu => μ
  | .rr => rr
  | .rp => 1 / (p * h)
  | .L => L
  | .W => W
  | .xn => p * W + L * Q
  | .xd => u * W + L
  | .de => p - u * Q
  | .Z0 => Z
  | .e => e
  | .h => h
  | .ga => γ
  | .al => 1 - p * f
  | .be => p * f * (1 - h)

section

variable {p f h y r s : ℝ}

theorem den_val : den.val (pt p f h y r s) = 1 - r * p * (p * f * h * y) := by
  simp only [den, one, xp, xf, xh, xy, xt, val_sub, val_mul, val_num, val_var, pt]; push_cast; ring

/-- The fractions have the right values. -/
theorem sig_is (p0 : 0 < p) (f0 : 0 < f) (h0 : 0 < h) (y0 : 0 < y) (n0 : 0 < 1 - r * p * (p * f * h * y)) (i : Lt) :
    (sig i).Is den (pt p f h y r s) (lv p f h y r s i) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - r * p * (p * f * h * y) := ⟨_, rfl⟩
  have n1 : n ≠ 0 := hn ▸ n0.ne'
  clear n0
  unfold Fr.Is
  rw [den_val]
  cases i <;>
    simp only [sig, lv, mono, pt, al, Ln, Zn, En, Wn, den_val, one, xp, xf, xh, xy, xt, xg, val_add, val_sub, val_mul, val_num, val_var, zpow_neg, zpow_ofNat, pow_zero, pow_one, Nat.cast_one, one_mul, mul_one, ← hn] <;>
    field_simp

/-- The point is in the unit cube, off some of the walls. -/
structure Cube (p f h y r s : ℝ) : Prop where
  p0 : 0 < p
  p1 : p ≤ 1
  f0 : 0 < f
  f1 : f ≤ 1
  h0 : 0 < h
  h1 : h ≤ 1
  y0 : 0 < y
  y1 : y ≤ 1
  r0 : 0 ≤ r
  r1 : r ≤ 1
  s0 : 0 ≤ s
  s1 : s ≤ 1

variable (C : Cube p f h y r s) (n0 : 0 < 1 - r * p * (p * f * h * y))

include C in
theorem mem_unit : Box.unit.Mem (pt p f h y r s) := Box.unit_mem fun i => by
  cases i
  exacts [⟨C.p0.le, C.p1⟩, ⟨C.f0.le, C.f1⟩, ⟨C.h0.le, C.h1⟩, ⟨C.y0.le, C.y1⟩, ⟨C.r0, C.r1⟩, ⟨C.s0, C.s1⟩]

include C n0 in
/-- The test for one box. -/
theorem val_nonneg {B : Box} {t : Pol Lt} (hc : nonneg B (fr den sig t).n = true) (hB : B.Mem (pt p f h y r s)) : 0 ≤ t.val (lv p f h y r s) := by
  have pos : ∀ i, i ≠ .r → i ≠ .e → 0 < pt p f h y r s i := fun i a b => by
    cases i
    exacts [C.p0, C.f0, C.h0, C.y0, absurd rfl a, absurd rfl b]
  exact (fr_val (fun i a b => (pos i a b).ne') (sig_is C.p0 C.f0 C.h0 C.y0 n0) t).nonneg (by rw [den_val]; exact n0) pos (nonneg_sound hc hB)

include C n0 in
/-- The signs that follow from a cover. -/
theorem check_sound {F FT G : Pol Lt} {T : BoxTree Leaf} (hc : check F FT G T = true)
    (hT : 0 ≤ FT.val (lv p f h y r s) → 0 ≤ F.val (lv p f h y r s)) (hG : 0 ≤ G.val (lv p f h y r s))
    (hm : ∀ k, 0 ≤ (mult k).val (lv p f h y r s)) (hF : F24.val (lv p f h y r s) ≤ 0) (hL : 0 ≤ lv p f h y r s .L)
    (hb : lv p f h y r s .ga * (1 + p) * lv p f h y r s .c < p) : 0 ≤ F.val (lv p f h y r s) := by
  refine T.sound Box.unit (fun l hl hB => ?_) (mem_unit C)
  have a := val_nonneg C n0 (List.all_eq_true.1 hc l hl) hB
  obtain ⟨B, k, W, w⟩ := l
  have W0 : (0 : ℝ) < W + 1 := by positivity
  have mL : ∀ k, 0 ≤ (w : ℝ) * G.val (lv p f h y r s) * (mult k).val (lv p f h y r s) * lv p f h y r s .L := fun k =>
    mul_nonneg (mul_nonneg (mul_nonneg w.cast_nonneg hG) (hm k)) hL
  simp only [Leaf.pol] at a
  split at a
  · exact a
  · simp only [val_sub, val_mul, val_num, val_var, V] at a
    push_cast at a
    exact nonneg_of_mul_nonneg_right (by linarith only [a, mL 6]) W0
  · simp only [val_sub, val_mul, val_num, val_var, V] at a
    push_cast at a
    exact nonneg_of_mul_nonneg_right (by linarith only [a, mL 7]) W0
  · simp only [val_add, val_sub, val_mul, val_num, val_var, V, N1] at a
    push_cast at a
    exact absurd hb (not_lt.2 (sub_nonneg.1 a))
  · simp only [val_add, val_mul, val_num] at a
    push_cast at a
    have := mul_nonneg (mul_nonneg w.cast_nonneg (hm k)) (neg_nonneg.2 hF)
    exact hT (nonneg_of_mul_nonneg_right (by linarith only [a, this]) W0)

include C n0 in
/-- The sign for the last cover. -/
theorem checkZero_sound {T : BoxTree Leaf} (hc : checkZero T = true) (hm : mb.val (lv p f h y r s) ≤ 0) (hK : 0 ≤ KD.val (lv p f h y r s))
    (hu : lv p f h y r s .u * lv p f h y r s .Z0 < 1) : 0 ≤ S0.val (lv p f h y r s) := by
  refine T.sound Box.unit (fun l hl hB => ?_) (mem_unit C)
  have a := val_nonneg C n0 (List.all_eq_true.1 hc l hl) hB
  obtain ⟨B, k, W, w⟩ := l
  have W0 : (0 : ℝ) < W + 1 := by positivity
  have m1 := mul_nonneg (w.cast_nonneg (α := ℝ)) (neg_nonneg.2 hm)
  have m2 := mul_nonneg (mul_nonneg (w.cast_nonneg (α := ℝ)) C.p0.le) (neg_nonneg.2 hm)
  have m3 := mul_nonneg (mul_nonneg (mul_nonneg W0.le hK) C.p0.le) (sub_nonneg.2 C.p1)
  have P : lv p f h y r s .p = p := rfl
  have V' : lv p f h y r s .v = 1 - p := rfl
  simp only [Leaf.pol0] at a
  split at a <;> simp only [val_add, val_sub, val_mul, val_num, val_var, V, N1, P, V'] at a <;> push_cast at a
  · exact nonneg_of_mul_nonneg_right (by linarith only [a, m1]) W0
  · linarith only [a, hu]
  · exact nonneg_of_mul_nonneg_right (by linarith only [a, m3]) W0
  · exact nonneg_of_mul_nonneg_right (by linarith only [a, m2, m3]) W0
  · exact nonneg_of_mul_nonneg_right (by linarith only [a, m2, m3]) W0

end

end MinimalityExtra.NearSideY
