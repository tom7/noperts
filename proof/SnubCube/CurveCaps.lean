module

public import SnubCube.CurveScalar
public import SnubCube.Statement

@[expose] public section

/-!
# The caps along a curve through the snub cube

For `w` near `t²` (`t` the tribonacci constant) let `S w` be the hull of the orbit of
`(w + 1, w - 1, -w (w - 1))` under the 24 rotations of the cube.  For `w = t²` it is a snub cube.  On this
curve the tie at the view `(1, 0, w)` is exact for every `w`.  One certificate over `ℚ[w]`, checked once,
gives the cap claims for all `w` in an interval `[t², t² + r]`; its regions are a little larger than those of
the snub cube's own frame, so they contain them.
-/

namespace SnubCube.Curve

open Noperts Noperts.Pipeline Noperts.Pipeline.KCap Noperts.Pipeline.KCap.PVec Noperts.Pipeline.KCap.Curve
open scoped Matrix Pointwise

/-- The frame `x = (1, 0, w)`, `e₁ = (-w, 0, 1)`, `e₂ = Λ e_y`, all times `w - 2`. -/
def frame : Frame WQ where
  x := ![⟨[-2, 1]⟩, ⟨[]⟩, ⟨[0, -2, 1]⟩]
  e1 := ![⟨[0, 2, -1]⟩, ⟨[]⟩, ⟨[-2, 1]⟩]
  e2 := ![⟨[]⟩, ⟨[-2, -4, 2]⟩, ⟨[]⟩]
  Z := ![⟨[]⟩, ⟨[1]⟩, ⟨[]⟩]
  E1 := ![⟨[0, -1 / 4]⟩, ⟨[]⟩, ⟨[1 / 4]⟩]
  X := ![⟨[1 / 4]⟩, ⟨[]⟩, ⟨[0, 1 / 4]⟩]

def seed : KVec WQ := ![⟨[1, 1]⟩, ⟨[-1, 1]⟩, ⟨[0, 1, -1]⟩]

def octaApply (g : ℕ) (v : KVec WQ) : KVec WQ := fun r =>
  ExactScalarOps.add (ExactScalarOps.add (ExactScalarOps.scale (octaEntry g (3 * r.val) : ℚ) (v 0))
    (ExactScalarOps.scale (octaEntry g (3 * r.val + 1) : ℚ) (v 1)))
    (ExactScalarOps.scale (octaEntry g (3 * r.val + 2) : ℚ) (v 2))

def verts : Array (KVec WQ) := (List.range 24).toArray.map fun i => octaApply (slotElemData.getD i 0) seed

/-- The certificate with the given trees. -/
def cert (charts : List (ChartId × KTree)) : KCert WQ :=
  ⟨verts, frame, ⟨2, 1 / 4, 1, 1, 257 / 1024⟩, 129 / 1024, 171 / 512, charts⟩

/-! ### The regions of the snub cube's frame lie in those of the frame at `w` -/

theorem box_view {a b c k e : ℝ} (ha : 0 < a) (hb : |b| ≤ 1 / 8 * a) (hc : |c| ≤ 1 / 8 * a)
    (hk : 1 - 1 / 10 ^ 9 ≤ k) (he : 0 ≤ e) (he1 : e ≤ 1 / 10 ^ 9) :
    0 < a * k + b * e ∧ |b * k - a * e| ≤ 129 / 1024 * (a * k + b * e) ∧ |c| ≤ 129 / 1024 * (a * k + b * e) := by
  rw [abs_le] at hb hc
  have h1 : a * (1 - 1 / 10 ^ 9) ≤ a * k := mul_le_mul_of_nonneg_left hk ha.le
  have h2 : a * e ≤ a * (1 / 10 ^ 9) := mul_le_mul_of_nonneg_left he1 ha.le
  have h3 : 0 ≤ a * e := mul_nonneg ha.le he
  have h4 := mul_le_mul_of_nonneg_right hb.1 he
  have h5 := mul_le_mul_of_nonneg_right hb.2 he
  have hk0 : 0 ≤ k := by linarith
  have h6 := mul_le_mul_of_nonneg_right hb.1 hk0
  have h7 := mul_le_mul_of_nonneg_right hb.2 hk0
  refine ⟨by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem rot_le {x y k e B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (he : 0 ≤ e)
    (he1 : e ≤ 1 / 10 ^ 9) : |x * k - y * e| ≤ B * (1 + 1 / 10 ^ 9) ∧ |x * k + y * e| ≤ B * (1 + 1 / 10 ^ 9) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hx
  have h1 : |x * k| ≤ B * 1 := by rw [abs_mul, abs_of_nonneg hk0]; exact mul_le_mul hx hk1 hk0 hB
  have h2 : |y * e| ≤ B * (1 / 10 ^ 9) := by rw [abs_mul, abs_of_nonneg he]; exact mul_le_mul hy he1 he hB
  constructor
  · calc _ ≤ |x * k| + |y * e| := abs_sub _ _
      _ ≤ _ := by linarith
  · calc _ ≤ |x * k| + |y * e| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- The tie tube, away from its tip. -/
theorem tube_region {a m c z x y k e : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hma : m ≤ 1 / 3 * a) (hc : |c| ≤ 1 / 4 * m)
    (hz : |z * a - m| ≤ 1 / 4 * m) (hx : |x * a| ≤ 1 / 4 * m) (hy : |y * a| ≤ 1 / 4 * m)
    (hk : 1 - 1 / 10 ^ 9 ≤ k) (hk1 : k ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1 / 10 ^ 9) (htip : a ≤ 10 ^ 5 * m) :
    0 ≤ m * k + a * e ∧ m * k + a * e ≤ 171 / 512 * (a * k - m * e) ∧ |c| ≤ 257 / 1024 * (m * k + a * e) ∧
    |z * (a * k - m * e) - (m * k + a * e)| ≤ 257 / 1024 * (m * k + a * e) ∧
    |(x * k - y * e) * (a * k - m * e)| ≤ 257 / 1024 * (m * k + a * e) ∧
    |(y * k + x * e) * (a * k - m * e)| ≤ 257 / 1024 * (m * k + a * e) := by
  have hk0 : 0 ≤ k := by linarith
  have ae0 : 0 ≤ a * e := mul_nonneg ha.le he
  have ae1 : a * e ≤ m * (1 / 10 ^ 4) := by nlinarith [mul_le_mul_of_nonneg_left he1 ha.le]
  have mk1 : m * (1 - 1 / 10 ^ 9) ≤ m * k := mul_le_mul_of_nonneg_left hk hm
  have mk2 : m * k ≤ m := by nlinarith
  have ak1 : a * (1 - 1 / 10 ^ 9) ≤ a * k := mul_le_mul_of_nonneg_left hk ha.le
  have ak2 : a * k ≤ a := by nlinarith
  have me0 : 0 ≤ m * e := mul_nonneg hm he
  have me1 : m * e ≤ m * (1 / 10 ^ 9) := mul_le_mul_of_nonneg_left he1 hm
  have hA0 : 0 ≤ a * k - m * e := by nlinarith
  have hA1 : a * k - m * e ≤ a := by linarith
  have hB : m * (1 - 1 / 10 ^ 9) ≤ m * k + a * e := by linarith
  have hprod : ∀ v : ℝ, |v * a| ≤ (1 / 4 * m) * (1 + 1 / 10 ^ 9) →
      |v * (a * k - m * e)| ≤ 257 / 1024 * (m * k + a * e) := fun v hv => by
    have : |v * (a * k - m * e)| ≤ |v * a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left hA1 (abs_nonneg _)
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by linarith, ?_, ?_, ?_⟩
  · have hz0 : 0 ≤ z := by
      by_contra h
      have : z * a < 0 := mul_neg_of_neg_of_pos (not_le.mp h) ha
      have := (abs_le.mp hz).1; nlinarith
    have hz1 : z ≤ 1 := by
      by_contra h
      have : a < z * a := by nlinarith [not_le.mp h]
      have := (abs_le.mp hz).2; nlinarith
    have hzm : z * (m * e) ≤ m * e := by nlinarith
    have hzm0 : 0 ≤ z * (m * e) := mul_nonneg hz0 me0
    have h1 : |(z * a - m) * k| ≤ 1 / 4 * m := by
      rw [abs_mul, abs_of_nonneg hk0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hk1).trans hz
    have e1 : z * (a * k - m * e) - (m * k + a * e) = (z * a - m) * k - z * (m * e) - a * e := by ring
    rw [e1]
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith
  · apply hprod
    have := (rot_le hx hy hk0 hk1 he he1).1
    rwa [show (x * k - y * e) * a = x * a * k - y * a * e by ring]
  · apply hprod
    have := (rot_le hy hx hk0 hk1 he he1).2
    rwa [show (y * k + x * e) * a = y * a * k + x * a * e by ring]

/-! ### The frames in coordinates -/

section
variable {w : ℝ} (hw : Good w)

theorem kval_x : @kval WQ _ (valAt hw) frame.x = ![w - 2, 0, w * (w - 2)] := by
  funext i; fin_cases i <;> simp [kval, frame, ExactScalarVal.val, WQ.eval, WQ.evalL] <;> first | (left; ring) | ring
theorem kval_e1 : @kval WQ _ (valAt hw) frame.e1 = ![-(w * (w - 2)), 0, w - 2] := by
  funext i; fin_cases i <;> simp [kval, frame, ExactScalarVal.val, WQ.eval, WQ.evalL] <;> ring
theorem kval_e2 : @kval WQ _ (valAt hw) frame.e2 = ![0, 2 * (w ^ 2 - 2 * w - 1), 0] := by
  funext i; fin_cases i <;> simp [kval, frame, ExactScalarVal.val, WQ.eval, WQ.evalL]; ring
theorem kval_Z : @kval WQ _ (valAt hw) frame.Z = ![0, 1, 0] := by
  funext i; fin_cases i <;> simp [kval, frame, ExactScalarVal.val, WQ.eval, WQ.evalL]
theorem kval_E1 : @kval WQ _ (valAt hw) frame.E1 = ![-(w / 4), 0, 1 / 4] := by
  funext i; fin_cases i <;> simp [kval, frame, ExactScalarVal.val, WQ.eval, WQ.evalL]; ring
theorem kval_X : @kval WQ _ (valAt hw) frame.X = ![1 / 4, 0, w / 4] := by
  funext i; fin_cases i <;> simp [kval, frame, ExactScalarVal.val, WQ.eval, WQ.evalL]; ring
end

/-- `t²`. -/
noncomputable def s0 : ℝ := tribonacci ^ 2
/-- The length of `e₂` in the snub cube's frame. -/
noncomputable def L0 : ℝ := (4 - 4 * tribonacci + 12 * tribonacci ^ 2) / 7

theorem sval_x : kval scFrame.x = ![1, 0, s0] := by
  funext i; fin_cases i <;> simp [kval, scFrame, ExactScalarVal.val, tq, TribQ.val, s0]
theorem sval_e1 : kval scFrame.e1 = ![-s0, 0, 1] := by
  funext i; fin_cases i <;> simp [kval, scFrame, ExactScalarVal.val, tq, TribQ.val, s0]
theorem sval_e2 : kval scFrame.e2 = ![0, L0, 0] := by
  funext i; fin_cases i <;> simp [kval, scFrame, ExactScalarVal.val, tq, TribQ.val, L0]; ring
theorem sval_Z : kval scFrame.Z = ![0, 1, 0] := by
  funext i; fin_cases i <;> simp [kval, scFrame, ExactScalarVal.val, tq, TribQ.val]
theorem sval_E1 : kval scFrame.E1 = ![-(s0 / 4), 0, 1 / 4] := by
  funext i; fin_cases i <;> simp [kval, scFrame, ExactScalarVal.val, tq, TribQ.val, s0]; ring
theorem sval_X : kval scFrame.X = ![1 / 4, 0, s0 / 4] := by
  funext i; fin_cases i <;> simp [kval, scFrame, ExactScalarVal.val, tq, TribQ.val, s0]; ring

/-! ### The parameters -/

/-- The parameters of the curve: `t² ≤ w ≤ t² + 10⁻¹²`. -/
def OnCurve (w : ℝ) : Prop := s0 ≤ w ∧ w ≤ s0 + 1 / 10 ^ 12

theorem s0_bounds : (3.3829757679062 : ℝ) ≤ s0 ∧ s0 ≤ 3.3829757679063 := by
  obtain ⟨h1, h2⟩ := TribQ.tribonacci_sq_enclosure
  have a : (3.3829757679062 : ℚ) ≤ tribLo * tribLo := by norm_num [tribLo]
  have b : tribHi * tribHi ≤ (3.3829757679063 : ℚ) := by norm_num [tribHi]
  have a' : ((3.3829757679062 : ℚ) : ℝ) ≤ ((tribLo * tribLo : ℚ) : ℝ) := by exact_mod_cast a
  have b' : ((tribHi * tribHi : ℚ) : ℝ) ≤ ((3.3829757679063 : ℚ) : ℝ) := by exact_mod_cast b
  push_cast at a' b' h1 h2
  unfold s0
  constructor <;> [norm_num at a' ⊢; norm_num at b' ⊢] <;> linarith

theorem mR_s0 : WQ.mR s0 = 0 := by
  have h := tribonacci_cube
  unfold WQ.mR s0
  linear_combination (tribonacci ^ 3 + tribonacci ^ 2 - tribonacci + 1) * h

theorem OnCurve.good {w : ℝ} (h : OnCurve w) : Good w := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := s0_bounds
  refine ⟨by norm_num [wA]; linarith, by norm_num [wB]; linarith, ?_⟩
  have e : WQ.mR w = (w - s0) * (w * (w - 3) + s0 * (s0 - 3) + w * s0 - 1) := by
    have := mR_s0
    unfold WQ.mR at this ⊢
    linear_combination this
  rw [e]
  exact mul_nonneg (by linarith) (by nlinarith)

theorem L0_mul : L0 * (s0 - 2) = 2 * (s0 ^ 2 - 2 * s0 - 1) := by
  unfold L0 s0
  linear_combination (-2 * tribonacci - 6) / 7 * tribonacci_cube

theorem L0_pos : 0 < L0 := by
  obtain ⟨b1, b2⟩ := s0_bounds
  have := L0_mul
  by_contra h
  nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) (show (0 : ℝ) ≤ s0 - 2 by linarith)]

/-- The rotation between the two frames. -/
noncomputable def kk (w : ℝ) : ℝ := (1 + s0 * w) / (1 + w ^ 2)
noncomputable def ee (w : ℝ) : ℝ := (w - s0) / (1 + w ^ 2)

theorem kk_ee {w : ℝ} (h : OnCurve w) : 1 - 1 / 10 ^ 9 ≤ kk w ∧ kk w ≤ 1 ∧ 0 ≤ ee w ∧ ee w ≤ 1 / 10 ^ 9 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := s0_bounds
  have hp : 0 < 1 + w ^ 2 := by positivity
  unfold kk ee
  refine ⟨by rw [le_div_iff₀ hp]; nlinarith, by rw [div_le_iff₀ hp]; nlinarith, div_nonneg (by linarith) hp.le,
    by rw [div_le_iff₀ hp]; nlinarith⟩

/-! ### The regions -/

/-- The value of an exact vector at the parameter `w`. -/
noncomputable abbrev kv {w : ℝ} (hw : OnCurve w) (v : KVec WQ) : Fin 3 → ℝ := @kval WQ _ (valAt hw.good) v

theorem rdot_self_nonneg (a : Fin 3 → ℝ) : 0 ≤ rdot a a := by
  simp only [rdot]
  linarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]

section
variable {w : ℝ} (hw : OnCurve w) (u : Fin 3 → ℝ)

include hw in
theorem view_x : rdot u (kv hw frame.x) /
      rdot (kv hw frame.x) (kv hw frame.x) =
    (rdot u (kval scFrame.x) / rdot (kval scFrame.x) (kval scFrame.x) * kk w +
      rdot u (kval scFrame.e1) / rdot (kval scFrame.e1) (kval scFrame.e1) * ee w) / (w - 2) := by
  have hd : w - 2 ≠ 0 := by have := hw.1; have := s0_bounds.1; intro h; linarith
  have h1 : 1 + w ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s0 ^ 2 ≠ 0 := by positivity
  rw [show kv hw frame.x = _ from kval_x hw.good, sval_x, sval_e1]
  simp only [rdot, kk, ee, Matrix.cons_val]
  rw [show (w - 2) * (w - 2) + 0 * 0 + w * (w - 2) * (w * (w - 2)) = (w - 2) ^ 2 * (1 + w ^ 2) by ring,
    show (1 : ℝ) * 1 + 0 * 0 + s0 * s0 = 1 + s0 ^ 2 by ring,
    show -s0 * -s0 + 0 * 0 + 1 * 1 = 1 + s0 ^ 2 by ring]
  field_simp
  ring

include hw in
theorem view_e1 : rdot u (kv hw frame.e1) /
      rdot (kv hw frame.e1) (kv hw frame.e1) =
    (rdot u (kval scFrame.e1) / rdot (kval scFrame.e1) (kval scFrame.e1) * kk w -
      rdot u (kval scFrame.x) / rdot (kval scFrame.x) (kval scFrame.x) * ee w) / (w - 2) := by
  have hd : w - 2 ≠ 0 := by have := hw.1; have := s0_bounds.1; intro h; linarith
  have h1 : 1 + w ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s0 ^ 2 ≠ 0 := by positivity
  rw [show kv hw frame.e1 = _ from kval_e1 hw.good, sval_x, sval_e1]
  simp only [rdot, kk, ee, Matrix.cons_val]
  rw [show -(w * (w - 2)) * -(w * (w - 2)) + 0 * 0 + (w - 2) * (w - 2) = (w - 2) ^ 2 * (1 + w ^ 2) by ring,
    show (1 : ℝ) * 1 + 0 * 0 + s0 * s0 = 1 + s0 ^ 2 by ring,
    show -s0 * -s0 + 0 * 0 + 1 * 1 = 1 + s0 ^ 2 by ring]
  field_simp
  ring

include hw in
/-- The third coordinate does not grow. -/
theorem view_e2 : ∃ c, rdot u (kv hw frame.e2) /
      rdot (kv hw frame.e2) (kv hw frame.e2) = c / (w - 2) ∧
    |c| ≤ |rdot u (kval scFrame.e2) / rdot (kval scFrame.e2) (kval scFrame.e2)| := by
  obtain ⟨b1, b2⟩ := s0_bounds
  have hw1 := hw.1
  have hd : 0 < w - 2 := by linarith
  have hL := L0_pos
  have hq : 0 < 2 * (w ^ 2 - 2 * w - 1) := by nlinarith
  refine ⟨u 1 * ((w - 2) / (2 * (w ^ 2 - 2 * w - 1))), ?_, ?_⟩
  · rw [show kv hw frame.e2 = _ from kval_e2 hw.good]
    simp only [rdot, Matrix.cons_val]
    have hq' := hq.ne'
    generalize 2 * (w ^ 2 - 2 * w - 1) = G at hq'
    field_simp
    ring
  · rw [sval_e2]
    simp only [rdot, Matrix.cons_val]
    rw [show (u 0 * 0 + u 1 * L0 + u 2 * 0) / (0 * 0 + L0 * L0 + 0 * 0) = u 1 * (1 / L0) by field_simp; ring,
      abs_mul, abs_mul, abs_of_pos (div_pos hd hq), abs_of_pos (one_div_pos.mpr hL)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [div_le_div_iff₀ hq hL]
    have e : (2 * (w ^ 2 - 2 * w - 1) - (w - 2) * L0) * (s0 - 2) = 2 * ((w - s0) * ((w - 2) * (s0 - 2) + 1)) := by
      linear_combination -(w - 2) * L0_mul
    have h0 : 0 ≤ 2 * ((w - s0) * ((w - 2) * (s0 - 2) + 1)) := by
      have : 0 ≤ (w - 2) * (s0 - 2) := mul_nonneg hd.le (by linarith)
      have := mul_nonneg (sub_nonneg.mpr hw1) (by linarith : 0 ≤ (w - 2) * (s0 - 2) + 1)
      linarith
    rw [← e] at h0
    have := (mul_nonneg_iff_of_pos_right (show 0 < s0 - 2 by linarith)).mp h0
    linarith

include hw in
theorem rot_Z : rdot u (kv hw frame.Z) /
      rdot (kv hw frame.Z) (kv hw frame.Z) =
    rdot u (kval scFrame.Z) / rdot (kval scFrame.Z) (kval scFrame.Z) := by rw [show kv hw frame.Z = _ from kval_Z hw.good, sval_Z]

include hw in
theorem rot_E1 : rdot u (kv hw frame.E1) /
      rdot (kv hw frame.E1) (kv hw frame.E1) =
    rdot u (kval scFrame.E1) / rdot (kval scFrame.E1) (kval scFrame.E1) * kk w -
      rdot u (kval scFrame.X) / rdot (kval scFrame.X) (kval scFrame.X) * ee w := by
  have h1 : 1 + w ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s0 ^ 2 ≠ 0 := by positivity
  rw [show kv hw frame.E1 = _ from kval_E1 hw.good, sval_X, sval_E1]
  simp only [rdot, kk, ee, Matrix.cons_val]
  rw [show -(w / 4) * -(w / 4) + 0 * 0 + (1 / 4 : ℝ) * (1 / 4) = (1 + w ^ 2) / 16 by ring,
    show (1 / 4 : ℝ) * (1 / 4) + 0 * 0 + s0 / 4 * (s0 / 4) = (1 + s0 ^ 2) / 16 by ring,
    show -(s0 / 4) * -(s0 / 4) + 0 * 0 + (1 / 4 : ℝ) * (1 / 4) = (1 + s0 ^ 2) / 16 by ring]
  field_simp
  ring

include hw in
theorem rot_X : rdot u (kv hw frame.X) /
      rdot (kv hw frame.X) (kv hw frame.X) =
    rdot u (kval scFrame.X) / rdot (kval scFrame.X) (kval scFrame.X) * kk w +
      rdot u (kval scFrame.E1) / rdot (kval scFrame.E1) (kval scFrame.E1) * ee w := by
  have h1 : 1 + w ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s0 ^ 2 ≠ 0 := by positivity
  rw [show kv hw frame.X = _ from kval_X hw.good, sval_X, sval_E1]
  simp only [rdot, kk, ee, Matrix.cons_val]
  rw [show (1 / 4 : ℝ) * (1 / 4) + 0 * 0 + w / 4 * (w / 4) = (1 + w ^ 2) / 16 by ring,
    show (1 / 4 : ℝ) * (1 / 4) + 0 * 0 + s0 / 4 * (s0 / 4) = (1 + s0 ^ 2) / 16 by ring,
    show -(s0 / 4) * -(s0 / 4) + 0 * 0 + (1 / 4 : ℝ) * (1 / 4) = (1 + s0 ^ 2) / 16 by ring]
  field_simp
  ring
end

/-- The solid at the parameter `w`. -/
noncomputable def solid {w : ℝ} (hw : OnCurve w) (charts : List (ChartId × KTree)) : Set ℝ³ :=
  @KCert.hull WQ _ (valAt hw.good) (cert charts)

/-- **The caps hold along the curve**, for every positive multiple of the solid. -/
theorem capsHold (charts : List (ChartId × KTree)) (hc : (cert charts).check = true) {w : ℝ} (hw : OnCurve w)
    (s : ℝ) (hs : 0 < s) : CapsHold (s • solid hw charts) := by
  have hbox := @KCert.boxClaim WQ _ (valAt hw.good) (cert charts) hc
  have htube := @KCert.tubeClaim WQ _ (valAt hw.good) (cert charts) hc
  obtain ⟨hk, hk1, he, he1⟩ := kk_ee hw
  have hd : 0 < w - 2 := by linarith [hw.1, s0_bounds.1]
  have hxx := frame_pos.1
  -- The box region.
  have key : ∀ (p : MatrixPose) (v : Fin 3 → ℝ), p.relativeRotation = cayleyMatrix (v 0) (v 1) (v 2) →
      InCapView (kval scFrame.x) (kval scFrame.e1) (kval scFrame.e2) scMu0 p.view →
      InCapRot (kval scFrame.Z) (kval scFrame.E1) (kval scFrame.X) (scParams.R * scMu0) v →
      ¬ RupertPose p (solid hw charts) := by
    intro p v hR ⟨hpos, hv1, hv2⟩ ⟨hr0, hr1, hr2⟩
    have ha := div_pos hpos hxx
    obtain ⟨c, hc1, hc2⟩ := view_e2 hw p.view
    norm_num [scMu0, scParams] at hv1 hv2 hr0 hr1 hr2
    obtain ⟨q0, q1, q2⟩ := box_view (c := c) ha hv1 (hc2.trans hv2) (by simpa using hk) he (by simpa using he1)
    refine hbox p v hR ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    · have h := view_x hw p.view
      have h0 := div_pos q0 hd
      rw [← h] at h0
      have hn : 0 ≤ rdot (kv hw frame.x) (kv hw frame.x) := rdot_self_nonneg _
      exact (div_pos_iff.mp h0).elim (fun h => h.1) fun h => absurd h.2 (not_lt.mpr hn)
    · change |rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1)| ≤ ((129 / 1024 : ℚ) : ℝ) * (rdot p.view (kv hw frame.x) / rdot (kv hw frame.x) (kv hw frame.x))
      rw [view_e1 hw, view_x hw, abs_div, abs_of_pos hd, ← mul_div_assoc]
      push_cast
      exact div_le_div_of_nonneg_right q1 hd.le
    · change |rdot p.view (kv hw frame.e2) / rdot (kv hw frame.e2) (kv hw frame.e2)| ≤ ((129 / 1024 : ℚ) : ℝ) * (rdot p.view (kv hw frame.x) / rdot (kv hw frame.x) (kv hw frame.x))
      rw [hc1, view_x hw, abs_div, abs_of_pos hd, ← mul_div_assoc]
      push_cast
      exact div_le_div_of_nonneg_right q2 hd.le
    · change |rdot v (kv hw frame.Z) / rdot (kv hw frame.Z) (kv hw frame.Z)| ≤ ((2 : ℚ) : ℝ) * ((129 / 1024 : ℚ) : ℝ)
      rw [rot_Z hw]; push_cast; linarith
    · change |rdot v (kv hw frame.E1) / rdot (kv hw frame.E1) (kv hw frame.E1)| ≤ ((2 : ℚ) : ℝ) * ((129 / 1024 : ℚ) : ℝ)
      rw [rot_E1 hw]; push_cast
      linarith [(rot_le hr1 hr2 (by linarith) hk1 he he1).1]
    · change |rdot v (kv hw frame.X) / rdot (kv hw frame.X) (kv hw frame.X)| ≤ ((2 : ℚ) : ℝ) * ((129 / 1024 : ℚ) : ℝ)
      rw [rot_X hw]; push_cast
      linarith [(rot_le hr2 hr1 (by linarith) hk1 he he1).2]
  constructor
  · intro p v hR hview hrot hr
    exact key { p with innerOffset := s⁻¹ • p.innerOffset } v hR hview hrot (rupertPose_of_smul p _ s hs hr)
  · intro p v hR htb hr
    have hr' := rupertPose_of_smul p _ s hs hr
    obtain ⟨hpos, hm, hma, hc0, hz, hx, hy⟩ := htb
    simp only [template] at hpos hm hma hc0 hz hx hy
    have ha := div_pos hpos hxx
    set a := rdot p.view (kval scFrame.x) / rdot (kval scFrame.x) (kval scFrame.x) with hadef
    set b := rdot p.view (kval scFrame.e1) / rdot (kval scFrame.e1) (kval scFrame.e1) with hbdef
    set c0 := rdot p.view (kval scFrame.e2) / rdot (kval scFrame.e2) (kval scFrame.e2) with hcdef
    set z := rdot v (kval scFrame.Z) / rdot (kval scFrame.Z) (kval scFrame.Z) with hzdef
    set x := rdot v (kval scFrame.E1) / rdot (kval scFrame.E1) (kval scFrame.E1) with hxdef
    set y := rdot v (kval scFrame.X) / rdot (kval scFrame.X) (kval scFrame.X) with hydef
    norm_num [scTieMu0, scParams] at hma hc0 hz hx hy
    rw [← abs_mul] at hx hy
    rcases le_or_gt a (10 ^ 5 * -b) with htip | htip
    · -- The tube region.
      obtain ⟨c, hc1, hc2⟩ := view_e2 hw p.view
      obtain ⟨q0, q1, q2, q3, q4, q5⟩ := tube_region (c := c) (z := z) (x := x) (y := y) ha (neg_nonneg.mpr (by linarith))
        (by linarith) (hc2.trans (by linarith)) (by rw [abs_le] at hz ⊢; constructor <;> linarith)
        (by linarith) (by linarith) hk hk1 he he1 htip
      have eA : a * kk w - -b * ee w = a * kk w + b * ee w := by ring
      have eM : -((b * kk w - a * ee w) / (w - 2)) = (-b * kk w + a * ee w) / (w - 2) := by ring
      rw [eA] at q1 q3 q4 q5
      have hA := view_x hw p.view
      have hE := view_e1 hw p.view
      rw [← hadef, ← hbdef] at hE hA
      have hA0 : 0 < a * kk w + b * ee w := by
        have : 0 < a * kk w := mul_pos ha (by linarith)
        nlinarith
      refine htube { p with innerOffset := s⁻¹ • p.innerOffset } v hR ?_ hr'
      unfold InTube
      simp only [cert]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h0 := div_pos hA0 hd
        rw [← hA] at h0
        have hn : 0 ≤ rdot (kv hw frame.x) (kv hw frame.x) := rdot_self_nonneg _
        exact (div_pos_iff.mp h0).elim (fun h => h.1) fun h => absurd h.2 (not_lt.mpr hn)
      · change 0 ≤ -(rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1))
        rw [hE, eM]; exact div_nonneg q0 hd.le
      · change -(rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1)) ≤ ((171 / 512 : ℚ) : ℝ) * (rdot p.view (kv hw frame.x) / rdot (kv hw frame.x) (kv hw frame.x))
        rw [hE, hA, eM, ← mul_div_assoc]; push_cast; exact div_le_div_of_nonneg_right q1 hd.le
      · change |rdot p.view (kv hw frame.e2) / rdot (kv hw frame.e2) (kv hw frame.e2)| ≤ ((257 / 1024 : ℚ) : ℝ) * -(rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1))
        rw [hc1, hE, eM, abs_div, abs_of_pos hd, ← mul_div_assoc]; push_cast
        exact div_le_div_of_nonneg_right q2 hd.le
      · change |rdot v (kv hw frame.Z) / rdot (kv hw frame.Z) (kv hw frame.Z) * (rdot p.view (kv hw frame.x) / rdot (kv hw frame.x) (kv hw frame.x)) - ((1 : ℚ) : ℝ) * -(rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1))| ≤ ((257 / 1024 : ℚ) : ℝ) * -(rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1))
        rw [rot_Z hw, hE, hA, eM]; push_cast
        rw [← hzdef, one_mul, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hd, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right q3 hd.le
      · change |rdot v (kv hw frame.E1) / rdot (kv hw frame.E1) (kv hw frame.E1) * (rdot p.view (kv hw frame.x) / rdot (kv hw frame.x) (kv hw frame.x))| ≤ ((257 / 1024 : ℚ) : ℝ) * -(rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1))
        rw [rot_E1 hw, hE, hA, eM]; push_cast
        rw [← hxdef, ← hydef, ← mul_div_assoc, abs_div, abs_of_pos hd, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right q4 hd.le
      · change |rdot v (kv hw frame.X) / rdot (kv hw frame.X) (kv hw frame.X) * (rdot p.view (kv hw frame.x) / rdot (kv hw frame.x) (kv hw frame.x))| ≤ ((257 / 1024 : ℚ) : ℝ) * -(rdot p.view (kv hw frame.e1) / rdot (kv hw frame.e1) (kv hw frame.e1))
        rw [rot_X hw, hE, hA, eM]; push_cast
        rw [← hxdef, ← hydef, ← mul_div_assoc, abs_div, abs_of_pos hd, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right q5 hd.le
    · -- The tip lies in the box.
      have small : ∀ v : ℝ, |v * a| ≤ 5 / 4 * -b → |v| ≤ 1 / 4 := fun v hv => by
        rw [abs_mul, abs_of_pos ha] at hv
        by_contra h
        nlinarith [not_le.mp h]
      refine key { p with innerOffset := s⁻¹ • p.innerOffset } v hR ⟨hpos, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hr'
      · change |b| ≤ _ * a
        rw [abs_of_nonpos (by linarith)]; norm_num [scMu0]; linarith
      · change |c0| ≤ _ * a
        norm_num [scMu0]; linarith
      all_goals norm_num [scMu0, scParams]
      · exact small z (by rw [abs_le] at hz ⊢; constructor <;> linarith)
      · exact small x (by linarith)
      · exact small y (by linarith)

end SnubCube.Curve
