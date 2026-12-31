module

public import MinimalityExtra.TricappedOneCloseFaceCombination
public import MinimalityExtra.TricappedOneCloseFacePolynomial
public import MinimalityExtra.TricappedTieOfTwoFacesClosed

/-!
# A tricapped tetrahedron with one close outer face is locally Rupert

Proof of `TricappedWithSecondOuterFaceCloseAndThirdNotCloseIsLocallyRupert`.

`Nums.Dom.false_of_gram` needs `T W₀ < H I` or `0 < G₀`. One of the two is always true, because
`F z (H I - T W₀) + s₀ (D + z) G₀ / a > 0` where `s₀ = t a - d - e > 0`. In the letters
`x = 1/c, v = n/c, h = d/c, s = s₀/c, y = z/a, w = b/c - 1 - y` the left side is `c³ (u p(x) + s Q(x)) / (A C g)`,
both `p` and `Q` are smallest at `x = 1`, and at `x = 1` the combination is a polynomial with nonnegative coefficients.

* `Positive.combined`: `0 < u p(x) + s Q(x)`.
* `Nums.Dom.condition`: `T W₀ < H I ∨ 0 < G₀`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open MinimalityExtra

namespace Minimality.OneClose

noncomputable section

namespace Positive

/-! ### The normalized letters -/

def mm (y w : ℝ) : ℝ := 1 + y + w
def CC (v : ℝ) : ℝ := 1 + v
def gg (v y w : ℝ) : ℝ := mm y w + v
def AA (v h s y w : ℝ) : ℝ := gg v y w + h + s
def uu (v h s y w : ℝ) : ℝ := mm y w * AA v h s y w
def RR (v h s y w : ℝ) : ℝ := gg v y w + s + y * AA v h s y w
def ZZ (v h s y w : ℝ) : ℝ := s + y * AA v h s y w
def MM (v h s y w : ℝ) : ℝ := AA v h s y w + 1 + y * AA v h s y w
def kk (v h s y w : ℝ) : ℝ := uu v h s y w - h
def ll (v h s y w : ℝ) : ℝ := kk v h s y w - CC v
def LL (v h s y w : ℝ) : ℝ := uu v h s y w + v * h
def ii (v h s y w : ℝ) : ℝ := AA v h s y w * gg v y w + y * (AA v h s y w + 1) * v
def BB (x v h s y w : ℝ) : ℝ := y * v * (uu v h s y w - x)
def JJ (x v h s y w : ℝ) : ℝ := y * (uu v h s y w * (uu v h s y w + mm y w) - x * (uu v h s y w - v))
def tt (x v h s y w : ℝ) : ℝ := gg v y w * (RR v h s y w + ii v h s y w) - BB x v h s y w
def pp (x v h s y w : ℝ) : ℝ :=
  (gg v y w + x) * y * AA v h s y w * (LL v h s y w * ii v h s y w - gg v y w * CC v * RR v h s y w)
    - ZZ v h s y w * (x * (AA v h s y w * CC v + kk v h s y w) * ii v h s y w
      + gg v y w * CC v * (y * AA v h s y w * (uu v h s y w + mm y w - x) - (AA v h s y w + 1) * RR v h s y w))
def QQ (x v h s y w : ℝ) : ℝ :=
  (LL v h s y w - x * CC v - x * (RR v h s y w + x) * ll v h s y w / ((gg v y w + x) * MM v h s y w))
      * MM v h s y w * tt x v h s y w
    - ((gg v y w + x) * CC v * MM v h s y w + x * ll v h s y w) * BB x v h s y w
    - (RR v h s y w * CC v + LL v h s y w) * JJ x v h s y w
def Delta (v h s y w : ℝ) : ℝ :=
  MM v h s y w * (CC v * gg v y w * (RR v h s y w + ii v h s y w) - (LL v h s y w + gg v y w * CC v) * y * v)
    - (RR v h s y w * CC v + LL v h s y w) * y * (uu v h s y w - v)

/-! ### Signs -/

structure Orth (v h s y w : ℝ) : Prop where
  v0 : 0 ≤ v
  h0 : 0 ≤ h
  s0 : 0 ≤ s
  y0 : 0 < y
  w0 : 0 ≤ w

namespace Orth

variable {v h s y w : ℝ} (o : Orth v h s y w)
include o

theorem m1 : 1 ≤ mm y w := by unfold mm; linarith only [o.y0, o.w0]
theorem C1 : 1 ≤ CC v := by unfold CC; linarith only [o.v0]
theorem mg : mm y w ≤ gg v y w := by unfold gg; linarith only [o.v0]
theorem g1 : 1 ≤ gg v y w := o.m1.trans o.mg
theorem gA : gg v y w ≤ AA v h s y w := by unfold AA; linarith only [o.h0, o.s0]
theorem A1 : 1 ≤ AA v h s y w := o.g1.trans o.gA
theorem m0 : 0 < mm y w := one_pos.trans_le o.m1
theorem C0 : 0 < CC v := one_pos.trans_le o.C1
theorem g0 : 0 < gg v y w := one_pos.trans_le o.g1
theorem A0 : 0 < AA v h s y w := one_pos.trans_le o.A1
theorem u0 : 0 < uu v h s y w := mul_pos o.m0 o.A0
theorem Z0 : 0 ≤ ZZ v h s y w := add_nonneg o.s0 (mul_nonneg o.y0.le o.A0.le)
theorem R0 : 0 < RR v h s y w :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg o.g0 o.s0) (mul_nonneg o.y0.le o.A0.le)
theorem M0 : 0 < MM v h s y w :=
  add_pos_of_pos_of_nonneg (add_pos o.A0 one_pos) (mul_nonneg o.y0.le o.A0.le)
theorem i0 : 0 ≤ ii v h s y w :=
  add_nonneg (mul_nonneg o.A0.le o.g0.le) (mul_nonneg (mul_nonneg o.y0.le (add_nonneg o.A0.le one_pos.le)) o.v0)
theorem u1 : 1 ≤ uu v h s y w := one_le_mul_of_one_le_of_one_le o.m1 o.A1
theorem L0 : 0 ≤ LL v h s y w := add_nonneg o.u0.le (mul_nonneg o.v0 o.h0)
theorem LgA : LL v h s y w ≤ gg v y w * AA v h s y w := by
  have e : gg v y w * AA v h s y w - LL v h s y w = v * (AA v h s y w - h) := by
    unfold LL uu gg; ring
  have : 0 ≤ AA v h s y w - h := by unfold AA; linarith only [o.g0, o.s0]
  linarith only [e, mul_nonneg o.v0 this]
theorem l0 : 0 ≤ ll v h s y w := by
  have e : ll v h s y w = mm y w * (gg v y w + s) + (mm y w - 1) * h - CC v := by
    unfold ll kk uu AA; ring
  have h1 : CC v ≤ gg v y w := by unfold CC gg; linarith only [o.m1]
  have h2 : gg v y w ≤ mm y w * (gg v y w + s) :=
    (le_add_of_nonneg_right o.s0).trans (le_mul_of_one_le_left (add_pos_of_pos_of_nonneg o.g0 o.s0).le o.m1)
  linarith only [e, h1, h2, mul_nonneg (sub_nonneg.2 o.m1) o.h0]

theorem t_pos {x : ℝ} (x0 : 0 ≤ x) : 0 < tt x v h s y w := by
  have e : tt x v h s y w = gg v y w * RR v h s y w + AA v h s y w * gg v y w ^ 2
      + y * v * (v * AA v h s y w + gg v y w) + x * y * v := by
    unfold tt BB ii uu gg; ring
  rw [e]
  have g0 := o.g0
  have A0 := o.A0
  have R0 := o.R0
  have v0 := o.v0
  have y0 := o.y0
  positivity

theorem Delta_nonneg : 0 ≤ Delta v h s y w := by
  have g0 := o.g0
  have A0 := o.A0
  have v0 := o.v0
  have y0 := o.y0
  have C0 := o.C0
  have M0 := o.M0
  have u0 := o.u0
  have L0 := o.L0
  have e : Delta v h s y w =
      MM v h s y w * (CC v * (gg v y w * (gg v y w + s) + y * v * (AA v h s y w - gg v y w)))
      + MM v h s y w * (y * v * (CC v * gg v y w * (AA v h s y w + 1) - LL v h s y w))
      + (MM v h s y w * CC v * AA v h s y w * gg v y w ^ 2 - LL v h s y w * y * uu v h s y w)
      + CC v * y * uu v h s y w * (MM v h s y w - RR v h s y w)
      + (RR v h s y w * CC v + LL v h s y w) * y * v := by
    unfold Delta ii RR uu gg; ring
  have h20 : 0 ≤ AA v h s y w - gg v y w := sub_nonneg.2 o.gA
  have h21 : 0 ≤ CC v * gg v y w * (AA v h s y w + 1) - LL v h s y w := by
    have h1 : gg v y w * AA v h s y w ≤ CC v * gg v y w * (AA v h s y w + 1) :=
      mul_le_mul (le_mul_of_one_le_left g0.le o.C1) (by linarith only) A0.le (mul_nonneg C0.le g0.le)
    linarith only [h1, o.LgA]
  have h22 : 0 ≤ MM v h s y w * CC v * AA v h s y w * gg v y w ^ 2 - LL v h s y w * y * uu v h s y w := by
    have h1 : AA v h s y w * (1 + y) ≤ MM v h s y w := by unfold MM; linarith only
    have h2 : mm y w * y ≤ CC v * gg v y w * (1 + y) :=
      mul_le_mul (o.mg.trans (le_mul_of_one_le_left g0.le o.C1)) (by linarith only) y0.le (mul_nonneg C0.le g0.le)
    have h3 : LL v h s y w * y * uu v h s y w ≤ gg v y w * AA v h s y w * y * uu v h s y w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right o.LgA y0.le) u0.le
    have h4 : AA v h s y w * (1 + y) * CC v * AA v h s y w * gg v y w ^ 2
        ≤ MM v h s y w * CC v * AA v h s y w * gg v y w ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 C0.le) A0.le)
        (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (AA v h s y w)) g0.le)
    have e1 : gg v y w * AA v h s y w * y * uu v h s y w = AA v h s y w ^ 2 * gg v y w * (mm y w * y) := by
      unfold uu; ring
    have e2 : AA v h s y w ^ 2 * gg v y w * (CC v * gg v y w * (1 + y))
        = AA v h s y w * (1 + y) * CC v * AA v h s y w * gg v y w ^ 2 := by ring
    linarith only [h3, h4, h5, e1, e2]
  have hMR : 0 ≤ MM v h s y w - RR v h s y w := by
    have e1 : MM v h s y w - RR v h s y w = 1 + h := by unfold MM RR AA; ring
    linarith only [e1, o.h0]
  rw [e]
  have R0 := o.R0
  have s0 := o.s0
  positivity

theorem p_le {x : ℝ} (x1 : x ≤ 1) : pp 1 v h s y w ≤ pp x v h s y w := by
  have e : pp x v h s y w - pp 1 v h s y w = (1 - x) *
      ((s * (AA v h s y w * CC v + kk v h s y w) + y * AA v h s y w * CC v * (AA v h s y w - h)) * ii v h s y w
        + y * AA v h s y w * gg v y w ^ 2 * CC v) := by
    unfold pp ZZ RR LL kk CC; ring
  have h1 : 0 ≤ AA v h s y w - h := by unfold AA; linarith only [o.g0, o.s0]
  have h2 : 0 ≤ kk v h s y w := by
    have := o.l0; unfold ll at this; linarith only [this, o.C0]
  have g0 := o.g0
  have A0 := o.A0
  have C0 := o.C0
  have y0 := o.y0
  have s0 := o.s0
  have i0 := o.i0
  have := sub_nonneg.2 x1
  refine sub_nonneg.1 (e ▸ ?_)
  positivity

theorem Q_le {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : QQ 1 v h s y w ≤ QQ x v h s y w := by
  have g0 := o.g0
  have M0 := o.M0
  have f0 : gg v y w + x ≠ 0 := (add_pos_of_pos_of_nonneg g0 x0).ne'
  have f1 : gg v y w + 1 ≠ 0 := (add_pos g0 one_pos).ne'
  have e : QQ x v h s y w - QQ 1 v h s y w = (1 - x) * Delta v h s y w
      + ll v h s y w * ((1 - x) * (gg v y w * (RR v h s y w + ii v h s y w))
        + ZZ v h s y w * (tt 1 v h s y w / (gg v y w + 1) - x * tt x v h s y w / (gg v y w + x))) := by
    have eR : RR v h s y w = gg v y w + ZZ v h s y w := by unfold RR ZZ; ring
    have M0' := M0.ne'
    unfold QQ Delta tt BB JJ
    rw [eR]
    field_simp
    ring
  have e2 : tt 1 v h s y w / (gg v y w + 1) - x * tt x v h s y w / (gg v y w + x)
      = (1 - x) * (gg v y w * tt 1 v h s y w + x * (gg v y w + 1) * y * v)
        / ((gg v y w + x) * (gg v y w + 1)) := by
    have et : tt x v h s y w = tt 1 v h s y w - (1 - x) * y * v := by unfold tt BB; ring
    rw [et]; field_simp; ring
  have x1' := sub_nonneg.2 x1
  have t1 := o.t_pos (x := 1) zero_le_one
  have y0 := o.y0
  have v0 := o.v0
  have h3 : 0 ≤ tt 1 v h s y w / (gg v y w + 1) - x * tt x v h s y w / (gg v y w + x) := by
    rw [e2]; positivity
  have l0 := o.l0
  have Z0 := o.Z0
  have R0 := o.R0
  have i0 := o.i0
  have D0 := o.Delta_nonneg
  refine sub_nonneg.1 (e ▸ ?_)
  positivity

/-- **The combination of the two conditions is positive.** -/
theorem combined {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 < uu v h s y w * pp x v h s y w + s * QQ x v h s y w := by
  have f1 : 0 < gg v y w + 1 := add_pos o.g0 one_pos
  have P := form_nonneg o.v0 o.h0 o.s0 o.y0.le o.w0
  have e : form 1 v h s y w = (gg v y w + 1) * (uu v h s y w * pp 1 v h s y w + s * QQ 1 v h s y w)
      - 2 * (s + y) ^ 2 := by
    have M0 := o.M0.ne'
    have f0 := f1.ne'
    have eq : (gg v y w + 1) * QQ 1 v h s y w =
        ((LL v h s y w - CC v) * (gg v y w + 1) * MM v h s y w - (RR v h s y w + 1) * ll v h s y w) * tt 1 v h s y w
          - (gg v y w + 1) * ((gg v y w + 1) * CC v * MM v h s y w + ll v h s y w) * BB 1 v h s y w
          - (gg v y w + 1) * (RR v h s y w * CC v + LL v h s y w) * JJ 1 v h s y w := by
      unfold QQ; field_simp
    have ef : form 1 v h s y w = uu v h s y w * (gg v y w + 1) * pp 1 v h s y w
        + s * (((LL v h s y w - CC v) * (gg v y w + 1) * MM v h s y w - (RR v h s y w + 1) * ll v h s y w)
              * tt 1 v h s y w
            - (gg v y w + 1) * ((gg v y w + 1) * CC v * MM v h s y w + ll v h s y w) * BB 1 v h s y w
            - (gg v y w + 1) * (RR v h s y w * CC v + LL v h s y w) * JJ 1 v h s y w)
        - (s + y) * (s + y) - (s + y) * (s + y) := by
      unfold pp tt BB JJ; simp only [one_mul]; rfl
    rw [ef, ← eq]
    ring
  have h1 : 0 < (gg v y w + 1) * (uu v h s y w * pp 1 v h s y w + s * QQ 1 v h s y w) := by
    have : 0 < 2 * (s + y) ^ 2 := by have := add_pos_of_nonneg_of_pos o.s0 o.y0; positivity
    linarith only [P, e, this]
  have h2 := pos_of_mul_pos_right h1 f1.le
  have h3 := mul_le_mul_of_nonneg_left (o.p_le x1) o.u0.le
  have h4 := mul_le_mul_of_nonneg_left (o.Q_le x0 x1) o.s0
  linarith only [h2, h3, h4]

end Orth

example : Orth 0 0 0 1 0 := ⟨le_rfl, le_rfl, le_rfl, one_pos, le_rfl⟩

/-! ### The numbers of a shape in the normalized letters -/

/-- The shape with normalized letters `x, v, h, s, y, w`. -/
def nums' (x v h s y w : ℝ) : Nums :=
  ⟨uu v h s y w / x, mm y w / x, 1 / x, v / x, (uu v h s y w - h) / CC v, y * uu v h s y w / x⟩

theorem condition_nums {x v h s y w : ℝ} (o : Orth v h s y w) (x0 : 0 < x) (x1 : x ≤ 1) :
    let N := nums' x v h s y w
    N.T * N.W0 < N.H N.I ∨ 0 < N.G0 := by
  intro N
  have xn := x0.ne'
  have m0 := o.m0
  have C0 := o.C0
  have g0 := o.g0
  have A0 := o.A0
  have u0 := o.u0
  have M0 := o.M0
  have y0 := o.y0
  have s0 := o.s0
  have f0 : 0 < gg v y w + x := add_pos g0 x0
  have mn := m0.ne'
  have Cn := C0.ne'
  have gn := g0.ne'
  have An := A0.ne'
  have un := u0.ne'
  have Mn := M0.ne'
  have fn := f0.ne'
  have yn := y0.ne'
  have et : N.t = 1 / mm y w := by
    change (1 / x) / (mm y w / x) = _; field_simp
  have ee : N.e = gg v y w / x := by
    change mm y w / x + v / x = _; unfold gg; ring
  have ed : N.d = h / x := by
    change uu v h s y w / x - (uu v h s y w - h) / CC v * (1 / x + v / x) = _
    rw [show 1 / x + v / x = CC v / x by unfold CC; ring]; field_simp; ring
  have eE : N.E = mm y w / gg v y w := by
    change (mm y w / x) / N.e = _; rw [ee]; field_simp
  have eN : N.N = v / gg v y w := by
    change (v / x) / N.e = _; rw [ee]; field_simp
  have eF : N.F = (gg v y w + x) / x := by
    change 1 + N.e = _; rw [ee]; field_simp; ring
  have eD : N.D = (uu v h s y w + mm y w) / x := by
    change uu v h s y w / x + mm y w / x = _; ring
  have eDz : N.D + N.z = mm y w * MM v h s y w / x := by
    rw [eD]; change _ + y * uu v h s y w / x = _; unfold MM uu; ring
  have eP : N.P = 1 + RR v h s y w / x := by
    change 1 + N.t * (uu v h s y w / x + y * uu v h s y w / x) - N.d = _
    rw [et, ed]; unfold RR uu AA; field_simp; ring
  have eI : N.I = mm y w * ii v h s y w / (gg v y w * x) := by
    change uu v h s y w / x + y * uu v h s y w / x * N.D * N.N / (uu v h s y w / x) = _
    rw [eD, eN]; unfold ii uu; field_simp
  have eB : N.B0 = BB x v h s y w / (x * gg v y w) := by
    change y * uu v h s y w / x * N.N * (1 - 1 / (uu v h s y w / x)) = _
    rw [eN]; unfold BB; field_simp
  have eK : N.K = ll v h s y w / (CC v * MM v h s y w) := by
    change (mm y w / x) * ((uu v h s y w - h) / CC v - 1) / (N.D + N.z) = _
    rw [eDz]; unfold ll kk; field_simp
  have eJ : N.J0 = JJ x v h s y w / (x * gg v y w * MM v h s y w) := by
    change y * uu v h s y w / x * N.E * (N.D - 1 + (v / x) / (uu v h s y w / x)) / (N.D + N.z) = _
    rw [eDz, eE, eD]; unfold JJ; field_simp; ring
  have eU : N.U = (LL v h s y w - x * CC v) / (x * CC v) := by
    change uu v h s y w / x - v / x * ((uu v h s y w - h) / CC v) - 1 = _
    unfold LL CC; unfold CC at Cn; field_simp; ring
  have eT : N.T = (uu v h s y w + mm y w) / x * (ZZ v h s y w / x)
      / ((gg v y w + x) / x * (y * uu v h s y w / x)) - 1 := by
    have e : N.P - N.F = ZZ v h s y w / x := by
      rw [eP, eF]; unfold RR ZZ; field_simp; ring
    change N.D * (N.P - N.F) / (N.F * (y * uu v h s y w / x)) - 1 = _
    rw [e, eD, eF]
  have zn : N.z = y * uu v h s y w / x := rfl
  have bn : N.b = mm y w / x := rfl
  -- the two conditions
  have c1 : CC v * gg v y w * N.F * N.z * (N.H N.I - N.T * N.W0)
      = (1 / x) ^ 3 * mm y w * pp x v h s y w := by
    unfold Nums.W0 Nums.X Nums.H Nums.J
    rw [eU, eK, eJ, eI, eB, eP, eF, eE, eT, zn, bn]
    have eR : RR v h s y w = gg v y w + ZZ v h s y w := by unfold RR ZZ; ring
    unfold pp
    rw [eR]
    unfold BB JJ ii MM ll kk LL uu
    unfold gg CC
    simp only [gg, CC, MM] at gn Cn fn Mn
    generalize mm y w = m at *
    generalize AA v h s y w = A at *
    generalize ZZ v h s y w = Z at *
    field_simp
    ring
  have c2 : CC v * gg v y w * MM v h s y w * N.G0 = (1 / x) ^ 2 * QQ x v h s y w := by
    unfold Nums.G0
    rw [eU, eK, eJ, eI, eB, eP, eF, eE]
    unfold QQ tt
    have eR : RR v h s y w = gg v y w + ZZ v h s y w := by unfold RR ZZ; ring
    rw [eR]
    unfold BB JJ ii MM ll kk LL uu
    unfold gg CC
    simp only [gg, CC, MM] at gn Cn fn Mn
    generalize mm y w = m at *
    generalize AA v h s y w = A at *
    generalize ZZ v h s y w = Z at *
    field_simp
    ring
  have C := o.combined x0.le x1
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  have F0 : 0 < N.F := by rw [eF]; positivity
  have z0 : 0 < N.z := by rw [zn]; positivity
  have e1 : (1 / x) ^ 3 * mm y w * pp x v h s y w ≤ 0 :=
    c1 ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hc.1)
  have e2 : (1 / x) ^ 2 * QQ x v h s y w ≤ 0 :=
    c2 ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.2
  have p0 : pp x v h s y w ≤ 0 :=
    nonpos_of_mul_nonpos_right e1 (by positivity)
  have q0 : QQ x v h s y w ≤ 0 :=
    nonpos_of_mul_nonpos_right e2 (by positivity)
  have := mul_nonpos_of_nonneg_of_nonpos u0.le p0
  have := mul_nonpos_of_nonneg_of_nonpos s0 q0
  linarith only [C, ‹uu v h s y w * pp x v h s y w ≤ 0›, this]

end Positive

open Minimality.OneClose.Positive

/-- **On the whole domain, `T W₀ < H I` or `0 < G₀`.** -/
theorem Nums.Dom.condition {N : Nums} (h : N.Dom) : N.T * N.W0 < N.H N.I ∨ 0 < N.G0 := by
  have c0 := h.c_pos
  have b0 := h.b_pos
  have a0 := h.a_pos
  have cn := c0.ne'
  have bn := b0.ne'
  have an := a0.ne'
  set x := 1 / N.c with hx
  set v := N.n / N.c with hv
  set hh := N.d / N.c with hhh
  set s := (N.t * N.a - N.d - N.e) / N.c with hs
  set y := N.z / N.a with hy
  set w := N.b / N.c - 1 - N.z / N.a with hw
  have o : Orth v hh s y w := by
    refine ⟨div_nonneg h.n0 c0.le, div_nonneg h.d0 c0.le, ?_, div_pos h.z0 a0, ?_⟩
    · exact div_nonneg (by linarith only [h.s0]) c0.le
    · have e : w = (N.a * (N.b - N.c) - N.z * N.c) / (N.a * N.c) := by rw [hw]; field_simp
      rw [e]; exact div_nonneg (sub_nonneg.2 h.zu) (mul_pos a0 c0).le
  have em : mm y w = N.b / N.c := by unfold mm; rw [hw, hy]; ring
  have eA : AA v hh s y w = N.a / N.b := by
    unfold AA gg; rw [em, hv, hhh, hs]; unfold Nums.t Nums.e; field_simp; ring
  have eu : uu v hh s y w = N.a / N.c := by unfold uu; rw [em, eA]; field_simp
  have eC : CC v = (N.c + N.n) / N.c := by unfold CC; rw [hv]; field_simp
  have cn' : N.c + N.n ≠ 0 := (add_pos_of_pos_of_nonneg c0 h.n0).ne'
  have E : nums' x v hh s y w = N := by
    have e1 : uu v hh s y w / x = N.a := by rw [eu, hx]; field_simp
    have e2 : mm y w / x = N.b := by rw [em, hx]; field_simp
    have e3 : 1 / x = N.c := by rw [hx, one_div_one_div]
    have e4 : v / x = N.n := by rw [hv, hx]; field_simp
    have e5 : (uu v hh s y w - hh) / CC v = N.k := by
      rw [eu, eC, hhh]; unfold Nums.d; field_simp; ring
    have e6 : y * uu v hh s y w / x = N.z := by rw [eu, hy, hx]; field_simp
    unfold nums'
    rw [e1, e2, e3, e4, e5, e6]
  have := condition_nums (x := x) o (one_div_pos.2 c0) ((div_le_one c0).2 h.c1)
  rwa [E] at this

end

end Minimality.OneClose

namespace MinimalityExtra

open Minimality.OneClose

theorem tricappedWithSecondOuterFaceCloseAndThirdNotCloseIsLocallyRupert :
    TricappedWithSecondOuterFaceCloseAndThirdNotCloseIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h3 h2 h12 h13 h23
  by_cases h12' : b₁₂ + 1 < d₁ + d₃
  · by_contra hN
    have E := eightRows hS c1 c2 c3 h3 h2 h12 h12' h13 h23 hN
    exact E.shape.dom.false_of_gram (E.rows.gram E.shape E.A') (real_inner_self_pos.2 E.ne) E.shape.dom.condition
  · exact tricappedWithTwoParallelFacesIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3
      (by linarith) (by linarith) (Or.inr (Or.inr ⟨h13, h23⟩))

/-! The conditions on the numbers can hold together (with `D_i > 0` and `b_ij b_ji > d_i d_j`, which every such solid has). -/
example : let d₁ : ℝ := 19 / 5; let d₂ : ℝ := 7 / 10; let d₃ : ℝ := 5 / 4; let b₁₂ : ℝ := 71 / 20; let b₁₃ : ℝ := 63 / 20
    let b₂₁ : ℝ := 7 / 4; let b₂₃ : ℝ := 7 / 10; let b₃₁ : ℝ := 19 / 10; let b₃₂ : ℝ := 7 / 5
    1 ≤ d₃ ∧ d₂ < 1 ∧ b₁₂ ≤ d₁ ∧ b₁₃ ≤ d₁ ∧ b₂₃ ≤ d₂ ∧ d₁ * d₂ < b₁₂ * b₂₁ ∧ d₁ * d₃ < b₁₃ * b₃₁ ∧ d₂ * d₃ < b₂₃ * b₃₂ := by
  norm_num

end MinimalityExtra
