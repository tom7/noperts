module

public import Compact.LocalCheck

@[expose] public section

/-!
# The charts

**Point charts.** The view is `e + s (t₁ B₁ + t₂ B₂)`, and the vector part of the quaternion is `s r ∑ s ^ k_i l_i u_i W_i`, with scalar part `q`.
In region 1, `|t₁|, |t₂| ≤ 1` and `r = 1`, with variables `x₁ = t₁`, `x₂ = t₂`. In region 2, `t₁` or `t₂` is `1` or `-1` (four view faces `vf`), the other one is `x₁`,
and `r = x₂` is in `[0, 1]`. In both, one of the `u_i` is `1` or `-1` (six faces `rf`), and the other two are `a` and `b`.

**Curve charts.** The view is `e + t B₂ + s x B₁`; `t = x₁` is an ordinary variable. In region 1, `x = x₂` is in `[-1, 1]` and `r = 1`. In region 2, `x` is `1` or `-1`
(faces `vf = 0, 1`) and `r = x₂` is in `[0, 1]`.
-/

namespace Compact.Local

/-- A vector of integers. -/
structure IV where
  (a0 a1 a2 : Int)

/-- A multiple of the vector. -/
def IV.smul (c : Int) (v : IV) : IV := ⟨Int.mul c v.a0, Int.mul c v.a1, Int.mul c v.a2⟩

/-- The vector times a monomial. -/
def IV.term (e : Deg) (v : IV) : Term := ⟨e, v.a0, v.a1, v.a2⟩

/-- The data of a family of charts. -/
structure Spec where
  P : Solid
  (e B1 B2 W0 W1 W2 : IV)
  /-- The power of `s` in the third component of the rotation is `1 + k`; the first two have the power 1. -/
  k : Nat
  /-- The factor `l` of the third component. -/
  l : Int
  /-- The scalar part of the quaternion. -/
  q : Nat
  /-- The largest power of `s` for a contact. -/
  E : Nat
  /-- The chamber: `α t₁ + β t₂ ≥ 0` (point charts), or `α t + β s x ≥ 0` (curve charts). -/
  cham : List (Int × Int)
  /-- The denominators; they are bounds for the numerators also. -/
  den : V5 Nat
  /-- The normal of the mirror whose condition is used, if there is one. -/
  mir : Option Pt

/-- The sign: `-1` for odd numbers. -/
def sg (odd : Nat) : Int := match odd with | 0 => 1 | _ => -1

/-- `u_i` as a coefficient and an exponent for `a`, `b`. -/
def rface (rf i : Nat) : Int × (Nat × Nat) :=
  match Nat.beq (Nat.div rf 2) i with
  | true => (sg (Nat.mod rf 2), (0, 0))
  | false => match Nat.div rf 2, i with
    | 0, 1 => (1, (1, 0))
    | 0, _ => (1, (0, 1))
    | _, 0 => (1, (1, 0))
    | _, _ => (1, (0, 1))

/-- Component `i` of the rotation, in the direction `W`: `l u_i W`, times `s ^ p` and `x₂ ^ r`. -/
def rterm (rf i p r : Nat) (l : Int) (W : IV) : Term :=
  (W.smul (Int.mul l (rface rf i).1)).term ⟨p, 0, r, (rface rf i).2.1, (rface rf i).2.2⟩

/-- The rotation part; `r` is 0 in region 1 and 1 in region 2. -/
def Spec.rot (S : Spec) (rf r : Nat) : List Term :=
  [rterm rf 0 1 r 1 S.W0, rterm rf 1 1 r 1 S.W1, rterm rf 2 (Nat.succ S.k) r S.l S.W2]

/-- The degree of the inequality. -/
def Spec.deg (S : Spec) (dn : Deg) (r : Nat) : Deg :=
  match S.mir with
  | none => ⟨2 * (S.k + 1) + dn.x0 + S.E, dn.x1, 2 * r + dn.x2, 2, 2⟩
  | some _ => ⟨Nat.max (2 * (S.k + 1) + dn.x0 + S.E) (2 * (S.k + 1) + 2 * dn.x0), 2 * dn.x1, 3 * r + 2 * dn.x2, 2, 2⟩

/-- The chart with the view part `n` (degree `dn`) and the inequalities `cham` for the chamber. -/
def Spec.chart (S : Spec) (n : List Term) (dn : Deg) (cham : List (List STerm)) (rf r : Nat) : Chart where
  P := S.P
  n := n
  u := S.rot rf r
  q := S.q
  dn := dn
  du := ⟨Nat.succ S.k, 0, r, 1, 1⟩
  r := r
  cham := cham
  dc := ⟨1, 1, 1, 0, 0⟩
  den := S.den
  B := S.den
  d := S.deg dn r
  E := S.E
  b := width (Kb S.P S.E S.q (sumT n) (sumT (S.rot rf r)) * mu S.den (S.deg dn r))
  bs := width (Ks S.P (sumT n) * mu S.den dn)
  bc := width (16 * mu S.den ⟨1, 1, 1, 0, 0⟩)
  mir := S.mir

/-- The point chart for region 1 and the face `rf` of the rotations. -/
def Spec.pt1 (S : Spec) (rf : Nat) : Chart :=
  S.chart [S.e.term ⟨0, 0, 0, 0, 0⟩, S.B1.term ⟨1, 1, 0, 0, 0⟩, S.B2.term ⟨1, 0, 1, 0, 0⟩] ⟨1, 1, 1, 0, 0⟩
    (S.cham.map fun c => [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨0, 0, 1, 0, 0⟩, c.2⟩]) rf 0

/-- The point chart for region 2, the view face `vf` and the face `rf` of the rotations. -/
def Spec.pt2 (S : Spec) (vf rf : Nat) : Chart :=
  match Nat.div vf 2 with
  | 0 => S.chart [S.e.term ⟨0, 0, 0, 0, 0⟩, (S.B1.smul (sg (Nat.mod vf 2))).term ⟨1, 0, 0, 0, 0⟩, S.B2.term ⟨1, 1, 0, 0, 0⟩] ⟨1, 1, 0, 0, 0⟩
    (S.cham.map fun c => [⟨⟨0, 0, 0, 0, 0⟩, Int.mul (sg (Nat.mod vf 2)) c.1⟩, ⟨⟨0, 1, 0, 0, 0⟩, c.2⟩]) rf 1
  | _ => S.chart [S.e.term ⟨0, 0, 0, 0, 0⟩, S.B1.term ⟨1, 1, 0, 0, 0⟩, (S.B2.smul (sg (Nat.mod vf 2))).term ⟨1, 0, 0, 0, 0⟩] ⟨1, 1, 0, 0, 0⟩
    (S.cham.map fun c => [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨0, 0, 0, 0, 0⟩, Int.mul (sg (Nat.mod vf 2)) c.2⟩]) rf 1

/-- The curve chart for region 1. -/
def Spec.cv1 (S : Spec) (rf : Nat) : Chart :=
  S.chart [S.e.term ⟨0, 0, 0, 0, 0⟩, S.B2.term ⟨0, 1, 0, 0, 0⟩, S.B1.term ⟨1, 0, 1, 0, 0⟩] ⟨1, 1, 1, 0, 0⟩
    (S.cham.map fun c => [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨1, 0, 1, 0, 0⟩, c.2⟩]) rf 0

/-- The curve chart for region 2 and the view face `vf`. -/
def Spec.cv2 (S : Spec) (vf rf : Nat) : Chart :=
  S.chart [S.e.term ⟨0, 0, 0, 0, 0⟩, S.B2.term ⟨0, 1, 0, 0, 0⟩, (S.B1.smul (sg vf)).term ⟨1, 0, 0, 0, 0⟩] ⟨1, 1, 0, 0, 0⟩
    (S.cham.map fun c => [⟨⟨0, 1, 0, 0, 0⟩, c.1⟩, ⟨⟨1, 0, 0, 0, 0⟩, Int.mul (sg vf) c.2⟩]) rf 1

end Compact.Local

end
