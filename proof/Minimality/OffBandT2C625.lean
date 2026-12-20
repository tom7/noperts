module

public import Minimality.OffBandT2Res4
public import Minimality.OffBandT2G0

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Minimality.OffBandT2C625

open Minimality Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2G0

/-! Parametrisation (a b c d E f w), e = E + 1. -/
def Pp (a b c d E f : ℝ) : ℝ := (1 - c) * (d + E) + f * (a + b)
def Xx (a b c d E f : ℝ) : ℝ := E * (a + c - 1) - b * (d + f)
def Z0 (a b c d E f : ℝ) : ℝ := Pp a b c d E f * (a - 1) + Xx a b c d E f * (d - 1)
def Z1 (a b c d E f : ℝ) : ℝ := Pp a b c d E f * b + Xx a b c d E f * (E + 1)
def Z2 (a b c d E f : ℝ) : ℝ := Pp a b c d E f * c + Xx a b c d E f * f
def pp (a b c d E f w : ℝ) : ℝ := a + w * Z0 a b c d E f
def qq (a b c d E f w : ℝ) : ℝ := b + w * Z1 a b c d E f
def rr (a b c d E f w : ℝ) : ℝ := c + w * Z2 a b c d E f
def WW (a b c d E f w : ℝ) : ℝ := qq a b c d E f w + rr a b c d E f w - 1
def f1 (a b c d E f w : ℝ) : ℝ := d * rr a b c d E f w - f * pp a b c d E f w
def bep (a b c d E f w : ℝ) : ℝ := rr a b c d E f w * E - f * (qq a b c d E f w - 1)
def F1 (b c E f : ℝ) : ℝ := c * E - b * f
def Kk (a b c d E f : ℝ) : ℝ := Pp a b c d E f + (E + 1) * Xx a b c d E f
def gg (a b c d E f : ℝ) : ℝ := d + E + f - Pp a b c d E f
def hg (a b c d E f w : ℝ) : ℝ := w * gg a b c d E f - 1
def Ech (d E f : ℝ) : ℝ := d + E + f
def abc1 (a b c : ℝ) : ℝ := a + b + c - 1
def ac1 (a c : ℝ) : ℝ := a + c - 1
def omt (a b c d E f w : ℝ) : ℝ := 1 - w * Xx a b c d E f
def Br (a b c d E f : ℝ) : ℝ := Pp a b c d E f * gg a b c d E f + Z1 a b c d E f * Ech d E f
/-- `gam` of the shape `x` of the parametrisation. -/
def Y627 (a b c d E f w : ℝ) : ℝ :=
  (qq a b c d E f w - 1) * (d + f) - E * (pp a b c d E f w + rr a b c d E f w)
def gam627 (a b c d E f w : ℝ) : ℝ :=
  b * f1 a b c d E f w - (a + c - 1) * bep a b c d E f w
def gcy (a b c d E f w : ℝ) : ℝ := gam627 a b c d E f w - c * Y627 a b c d E f w

def lD4 (a b c d E f w : ℝ) : ℝ :=
  Xx a b c d E f * bep a b c d E f w *
    (w * Xx a b c d E f * f * Br a b c d E f + c * Pp a b c d E f ^ 2 * hg a b c d E f w
      + c * Pp a b c d E f * Ech d E f * qq a b c d E f w + f * Kk a b c d E f * abc1 a b c)
def lM4 (a b c d E f w : ℝ) : ℝ :=
  Pp a b c d E f * bep a b c d E f w * Kk a b c d E f * gg a b c d E f
def lL2 (a b c d E f w : ℝ) : ℝ :=
  Pp a b c d E f * Xx a b c d E f * bep a b c d E f w * rr a b c d E f w *
    (ac1 a c + b + Xx a b c d E f)
def lL5 (a b c d E f w : ℝ) : ℝ :=
  Kk a b c d E f * (Z2 a b c d E f * hg a b c d E f w * omt a b c d E f w
    + w * Xx a b c d E f * F1 b c E f * Ech d E f + Xx a b c d E f * f * omt a b c d E f w
    + bep a b c d E f w * abc1 a b c)
def lP4 (a b c d E f w : ℝ) : ℝ :=
  Xx a b c d E f * bep a b c d E f w * rr a b c d E f w *
    (Pp a b c d E f * hg a b c d E f w + (E + 1) * WW a b c d E f w + (E + 1) * pp a b c d E f w)
def kap (a b c d E f w : ℝ) : ℝ :=
  Pp a b c d E f * gcy a b c d E f w * rr a b c d E f w * Kk a b c d E f * hg a b c d E f w

/-- the Z vector -/
def Zv (a b c d E f : ℝ) : Fin 3 → ℝ := ![Z0 a b c d E f, Z1 a b c d E f, Z2 a b c d E f]

theorem hpa (a b c d E f w : ℝ) : pp a b c d E f w - a = w * Z0 a b c d E f := by simp only [pp]; ring
theorem hqb (a b c d E f w : ℝ) : qq a b c d E f w - b = w * Z1 a b c d E f := by simp only [qq]; ring
theorem hrc (a b c d E f w : ℝ) : rr a b c d E f w - c = w * Z2 a b c d E f := by simp only [rr]; ring

/-! ## s632: structured proof of the parametric identity.
The s-vectors of D4, M4, L2 lie in span(A, B), A = x4 - x0, B = x5 - x0, and Z = P A + X B.  So the identity splits
into the vector identities U_A = P V + mu B, U_B = X V - mu A (`cf_split`), and after removing the common atom
factors these reduce to five moderate scalar identities RA1, RA0, RB2, RB1, RB0 (degree <= 14). -/

/-- S = ac1 + b + X (factor of lam_L2). -/
def Sg (a b c d E f : ℝ) : ℝ := ac1 a c + b + Xx a b c d E f
/-- Pq = P hg + e W + e p (factor of lam_P4). -/
def Pq (a b c d E f w : ℝ) : ℝ :=
  Pp a b c d E f * hg a b c d E f w + (E + 1) * WW a b c d E f w + (E + 1) * pp a b c d E f w
/-- L5' (lam_L5 = K L5'). -/
def L5p (a b c d E f w : ℝ) : ℝ :=
  Z2 a b c d E f * hg a b c d E f w * omt a b c d E f w
    + w * Xx a b c d E f * F1 b c E f * Ech d E f + Xx a b c d E f * f * omt a b c d E f w
    + bep a b c d E f w * abc1 a b c
/-- D' (lam_D4 = X bep D'). -/
def Dp (a b c d E f w : ℝ) : ℝ :=
  w * Xx a b c d E f * f * Br a b c d E f + c * Pp a b c d E f ^ 2 * hg a b c d E f w
    + c * Pp a b c d E f * Ech d E f * qq a b c d E f w + f * Kk a b c d E f * abc1 a b c
/-- m5 = s S - Pq, the cofactor of mu = P X bep r m5. -/
def m5 (a b c d E f w : ℝ) : ℝ :=
  (1 + w * Pp a b c d E f) * Sg a b c d E f - Pq a b c d E f w

-- With A = a + b + c - 1, C = 1 - c, and H = d + E + f, the forms
-- P = C * H + f * A and X = E * A - b * H stay compact during normalization.
local macro "center625" a:ident b:ident c:ident d:ident E:ident f:ident " with " hP:ident hX:ident :
    tactic => `(tactic|
  (generalize hA : $a + $b + $c - 1 = A
   generalize hC : 1 - $c = C
   generalize hH : $d + $E + $f = H
   have ha : $a = A + C - $b := by linarith only [hA, hC]
   have hc : $c = 1 - C := by linarith only [hC]
   have hd : $d = H - $E - $f := by linarith only [hH]
   subst $a $c $d
   have $hP : Pp (A + C - $b) $b (1 - C) (H - $E - $f) $E $f = C * H + $f * A := by
     unfold Pp
     ring
   have $hX : Xx (A + C - $b) $b (1 - C) (H - $E - $f) $E $f = $E * A - $b * H := by
     unfold Xx
     ring))

theorem RA1 (a b c d E f w : ℝ) :
    Kk a b c d E f * (L5p a b c d E f w - gg a b c d E f * WW a b c d E f w)
      = Xx a b c d E f * rr a b c d E f w *
          (E * Pq a b c d E f w + (E + 1) * m5 a b c d E f w) := by
  center625 a b c d E f with hP hX
  simp only [hP, hX, Kk, L5p, gg, WW, rr, Pq, m5, Sg, Z0, Z1, Z2, pp, qq, hg, omt, F1, Ech, bep, abc1, ac1]
  ring

theorem RA0 (a b c d E f w : ℝ) :
    Pp a b c d E f * gcy a b c d E f w * rr a b c d E f w * hg a b c d E f w
        - L5p a b c d E f w * f1 a b c d E f w
      = bep a b c d E f w *
          (L5p a b c d E f w - gg a b c d E f * (WW a b c d E f w + pp a b c d E f w)) := by
  center625 a b c d E f with hP hX
  simp only [hP, hX, gcy, gam627, Y627, f1, L5p, gg, WW, rr, Z0, Z1, Z2, pp, qq, hg, omt, F1, Ech, bep,
    abc1]
  ring

theorem RB2 (a b c d E f w : ℝ) :
    Dp a b c d E f w + (w * Xx a b c d E f - 1) * Pp a b c d E f * f * Sg a b c d E f
      = Xx a b c d E f * f * Pq a b c d E f w - Pp a b c d E f * c * m5 a b c d E f w := by
  center625 a b c d E f with hP hX
  simp only [hP, hX, Dp, Sg, Pq, m5, Br, Kk, gg, WW, rr, Z0, Z1, Z2, pp, qq, hg, Ech, abc1, ac1]
  ring

theorem RB1 (a b c d E f w : ℝ) :
    -(Dp a b c d E f w * (1 - qq a b c d E f w))
      = -(Kk a b c d E f * L5p a b c d E f w)
        + Xx a b c d E f * rr a b c d E f w * Pq a b c d E f w * E
        - Pp a b c d E f * rr a b c d E f w * m5 a b c d E f w * b := by
  center625 a b c d E f with hP hX
  simp only [hP, hX, Dp, L5p, Sg, Pq, m5, Br, Kk, gg, WW, rr, Z0, Z1, Z2, pp, qq, hg, omt, F1, Ech,
    bep, abc1, ac1]
  ring

theorem RB0 (a b c d E f w : ℝ) :
    Kk a b c d E f * (L5p a b c d E f w - gg a b c d E f * (WW a b c d E f w + pp a b c d E f w))
      = Dp a b c d E f w * pp a b c d E f w
        + (w * Xx a b c d E f - 1) * Pp a b c d E f * rr a b c d E f w * Sg a b c d E f * (d + E)
        - Xx a b c d E f * rr a b c d E f w * Pq a b c d E f w * d
        + Pp a b c d E f * rr a b c d E f w * m5 a b c d E f w * (a - 1) := by
  center625 a b c d E f with hP hX
  simp only [hP, hX, Dp, L5p, Sg, Pq, m5, Br, Kk, gg, WW, rr, Z0, Z1, Z2, pp, qq, hg, omt, F1, Ech,
    bep, abc1, ac1]
  ring

/-! ### Assembly: atom-level split identities -/

def mu632 (a b c d E f w : ℝ) : ℝ :=
  Pp a b c d E f * Xx a b c d E f * bep a b c d E f w * rr a b c d E f w * m5 a b c d E f w

theorem lD4_eq (a b c d E f w : ℝ) :
    lD4 a b c d E f w = Xx a b c d E f * bep a b c d E f w * Dp a b c d E f w := rfl
theorem lL2_eq (a b c d E f w : ℝ) : lL2 a b c d E f w =
    Pp a b c d E f * Xx a b c d E f * bep a b c d E f w * rr a b c d E f w * Sg a b c d E f := rfl
theorem lL5_eq (a b c d E f w : ℝ) : lL5 a b c d E f w = Kk a b c d E f * L5p a b c d E f w := rfl
theorem lP4_eq (a b c d E f w : ℝ) : lP4 a b c d E f w =
    Xx a b c d E f * bep a b c d E f w * rr a b c d E f w * Pq a b c d E f w := rfl

theorem sA0 (a b c d E f w : ℝ) :
    -lM4 a b c d E f w * pp a b c d E f w
        + (1 + w * Pp a b c d E f) * lL2 a b c d E f w * (d + E)
      = Pp a b c d E f * (kap a b c d E f w - lL5 a b c d E f w * f1 a b c d E f w
          + lP4 a b c d E f w * d) + mu632 a b c d E f w * (d - 1) := by
  have h1 := RA1 a b c d E f w
  have h0 := RA0 a b c d E f w
  rw [lL2_eq, lL5_eq, lP4_eq]
  simp only [lM4, kap, mu632, m5] at h1 h0 ⊢
  linear_combination (-(Pp a b c d E f * bep a b c d E f w)) * h1
    + (-(Pp a b c d E f * Kk a b c d E f)) * h0

theorem sA1 (a b c d E f w : ℝ) :
    -lM4 a b c d E f w * WW a b c d E f w + (1 + w * Pp a b c d E f) * lL2 a b c d E f w * 0
      = Pp a b c d E f * (-(lL5 a b c d E f w * bep a b c d E f w) + lP4 a b c d E f w * E)
        + mu632 a b c d E f w * (E + 1) := by
  have h1 := RA1 a b c d E f w
  rw [lL2_eq, lL5_eq, lP4_eq]
  simp only [lM4, mu632, m5] at h1 ⊢
  linear_combination (Pp a b c d E f * bep a b c d E f w) * h1

theorem sA2 (a b c d E f w : ℝ) :
    -lM4 a b c d E f w * 0 + (1 + w * Pp a b c d E f) * lL2 a b c d E f w * f
      = Pp a b c d E f * (lP4 a b c d E f w * f) + mu632 a b c d E f w * f := by
  rw [lL2_eq, lP4_eq]
  simp only [mu632, m5]
  ring

theorem sB0 (a b c d E f w : ℝ) :
    -lD4 a b c d E f w * (-pp a b c d E f w)
        + (w * Xx a b c d E f - 1) * lL2 a b c d E f w * (d + E)
      = Xx a b c d E f * (kap a b c d E f w - lL5 a b c d E f w * f1 a b c d E f w
          + lP4 a b c d E f w * d) - mu632 a b c d E f w * (a - 1) := by
  have h2 := RB0 a b c d E f w
  have h0 := RA0 a b c d E f w
  rw [lD4_eq, lL2_eq, lL5_eq, lP4_eq]
  simp only [kap, mu632] at h2 h0 ⊢
  linear_combination (-(Xx a b c d E f * bep a b c d E f w)) * h2
    + (-(Xx a b c d E f * Kk a b c d E f)) * h0

theorem sB1 (a b c d E f w : ℝ) :
    -lD4 a b c d E f w * (1 - qq a b c d E f w) + (w * Xx a b c d E f - 1) * lL2 a b c d E f w * 0
      = Xx a b c d E f * (-(lL5 a b c d E f w * bep a b c d E f w) + lP4 a b c d E f w * E)
        - mu632 a b c d E f w * b := by
  have h := RB1 a b c d E f w
  rw [lD4_eq, lL2_eq, lL5_eq, lP4_eq]
  simp only [mu632] at h ⊢
  linear_combination (Xx a b c d E f * bep a b c d E f w) * h

theorem sB2 (a b c d E f w : ℝ) :
    -lD4 a b c d E f w * (-rr a b c d E f w) + (w * Xx a b c d E f - 1) * lL2 a b c d E f w * f
      = Xx a b c d E f * (lP4 a b c d E f w * f) - mu632 a b c d E f w * c := by
  have h := RB2 a b c d E f w
  rw [lD4_eq, lL2_eq, lP4_eq]
  simp only [mu632] at h ⊢
  linear_combination (Xx a b c d E f * bep a b c d E f w * rr a b c d E f w) * h

/-! ### Generic split lemma (bilinearity of cfG over span(A, B)) -/

theorem cf_split (A B sD sM sL tD tM tL Z V : Fin 3 → ℝ) (lD lM lL s t P X mu : ℝ)
    (hD : ∀ i, sD i = -B i) (hM : ∀ i, sM i = -A i) (hL : ∀ i, sL i = s * A i + (t - 1) * B i)
    (hZ : ∀ i, Z i = P * A i + X * B i)
    (hA : ∀ i, -lM * tM i + s * lL * tL i = P * V i + mu * B i)
    (hB : ∀ i, -lD * tD i + (t - 1) * lL * tL i = X * V i - mu * A i) (j : Fin 6) :
    lD * cfG sD tD j + lM * cfG sM tM j + lL * cfG sL tL j = cfG Z V j := by
  have e1 : sD = fun i => -B i := funext hD
  have e2 : sM = fun i => -A i := funext hM
  have e3 : sL = fun i => s * A i + (t - 1) * B i := funext hL
  have e4 : Z = fun i => P * A i + X * B i := funext hZ
  subst e1 e2 e3 e4
  fin_cases j <;> simp only [cfG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
      Matrix.cons_val, Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination A 0 * hA 0 + B 0 * hB 0
  · linear_combination A 1 * hA 1 + B 1 * hB 1
  · linear_combination A 2 * hA 2 + B 2 * hB 2
  · linear_combination A 0 * hA 1 + A 1 * hA 0 + B 0 * hB 1 + B 1 * hB 0
  · linear_combination A 0 * hA 2 + A 2 * hA 0 + B 0 * hB 2 + B 2 * hB 0
  · linear_combination A 1 * hA 2 + A 2 * hA 1 + B 1 * hB 2 + B 2 * hB 1

def V632 (a b c d E f w : ℝ) : Fin 3 → ℝ :=
  ![kap a b c d E f w - lL5 a b c d E f w * f1 a b c d E f w + lP4 a b c d E f w * d,
    -(lL5 a b c d E f w * bep a b c d E f w) + lP4 a b c d E f w * E, lP4 a b c d E f w * f]

/-- The parametric identity (rows as in fin625.cc), proved through `cf_split`. -/
theorem id627 (a b c d E f w : ℝ) (j : Fin 6) :
    lD4 a b c d E f w * cfG ![1 - d, -(E + 1), -f]
        ![-(pp a b c d E f w), 1 - qq a b c d E f w, -(rr a b c d E f w)] j
    + lM4 a b c d E f w * cfG ![1 - a, -b, -c]
        ![pp a b c d E f w, qq a b c d E f w + rr a b c d E f w - 1, 0] j
    + lL2 a b c d E f w * cfG ![pp a b c d E f w - d, qq a b c d E f w - (E + 1), rr a b c d E f w - f]
        ![d + E, 0, f] j
    + lL5 a b c d E f w * cfG (Zv a b c d E f)
        ![d * rr a b c d E f w - f * pp a b c d E f w, rr a b c d E f w * E - f * (qq a b c d E f w - 1), 0] j
    + lP4 a b c d E f w * cfG ![-d, -E, -f] (Zv a b c d E f) j
    = kap a b c d E f w * cfG ![1, 0, 0] (Zv a b c d E f) j := by
  have h := cf_split ![a - 1, b, c] ![d - 1, E + 1, f] ![1 - d, -(E + 1), -f] ![1 - a, -b, -c]
    ![pp a b c d E f w - d, qq a b c d E f w - (E + 1), rr a b c d E f w - f]
    ![-(pp a b c d E f w), 1 - qq a b c d E f w, -(rr a b c d E f w)]
    ![pp a b c d E f w, WW a b c d E f w, 0] ![d + E, 0, f] (Zv a b c d E f) (V632 a b c d E f w)
    (lD4 a b c d E f w) (lM4 a b c d E f w) (lL2 a b c d E f w) (1 + w * Pp a b c d E f)
    (w * Xx a b c d E f) (Pp a b c d E f) (Xx a b c d E f) (mu632 a b c d E f w)
    (by intro i; fin_cases i <;> simp <;> ring)
    (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp [pp, qq, rr, Z0, Z1, Z2] <;> ring)
    (by intro i; fin_cases i <;> simp [Zv, Z0, Z1, Z2] <;> ring)
    (by
      intro i; fin_cases i
      · simpa [V632] using sA0 a b c d E f w
      · simpa [V632] using sA1 a b c d E f w
      · simpa [V632] using sA2 a b c d E f w)
    (by
      intro i; fin_cases i
      · simpa [V632] using sB0 a b c d E f w
      · simpa [V632] using sB1 a b c d E f w
      · simpa [V632] using sB2 a b c d E f w)
    j
  fin_cases j <;> simp only [cfG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
      Matrix.cons_val, Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, V632, Zv, WW, f1, bep] at h ⊢ <;>
    linear_combination h

/-- the shape -/
def shp (a b c d E f w : ℝ) : Sh :=
  ⟨pp a b c d E f w, qq a b c d E f w, rr a b c d E f w, a, b, c, d, E + 1, f⟩

def lam627 (a b c d E f w : ℝ) : Fin 9 → ℝ :=
  ![0, 0, w * lD4 a b c d E f w, w * lM4 a b c d E f w, w * lL2 a b c d E f w,
    lL5 a b c d E f w, 0, lP4 a b c d E f w, 0]

theorem cfG_e0' (u : Fin 3 → ℝ) : cfG ![1, 0, 0] u = ![u 0, 0, 0, u 1, u 2, 0] := by
  funext k; fin_cases k <;> simp [cfG]

theorem mOf627 (a b c d E f w : ℝ) :
    mOf (t2S9 (shp a b c d E f w)) (t2R9 (shp a b c d E f w)) (lam627 a b c d E f w) =
      fun k => kap a b c d E f w *
        cfG ![1, 0, 0] ![pp a b c d E f w - a, qq a b c d E f w - b, rr a b c d E f w - c] k := by
  funext k
  have h := id627 a b c d E f w k
  fin_cases k <;>
  · simp only [mOf, Fin.sum_univ_succ, Fin.sum_univ_zero, t2S9, t2R9, lam627, shp, cfG,
      hpa, hqb, hrc, Zv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
      Matrix.cons_val, Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at h ⊢
    linear_combination w * h

/-! ## Positivity of the multipliers -/

theorem posD4 (X bep w f Br c P hg Ech q K abc1 : ℝ) (hX : 0 < X) (hb : 0 < bep) (hw : 0 < w)
    (hf : 0 < f) (hBr : 0 < Br) (hc : 0 < c) (hP : 0 < P) (hhg : 0 < hg) (hE : 0 < Ech)
    (hq : 0 < q) (hK : 0 < K) (ha : 0 < abc1) :
    0 < X * bep * (w * X * f * Br + c * P ^ 2 * hg + c * P * Ech * q + f * K * abc1) := by
  positivity

theorem posL2 (P X bep r ac1 b : ℝ) (hP : 0 < P) (hX : 0 < X) (hb : 0 < bep) (hr : 0 < r)
    (hac : 0 ≤ ac1) (hb' : 0 < b) : 0 < P * X * bep * r * (ac1 + b + X) := by positivity

theorem posL5 (K Z2 hg omt w X F1 Ech f bep abc1 : ℝ) (hK : 0 < K) (hZ2 : 0 < Z2) (hhg : 0 < hg)
    (homt : 0 < omt) (hw : 0 < w) (hX : 0 < X) (hF1 : 0 < F1) (hE : 0 < Ech) (hf : 0 < f)
    (hb : 0 < bep) (ha : 0 < abc1) :
    0 < K * (Z2 * hg * omt + w * X * F1 * Ech + X * f * omt + bep * abc1) := by positivity

theorem posP4 (X bep r P hg e W p : ℝ) (hX : 0 < X) (hb : 0 < bep) (hr : 0 < r) (hP : 0 < P)
    (hhg : 0 < hg) (he : 0 < e) (hW : 0 < W) (hp : 0 < p) :
    0 < X * bep * r * (P * hg + e * W + e * p) := by positivity

/-- Hypotheses on the atoms. -/
structure Atoms (a b c d E f w : ℝ) : Prop where
  hw : 0 < w
  hb : 0 < b
  hc : 0 < c
  hf : 0 < f
  he : 0 < E + 1
  hP : 0 < Pp a b c d E f
  hX : 0 < Xx a b c d E f
  hgp : 0 < gg a b c d E f
  hhg : 0 < hg a b c d E f w
  homt : 0 < omt a b c d E f w
  hbep : 0 < bep a b c d E f w
  hF1 : 0 < F1 b c E f
  hgcy : 0 < gcy a b c d E f w
  hr : 0 < rr a b c d E f w
  hq : 0 < qq a b c d E f w
  hp : 0 < pp a b c d E f w
  hW : 0 < WW a b c d E f w
  hac : 0 ≤ ac1 a c
  habc : 0 < abc1 a b c
  hEch : 0 < Ech d E f
  hZ0 : Z0 a b c d E f < 0
  hgam : gam (shp a b c d E f w) ≤ 0

theorem Z1_pos {a b c d E f w : ℝ} (H : Atoms a b c d E f w) : 0 < Z1 a b c d E f := by
  have := H.hP; have := H.hX; have := H.hb; have := H.he
  simp only [Z1]; positivity

theorem Z2_pos {a b c d E f w : ℝ} (H : Atoms a b c d E f w) : 0 < Z2 a b c d E f := by
  have := H.hP; have := H.hX; have := H.hc; have := H.hf
  simp only [Z2]; positivity

theorem K_pos {a b c d E f w : ℝ} (H : Atoms a b c d E f w) : 0 < Kk a b c d E f := by
  have := H.hP; have := H.hX; have := H.he
  simp only [Kk]; positivity

theorem Br_pos {a b c d E f w : ℝ} (H : Atoms a b c d E f w) : 0 < Br a b c d E f := by
  have := H.hP; have := H.hgp; have := Z1_pos H; have := H.hEch
  simp only [Br]; positivity

theorem lam627_nonneg {a b c d E f w : ℝ} (H : Atoms a b c d E f w) (i : Fin 9) :
    0 ≤ lam627 a b c d E f w i := by
  have hD := posD4 _ _ _ _ _ _ _ _ _ _ _ _ H.hX H.hbep H.hw H.hf (Br_pos H) H.hc H.hP H.hhg
    H.hEch H.hq (K_pos H) H.habc
  have hL2 := posL2 _ _ _ _ _ _ H.hP H.hX H.hbep H.hr H.hac H.hb
  have hL5 := posL5 _ _ _ _ _ _ _ _ _ _ _ (K_pos H) (Z2_pos H) H.hhg H.homt H.hw H.hX H.hF1
    H.hEch H.hf H.hbep H.habc
  have hP4 := posP4 _ _ _ _ _ _ _ _ H.hX H.hbep H.hr H.hP H.hhg H.he H.hW H.hp
  have hM4 : 0 < lM4 a b c d E f w := by
    have := H.hP; have := H.hbep; have := K_pos H; have := H.hgp
    simp only [lM4]; positivity
  have h1 : 0 < lD4 a b c d E f w := hD
  have h2 : 0 < lL2 a b c d E f w := hL2
  have h3 : 0 < lL5 a b c d E f w := hL5
  have h4 : 0 < lP4 a b c d E f w := hP4
  have hw := H.hw
  fin_cases i <;> simp [lam627] <;> positivity

/-- **The C625 certificate** (the `CertOK9` statement). -/
theorem certOK9_C625 {a b c d E f w : ℝ} (H : Atoms a b c d E f w) :
    CertOK9 (shp a b c d E f w) (lam627 a b c d E f w) := by
  have hk : 0 < kap a b c d E f w := by
    have := H.hP; have := H.hgcy; have := H.hr; have := K_pos H; have := H.hhg
    simp only [kap]; positivity
  have hw := H.hw
  have hZ1 := Z1_pos H
  have hZ2 := Z2_pos H
  refine ⟨lam627_nonneg H, fun _ => by simp [lam627], fun h => absurd h (not_lt.2 H.hgam), ?_⟩
  rw [mOf627, cfG_e0']
  rw [hpa, hqb, hrc]
  have h1 : kap a b c d E f w * (w * Z0 a b c d E f) < 0 :=
    mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg hw H.hZ0 |> fun h => by nlinarith [h])
  have h2 : 0 ≤ kap a b c d E f w * (w * Z1 a b c d E f) := by positivity
  have h3 : 0 ≤ kap a b c d E f w * (w * Z2 a b c d E f) := by positivity
  refine ⟨?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero] <;>
    linarith

end Minimality.OffBandT2C625
