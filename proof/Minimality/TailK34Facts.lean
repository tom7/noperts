module

public import Minimality.TailK2Facts

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailK34Facts

open Minimality.TailK2Facts

/-! Frame level, view `u = x2 - x0 = (-1,1,0)`, frame `x1 = 0`, `x0 = E0`, `x2 = E1`, `x6 = E2`.
`G` is the symmetric Gram form with entries `g00 g11 g22 g01 g02 g12`; `G.b v w = v^T G w`. -/

structure Gm where
  g00 : ℝ
  g11 : ℝ
  g22 : ℝ
  g01 : ℝ
  g02 : ℝ
  g12 : ℝ

def Gm.b (G : Gm) (v w : Fin 3 → ℝ) : ℝ :=
  bil G.g00 G.g11 G.g22 G.g01 G.g02 G.g12 (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)

/-- Kernel split: the Gram identity of the four-row certificate is equivalent to the two vector
identities (I) (rt-parts) and (II) (u-parts).  Pure bilinear algebra. -/
theorem kernel_split (G : Gm) (F E0 u t rG rho w4 w3 : Fin 3 → ℝ)
    (yC yR yT yK th lam D5 e : ℝ)
    (hI : yC • w4 - yR • rho + yT • w3 = lam • u)
    (hII : F + th • E0 - yK • rG - (yC * D5) • w4 + (yR * e) • rho = lam • t) :
    G.b F u + th * G.b E0 u = yC * G.b w4 (t + D5 • u) + yK * G.b u rG
      + yR * G.b (-(t + e • u)) rho + yT * G.b w3 t := by
  have i0 := congrFun hI 0
  have i1 := congrFun hI 1
  have i2 := congrFun hI 2
  have j0 := congrFun hII 0
  have j1 := congrFun hII 1
  have j2 := congrFun hII 2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at i0 i1 i2 j0 j1 j2
  simp only [Gm.b, bil, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  linear_combination (G.g00 * u 0 + G.g01 * u 1 + G.g02 * u 2) * j0
    + (G.g01 * u 0 + G.g11 * u 1 + G.g12 * u 2) * j1
    + (G.g02 * u 0 + G.g12 * u 1 + G.g22 * u 2) * j2
    - ((G.g00 * t 0 + G.g01 * t 1 + G.g02 * t 2) * i0
      + (G.g01 * t 0 + G.g11 * t 1 + G.g12 * t 2) * i1
      + (G.g02 * t 0 + G.g12 * t 1 + G.g22 * t 2) * i2)

/-- Certificate form: nonnegative multipliers, four nonnegative rows, `th > 0` and
`-<E0,u> = g00 - g01 > 0` give `0 < <F,u>`. -/
theorem cert_pos (G : Gm) (F E0 u t rG rho w4 w3 rc tR : Fin 3 → ℝ)
    (yC yR yT yK th lam D5 e : ℝ)
    (hI : yC • w4 - yR • rho + yT • w3 = lam • u)
    (hII : F + th • E0 - yK • rG - (yC * D5) • w4 + (yR * e) • rho = lam • t)
    (hrc : rc = t + D5 • u) (htR : tR = -(t + e • u))
    (hyC : 0 ≤ yC) (hyR : 0 ≤ yR) (hyT : 0 ≤ yT) (hyK : 0 ≤ yK) (hth : 0 < th)
    (hC : 0 ≤ G.b w4 rc) (hK : 0 ≤ G.b u rG) (hR : 0 ≤ G.b tR rho) (hT : 0 ≤ G.b w3 t)
    (hz : 0 < -G.b E0 u) : 0 < G.b F u := by
  have key := kernel_split G F E0 u t rG rho w4 w3 yC yR yT yK th lam D5 e hI hII
  rw [← hrc, ← htR] at key
  nlinarith [mul_nonneg hyC hC, mul_nonneg hyK hK, mul_nonneg hyR hR, mul_nonneg hyT hT,
    mul_pos hth hz]

def uV : Fin 3 → ℝ := ![-1, 1, 0]
def E0V : Fin 3 → ℝ := ![1, 0, 0]
def E1V : Fin 3 → ℝ := ![0, 1, 0]

/-- `z1 - z0 = <x1 - x0, u>_G = g00 - g01 > 0` (OB01 and `g00 > 0`). -/
theorem tailK34_z01 (G : Gm) (h00 : 0 < G.g00) (h01 : G.g01 ≤ 0) :
    0 < G.b ![-1, 0, 0] uV := by
  simp only [Gm.b, bil, uV]; simp; linarith

/-- `z2 - z1 = <x2 - x1, u>_G = g11 - g01 > 0` (OB01 and `g11 > 0`). -/
theorem tailK34_g1 (G : Gm) (h11 : 0 < G.g11) (h01 : G.g01 ≤ 0) :
    0 < G.b E1V uV := by
  simp only [Gm.b, bil, E1V, uV]; simp; linarith

theorem neg_bE0u (G : Gm) (h00 : 0 < G.g00) (h01 : G.g01 ≤ 0) : 0 < -G.b E0V uV := by
  simp only [Gm.b, bil, E0V, uV]; simp; linarith

/-! Atoms of a tail shape: `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`. -/

structure Pt where
  p : ℝ
  q : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

namespace Pt
variable (P : Pt)

noncomputable def W : ℝ := P.q + P.r - 1
noncomputable def D5 : ℝ := P.d + P.e - 1
noncomputable def sg4 : ℝ := P.a + P.b + P.c - 1
noncomputable def k : ℝ := P.a + P.c - 1
noncomputable def sig5 : ℝ := P.D5 + P.f
noncomputable def X : ℝ := P.f * (P.p + P.q) + (1 - P.r) * P.D5
noncomputable def d4 : ℝ := P.a * P.W - P.p * (P.b + P.c - 1)
noncomputable def b3 : ℝ := P.b * (P.p - 1) - P.k * P.q + P.b * P.r
noncomputable def b5 : ℝ := P.b * (P.d - 1) - P.k * P.e + P.b * P.f
noncomputable def d5 : ℝ := P.W * P.d - P.p * (P.e + P.f - 1)
noncomputable def d0 : ℝ := P.W + P.p
noncomputable def k1 : ℝ := P.f * (P.p + P.q - 1) - P.r * P.D5
noncomputable def g1 : ℝ := -(P.sg4 * P.d5 + (P.b3 - P.b5) * P.d0)
noncomputable def g2 : ℝ := (P.c - 1) * (P.p + P.q - P.d - P.e) - (P.a + P.b) * (P.r - P.f)
noncomputable def g3 : ℝ := -(P.sg4 * P.d4)
noncomputable def g4 : ℝ := (P.b3 - P.b5) * P.d4
noncomputable def c46 : ℝ := P.f * (P.a + P.b) + P.D5 * (1 - P.c)
noncomputable def A1 : ℝ := P.g1 * (1 - P.d) * P.c46 + P.e * P.g3 * P.k1
noncomputable def A2 : ℝ := P.d4 * (P.D5 * P.sg4 * P.d5 + P.p * P.sig5 * (P.b3 - P.b5))
noncomputable def detM : ℝ := -P.f * P.A2 + P.W * P.A1
noncomputable def nrG : ℝ := P.sig5 * P.b3 + P.sg4 * P.X
noncomputable def WDG : ℝ := P.W * P.D5 - P.p * P.f
noncomputable def L : ℝ := P.a * (P.r - P.f) + (1 - P.c) * (P.p - P.d)
noncomputable def Q : ℝ :=
  (P.r - P.f) * P.p * (P.a * P.f - P.D5 * (P.b + P.c - 1)) - (1 - P.c) * (P.p - P.d) * P.WDG
noncomputable def det4 : ℝ :=
  P.f * P.WDG * P.L + (P.r - P.f) * P.D5 * (P.f * P.b * P.d0 + (1 - P.c) * P.WDG)

-- G3 multipliers
noncomputable def kap3 : ℝ := P.W * P.X / P.detM
noncomputable def th3 : ℝ := P.X * P.A2 / P.detM
noncomputable def yK3num : ℝ :=
  P.b3 + P.b * P.th3 + P.kap3 * (P.b3 - P.b5) * P.d4 * (P.b5 + P.e * P.sg4)
noncomputable def yK3 : ℝ := P.yK3num / P.nrG
-- G2 multipliers
noncomputable def kap2 : ℝ := P.f * (P.d0 - P.d5) / P.detM
noncomputable def th2 : ℝ := (P.f * P.A2 - P.A1 * (P.d5 - P.p)) / P.detM
noncomputable def yK2num : ℝ :=
  P.b5 + P.b + P.b * P.th2 + P.kap2 * (P.b3 - P.b5) * P.d4 * (P.b5 + P.e * P.sg4)
noncomputable def yK2 : ℝ := P.yK2num / P.nrG
-- G4 (S4a) multipliers
noncomputable def kap4 : ℝ :=
  (P.W * (P.D5 + P.f * (1 - P.d)) + P.f * P.p * (P.e + P.f - 1)) / P.det4
noncomputable def TH4num : ℝ := P.sig5 * P.Q - (P.r - P.f) * P.D5 * P.c46 * P.d5
noncomputable def th4 : ℝ := P.TH4num / P.det4
noncomputable def yK4num : ℝ := P.b5 + P.b * P.th4 + P.kap4 * P.L * (P.b5 + P.e * P.sg4)
noncomputable def yK4 : ℝ := P.yK4num / P.nrG

-- vectors
noncomputable def w4 : Fin 3 → ℝ := ![P.a, P.b, P.c - 1]
noncomputable def w3 : Fin 3 → ℝ := ![P.p - P.d, P.q - P.e, P.r - P.f]
noncomputable def t : Fin 3 → ℝ := ![P.D5, 0, P.f]
noncomputable def rc : Fin 3 → ℝ := ![0, P.D5, P.f]
noncomputable def tR : Fin 3 → ℝ := ![1 - P.d, -P.e, -P.f]
noncomputable def tR0 : Fin 3 → ℝ := ![-P.D5, 0, -P.f]
noncomputable def rho : Fin 3 → ℝ :=
  ![P.p * P.sg4, P.b * (P.p + P.W), P.W * P.k - P.p * P.b]
noncomputable def rG : Fin 3 → ℝ :=
  ![P.sig5 * P.p, P.sig5 * (P.q - 1) - P.k1, P.k1 + P.sig5 * P.r]

noncomputable def F3 : Fin 3 → ℝ := ![P.p, P.q, P.r - 1]
noncomputable def F2 : Fin 3 → ℝ := ![P.d, P.e, P.f]
noncomputable def F4 : Fin 3 → ℝ := ![P.d, P.e, P.f - 1]

theorem rc_eq : P.rc = P.t + P.D5 • uV := by
  ext i; fin_cases i <;> simp [rc, t, uV, D5]

theorem tR_eq : P.tR = -(P.t + P.e • uV) := by
  ext i; fin_cases i <;> simp [tR, t, uV, D5]; ring

theorem tR0_eq : P.tR0 = -(P.t + (0:ℝ) • uV) := by
  ext i; fin_cases i <;> simp [tR0, t, uV]

theorem w4_0 : P.w4 0 = P.a := rfl
theorem w4_1 : P.w4 1 = P.b := rfl
theorem w4_2 : P.w4 2 = P.c - 1 := rfl
theorem w3_0 : P.w3 0 = P.p - P.d := rfl
theorem w3_1 : P.w3 1 = P.q - P.e := rfl
theorem w3_2 : P.w3 2 = P.r - P.f := rfl
theorem t_0 : P.t 0 = P.D5 := rfl
theorem t_1 : P.t 1 = 0 := rfl
theorem t_2 : P.t 2 = P.f := rfl
theorem rc_0 : P.rc 0 = 0 := rfl
theorem rc_1 : P.rc 1 = P.D5 := rfl
theorem rc_2 : P.rc 2 = P.f := rfl
theorem tR_0 : P.tR 0 = 1 - P.d := rfl
theorem tR_1 : P.tR 1 = -P.e := rfl
theorem tR_2 : P.tR 2 = -P.f := rfl
theorem tR0_0 : P.tR0 0 = -P.D5 := rfl
theorem tR0_1 : P.tR0 1 = 0 := rfl
theorem tR0_2 : P.tR0 2 = -P.f := rfl
theorem rho_0 : P.rho 0 = P.p * P.sg4 := rfl
theorem rho_1 : P.rho 1 = P.b * (P.p + P.W) := rfl
theorem rho_2 : P.rho 2 = P.W * P.k - P.p * P.b := rfl
theorem rG_0 : P.rG 0 = P.sig5 * P.p := rfl
theorem rG_1 : P.rG 1 = P.sig5 * (P.q - 1) - P.k1 := rfl
theorem rG_2 : P.rG 2 = P.k1 + P.sig5 * P.r := rfl
theorem F3_0 : P.F3 0 = P.p := rfl
theorem F3_1 : P.F3 1 = P.q := rfl
theorem F3_2 : P.F3 2 = P.r - 1 := rfl
theorem F2_0 : P.F2 0 = P.d := rfl
theorem F2_1 : P.F2 1 = P.e := rfl
theorem F2_2 : P.F2 2 = P.f := rfl
theorem F4_0 : P.F4 0 = P.d := rfl
theorem F4_1 : P.F4 1 = P.e := rfl
theorem F4_2 : P.F4 2 = P.f - 1 := rfl
theorem E0V_0 : E0V 0 = 1 := rfl
theorem E0V_1 : E0V 1 = 0 := rfl
theorem E0V_2 : E0V 2 = 0 := rfl
theorem E1V_0 : E1V 0 = 0 := rfl
theorem E1V_1 : E1V 1 = 1 := rfl
theorem E1V_2 : E1V 2 = 0 := rfl
theorem uV_0 : uV 0 = -1 := rfl
theorem uV_1 : uV 1 = 1 := rfl
theorem uV_2 : uV 2 = 0 := rfl

local macro "csimp" : tactic => `(tactic| simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Minimality.TailK34Facts.Pt.w4_0, Minimality.TailK34Facts.Pt.w4_1, Minimality.TailK34Facts.Pt.w4_2, Minimality.TailK34Facts.Pt.w3_0, Minimality.TailK34Facts.Pt.w3_1, Minimality.TailK34Facts.Pt.w3_2, Minimality.TailK34Facts.Pt.t_0, Minimality.TailK34Facts.Pt.t_1, Minimality.TailK34Facts.Pt.t_2, Minimality.TailK34Facts.Pt.rc_0, Minimality.TailK34Facts.Pt.rc_1, Minimality.TailK34Facts.Pt.rc_2, Minimality.TailK34Facts.Pt.tR_0, Minimality.TailK34Facts.Pt.tR_1, Minimality.TailK34Facts.Pt.tR_2, Minimality.TailK34Facts.Pt.tR0_0, Minimality.TailK34Facts.Pt.tR0_1, Minimality.TailK34Facts.Pt.tR0_2, Minimality.TailK34Facts.Pt.rho_0, Minimality.TailK34Facts.Pt.rho_1, Minimality.TailK34Facts.Pt.rho_2, Minimality.TailK34Facts.Pt.rG_0, Minimality.TailK34Facts.Pt.rG_1, Minimality.TailK34Facts.Pt.rG_2, Minimality.TailK34Facts.Pt.F3_0, Minimality.TailK34Facts.Pt.F3_1, Minimality.TailK34Facts.Pt.F3_2, Minimality.TailK34Facts.Pt.F2_0, Minimality.TailK34Facts.Pt.F2_1, Minimality.TailK34Facts.Pt.F2_2, Minimality.TailK34Facts.Pt.F4_0, Minimality.TailK34Facts.Pt.F4_1, Minimality.TailK34Facts.Pt.F4_2, Minimality.TailK34Facts.Pt.E0V_0, Minimality.TailK34Facts.Pt.E0V_1, Minimality.TailK34Facts.Pt.E0V_2, Minimality.TailK34Facts.Pt.E1V_0, Minimality.TailK34Facts.Pt.E1V_1, Minimality.TailK34Facts.Pt.E1V_2, Minimality.TailK34Facts.Pt.uV_0, Minimality.TailK34Facts.Pt.uV_1, Minimality.TailK34Facts.Pt.uV_2])

/-- Cramer: three independent functionals kill a vector (abstract). -/
theorem vec_zero_abs (f D5 W p b k V0 V1 V2 : ℝ)
    (h1 : f * V0 + f * V1 - D5 * V2 = 0) (h2 : W * V0 - p * V1 - p * V2 = 0)
    (h3 : b * V0 - k * V1 + b * V2 = 0) :
    (f * (-p * b - p * k) + W * (-(f * b - D5 * k)) + b * (-f * p - D5 * p)) * V0 = 0 ∧
    (f * (-p * b - p * k) + W * (-(f * b - D5 * k)) + b * (-f * p - D5 * p)) * V1 = 0 ∧
    (f * (-p * b - p * k) + W * (-(f * b - D5 * k)) + b * (-f * p - D5 * p)) * V2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-p * b - p * k) * h1 + (-(f * b - D5 * k)) * h2 + (-f * p - D5 * p) * h3
  · linear_combination (-(W * b + p * b)) * h1 + (f * b + D5 * b) * h2 + (f * p - D5 * W) * h3
  · linear_combination (-W * k + p * b) * h1 + (f * k + f * b) * h2 + (-f * p - f * W) * h3

theorem nrG_eq : P.nrG = -(P.f * (-P.p * P.b - P.p * P.k) + P.W * (-(P.f * P.b - P.D5 * P.k))
    + P.b * (-P.f * P.p - P.D5 * P.p)) := by
  simp only [nrG, X, sig5, sg4, b3, k, W, D5]; ring

/-- Two vectors with equal values on the three functionals `n025, n236, n046` are equal. -/
theorem vec_eq_of_func (hn : P.nrG ≠ 0) (V U : Fin 3 → ℝ)
    (h1 : P.f * V 0 + P.f * V 1 - P.D5 * V 2 = P.f * U 0 + P.f * U 1 - P.D5 * U 2)
    (h2 : P.W * V 0 - P.p * V 1 - P.p * V 2 = P.W * U 0 - P.p * U 1 - P.p * U 2)
    (h3 : P.b * V 0 - P.k * V 1 + P.b * V 2 = P.b * U 0 - P.k * U 1 + P.b * U 2) : V = U := by
  have := vec_zero_abs P.f P.D5 P.W P.p P.b P.k (V 0 - U 0) (V 1 - U 1) (V 2 - U 2)
    (by linarith) (by linarith) (by linarith)
  rw [nrG_eq] at hn
  have hn' : (P.f * (-P.p * P.b - P.p * P.k) + P.W * (-(P.f * P.b - P.D5 * P.k))
    + P.b * (-P.f * P.p - P.D5 * P.p)) ≠ 0 := fun h => hn (by rw [h]; ring)
  obtain ⟨e0, e1, e2⟩ := this
  have e0' := (mul_eq_zero.1 e0).resolve_left hn'
  have e1' := (mul_eq_zero.1 e1).resolve_left hn'
  have e2' := (mul_eq_zero.1 e2).resolve_left hn'
  ext i; fin_cases i
  · show V 0 = U 0; linarith
  · show V 1 = U 1; linarith
  · show V 2 = U 2; linarith

/-- (I) for the S* certificate (`yC, yR, yT, lam = -kap (g1, g2, g3, g4)`), any `kap`. -/
theorem hI_star (κ : ℝ) :
    (-κ * P.g1) • P.w4 - (-κ * P.g2) • P.rho + (-κ * P.g3) • P.w3 = (-κ * P.g4) • uV := by
  ext i; fin_cases i <;>
  simp [w4, w3, rho, uV, g1, g2, g3, g4, sg4, d5, d0, d4, b3, b5, k, W] <;> ring

/-- (I) for S4a (`yC = kap (r-f)`, `yT = kap (1-c)`, `mu = -kap g2`, `lam = -kap L`). -/
theorem hI_s4a (κ : ℝ) :
    (κ * (P.r - P.f)) • P.w4 - (-κ * P.g2) • E1V + (κ * (1 - P.c)) • P.w3 = (-κ * P.L) • uV := by
  ext i; fin_cases i <;> simp [w4, w3, E1V, uV, g2, L] <;> ring


set_option maxHeartbeats 600000 in
/-- (II) for G3 (`F = x3 - x6`), via the three functionals `n025, n236, n046`. -/
theorem hII_g3 (hd0 : P.detM ≠ 0) (hn0 : P.nrG ≠ 0) :
    P.F3 + P.th3 • E0V - P.yK3 • P.rG - ((-P.kap3 * P.g1) * P.D5) • P.w4
      + ((-P.kap3 * P.g2) * P.e) • P.rho = (-P.kap3 * P.g4) • P.t := by
  have hκ : P.kap3 * P.detM = P.W * P.X := by unfold kap3; field_simp
  have hth : P.th3 * P.detM = P.X * P.A2 := by unfold th3; field_simp
  have hy : P.yK3 * P.nrG = P.yK3num := by unfold yK3; field_simp
  have hthf : P.th3 * P.detM * P.f = P.X * P.A2 * P.f := by rw [hth]
  have hthW : P.th3 * P.detM * P.W = P.X * P.A2 * P.W := by rw [hth]
  have hκA1 : P.kap3 * P.detM * P.A1 = P.W * P.X * P.A1 := by rw [hκ]
  have hκA2 : P.kap3 * P.detM * P.A2 = P.W * P.X * P.A2 := by rw [hκ]
  refine vec_eq_of_func P hn0 _ _ ?_ ?_ ?_
  · csimp
    have e : P.X + P.th3 * P.f - P.kap3 * P.A1 = 0 := by
      apply mul_left_cancel₀ hd0
      have hd : P.detM = -P.f * P.A2 + P.W * P.A1 := rfl
      linear_combination hthf - hκA1 + P.X * hd
    simp only [detM, A1, A2, g1, g2, g3, g4, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5] at e ⊢
    linear_combination e
  · csimp
    have e : P.th3 * P.W - P.kap3 * P.A2 = 0 := by
      apply mul_left_cancel₀ hd0
      linear_combination hthW - hκA2
    simp only [detM, A1, A2, g1, g2, g3, g4, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5] at e ⊢
    linear_combination e
  · csimp
    simp only [detM, A1, A2, g1, g2, g3, g4, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5, nrG, yK3num] at hy ⊢
    linear_combination (-1 : ℝ) * hy

set_option maxHeartbeats 600000 in
/-- (II) for G2 (`F = x5`). -/
theorem hII_g2 (hd0 : P.detM ≠ 0) (hn0 : P.nrG ≠ 0) :
    P.F2 + P.th2 • E0V - P.yK2 • P.rG - ((-P.kap2 * P.g1) * P.D5) • P.w4
      + ((-P.kap2 * P.g2) * P.e) • P.rho = (-P.kap2 * P.g4) • P.t := by
  have hκ : P.kap2 * P.detM = P.f * (P.d0 - P.d5) := by unfold kap2; field_simp
  have hth : P.th2 * P.detM = P.f * P.A2 - P.A1 * (P.d5 - P.p) := by unfold th2; field_simp
  have hy : P.yK2 * P.nrG = P.yK2num := by unfold yK2; field_simp
  have hthf : P.th2 * P.detM * P.f = (P.f * P.A2 - P.A1 * (P.d5 - P.p)) * P.f := by rw [hth]
  have hthW : P.th2 * P.detM * P.W = (P.f * P.A2 - P.A1 * (P.d5 - P.p)) * P.W := by rw [hth]
  have hκA1 : P.kap2 * P.detM * P.A1 = P.f * (P.d0 - P.d5) * P.A1 := by rw [hκ]
  have hκA2 : P.kap2 * P.detM * P.A2 = P.f * (P.d0 - P.d5) * P.A2 := by rw [hκ]
  refine vec_eq_of_func P hn0 _ _ ?_ ?_ ?_
  · csimp
    have e : P.f + P.th2 * P.f - P.kap2 * P.A1 = 0 := by
      apply mul_left_cancel₀ hd0
      have hd : P.detM = -P.f * P.A2 + P.W * P.A1 := rfl
      have hd0d : P.d0 = P.W + P.p := rfl
      linear_combination hthf - hκA1 + P.f * hd - P.f * P.A1 * hd0d
    simp only [detM, A1, A2, g1, g2, g3, g4, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5] at e ⊢
    linear_combination e
  · csimp
    have e : (P.d5 - P.p) + P.th2 * P.W - P.kap2 * P.A2 = 0 := by
      apply mul_left_cancel₀ hd0
      have hd : P.detM = -P.f * P.A2 + P.W * P.A1 := rfl
      have hd0d : P.d0 = P.W + P.p := rfl
      linear_combination hthW - hκA2 + (P.d5 - P.p) * hd - P.f * P.A2 * hd0d
    simp only [detM, A1, A2, g1, g2, g3, g4, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5] at e ⊢
    linear_combination e
  · csimp
    simp only [detM, A1, A2, g1, g2, g3, g4, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5, nrG, yK2num] at hy ⊢
    linear_combination (-1 : ℝ) * hy

set_option maxHeartbeats 600000 in
/-- (II) for G4 via S4a (`F = x5 - x6`; the `R3Q` slot carries `mu E1`, `e = 0`). -/
theorem hII_g4 (hd0 : P.det4 ≠ 0) (hn0 : P.nrG ≠ 0) :
    P.F4 + P.th4 • E0V - P.yK4 • P.rG - ((P.kap4 * (P.r - P.f)) * P.D5) • P.w4
      + ((-P.kap4 * P.g2) * (0:ℝ)) • E1V = (-P.kap4 * P.L) • P.t := by
  have hκ : P.kap4 * P.det4 =
      P.W * (P.D5 + P.f * (1 - P.d)) + P.f * P.p * (P.e + P.f - 1) := by
    unfold kap4; field_simp
  have hth : P.th4 * P.det4 = P.TH4num := by unfold th4; field_simp
  have hy : P.yK4 * P.nrG = P.yK4num := by unfold yK4; field_simp
  have hthf : P.th4 * P.det4 * P.f = P.TH4num * P.f := by rw [hth]
  have hthW : P.th4 * P.det4 * P.W = P.TH4num * P.W := by rw [hth]
  have hκC : P.kap4 * P.det4 * ((P.r - P.f) * P.D5 * P.c46) =
      (P.W * (P.D5 + P.f * (1 - P.d)) + P.f * P.p * (P.e + P.f - 1)) *
        ((P.r - P.f) * P.D5 * P.c46) := by rw [hκ]
  have hκQ : P.kap4 * P.det4 * P.Q =
      (P.W * (P.D5 + P.f * (1 - P.d)) + P.f * P.p * (P.e + P.f - 1)) * P.Q := by rw [hκ]
  refine vec_eq_of_func P hn0 _ _ ?_ ?_ ?_
  · csimp
    apply mul_left_cancel₀ hd0
    simp only [det4, TH4num, Q, WDG, L, g2, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5, nrG] at hthf hκC ⊢
    linear_combination hthf - hκC
  · csimp
    apply mul_left_cancel₀ hd0
    simp only [det4, TH4num, Q, WDG, L, g2, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5, nrG] at hthW hκQ ⊢
    linear_combination hthW - hκQ
  · csimp
    simp only [det4, TH4num, Q, WDG, L, g2, c46, X, d4, d5, d0, b3, b5, k1, sig5, sg4, k, W, D5, nrG, yK4num] at hy ⊢
    linear_combination (-1 : ℝ) * hy

/-- Tail view-02, `z3 > z6` (S* certificate `{C0264T, K02G, R3Q, T0536, OB01, g00}`). -/
theorem tailK34_g3 (G : Gm)
    (hp : 0 < P.p) (hq : 0 < P.q) (hf : 0 < P.f) (hr : P.r < 1) (hD5 : 0 < P.D5)
    (hW : 0 < P.W) (hsg4 : 0 < P.sg4) (hd4 : 0 < P.d4)
    (hdet : 0 < P.detM) (hg1 : P.g1 < 0) (hg2 : P.g2 < 0) (hA2 : 0 < P.A2)
    (hnum : P.yK3num < 0) (hden : P.nrG < 0)
    (hC : 0 ≤ G.b P.w4 P.rc) (hK : 0 ≤ G.b uV P.rG) (hR : 0 ≤ G.b P.tR P.rho)
    (hT : 0 ≤ G.b P.w3 P.t) (h00 : 0 < G.g00) (h01 : G.g01 ≤ 0) :
    0 < G.b P.F3 uV := by
  have hX : 0 < P.X := by
    simp only [X]
    have := mul_pos hf (add_pos hp hq)
    have := mul_pos (sub_pos.2 hr) hD5
    linarith
  have hκ : 0 < P.kap3 := div_pos (mul_pos hW hX) hdet
  have hth : 0 < P.th3 := div_pos (mul_pos hX hA2) hdet
  have hyK : 0 ≤ P.yK3 := (div_pos_of_neg_of_neg hnum hden).le
  have hg3 : P.g3 < 0 := by
    simp only [g3]
    have := mul_pos hsg4 hd4
    linarith
  refine cert_pos G _ E0V uV P.t P.rG P.rho P.w4 P.w3 P.rc P.tR
    (-P.kap3 * P.g1) (-P.kap3 * P.g2) (-P.kap3 * P.g3) P.yK3 P.th3 (-P.kap3 * P.g4) P.D5 P.e
    (hI_star P _) (hII_g3 P hdet.ne' hden.ne) P.rc_eq P.tR_eq ?_ ?_ ?_ hyK hth hC hK hR hT
    (neg_bE0u G h00 h01)
  · nlinarith [mul_pos hκ (neg_pos.2 hg1)]
  · nlinarith [mul_pos hκ (neg_pos.2 hg2)]
  · nlinarith [mul_pos hκ (neg_pos.2 hg3)]

/-- Tail view-02, `z5 > z1` (same S* certificate, other fact). -/
theorem tailK34_g2 (G : Gm)
    (hp : 0 < P.p) (he : 0 < P.e) (hf : 0 < P.f) (hd : P.d < 1)
    (hW : 0 < P.W) (hsg4 : 0 < P.sg4) (hd4 : 0 < P.d4)
    (hdet : 0 < P.detM) (hg1 : P.g1 < 0) (hg2 : P.g2 < 0) (hA1 : 0 < P.A1) (hA2 : 0 < P.A2)
    (hd51 : P.d5 < P.p)
    (hnum : P.yK2num < 0) (hden : P.nrG < 0)
    (hC : 0 ≤ G.b P.w4 P.rc) (hK : 0 ≤ G.b uV P.rG) (hR : 0 ≤ G.b P.tR P.rho)
    (hT : 0 ≤ G.b P.w3 P.t) (h00 : 0 < G.g00) (h01 : G.g01 ≤ 0) :
    0 < G.b P.F2 uV := by
  have hdd : 0 < P.d0 - P.d5 := by
    have e1 : P.d0 - P.d5 = P.W * (1 - P.d) + P.p * (P.e + P.f) := by
      simp only [d0, d5]; ring
    rw [e1]
    have := mul_pos hW (sub_pos.2 hd)
    have := mul_pos hp (add_pos he hf)
    linarith
  have hκ : 0 < P.kap2 := div_pos (mul_pos hf hdd) hdet
  have hth : 0 < P.th2 := by
    refine div_pos ?_ hdet
    have := mul_pos hf hA2
    have := mul_pos hA1 (sub_pos.2 hd51)
    nlinarith
  have hyK : 0 ≤ P.yK2 := (div_pos_of_neg_of_neg hnum hden).le
  have hg3 : P.g3 < 0 := by
    simp only [g3]
    have := mul_pos hsg4 hd4
    linarith
  refine cert_pos G _ E0V uV P.t P.rG P.rho P.w4 P.w3 P.rc P.tR
    (-P.kap2 * P.g1) (-P.kap2 * P.g2) (-P.kap2 * P.g3) P.yK2 P.th2 (-P.kap2 * P.g4) P.D5 P.e
    (hI_star P _) (hII_g2 P hdet.ne' hden.ne) P.rc_eq P.tR_eq ?_ ?_ ?_ hyK hth hC hK hR hT
    (neg_bE0u G h00 h01)
  · nlinarith [mul_pos hκ (neg_pos.2 hg1)]
  · nlinarith [mul_pos hκ (neg_pos.2 hg2)]
  · nlinarith [mul_pos hκ (neg_pos.2 hg3)]

/-- Tail view-02, `z5 > z6` via S4a `{C0264T, K02G, T0536, OB01, OB12, g00}`; `TH4` is the
single open inequality `0 < TH4num`. -/
theorem tailK34_g4_S4a (G : Gm)
    (hp : 0 < P.p) (hb : 0 < P.b) (hf : 0 < P.f) (hD5 : 0 < P.D5) (hW : 0 < P.W)
    (hd : P.d < 1) (he : 1 < P.e) (hrf : P.f < P.r) (hc : P.c < 1) (hWDG : 0 < P.WDG)
    (hL : 0 < P.L) (hg2 : P.g2 < 0) (hTH4 : 0 < P.TH4num)
    (hnum : P.yK4num < 0) (hden : P.nrG < 0)
    (hC : 0 ≤ G.b P.w4 P.rc) (hK : 0 ≤ G.b uV P.rG) (hT : 0 ≤ G.b P.w3 P.t)
    (h00 : 0 < G.g00) (h01 : G.g01 ≤ 0) (h12 : G.g12 ≤ 0) :
    0 < G.b P.F4 uV := by
  have hd0 : 0 < P.d0 := by
    simp only [d0]
    have : 0 < P.W + P.p := add_pos hW hp
    exact this
  have hdet4 : 0 < P.det4 := by
    simp only [det4]
    have h1 := mul_pos (mul_pos hf hWDG) hL
    have h2 : 0 < P.f * P.b * P.d0 + (1 - P.c) * P.WDG :=
      add_pos (mul_pos (mul_pos hf hb) hd0) (mul_pos (sub_pos.2 hc) hWDG)
    have h3 := mul_pos (mul_pos (sub_pos.2 hrf) hD5) h2
    nlinarith
  have hκnum : 0 < P.W * (P.D5 + P.f * (1 - P.d)) + P.f * P.p * (P.e + P.f - 1) := by
    have h1 := mul_pos hW (add_pos hD5 (mul_pos hf (sub_pos.2 hd)))
    have h2 := mul_pos (mul_pos hf hp) (show 0 < P.e + P.f - 1 by linarith)
    linarith
  have hκ : 0 < P.kap4 := div_pos hκnum hdet4
  have hth : 0 < P.th4 := div_pos hTH4 hdet4
  have hyK : 0 ≤ P.yK4 := (div_pos_of_neg_of_neg hnum hden).le
  have hOB : 0 ≤ G.b P.tR0 E1V := by
    have e : G.b P.tR0 E1V = P.D5 * (-G.g01) + P.f * (-G.g12) := by
      simp only [Gm.b, bil]; csimp; ring
    rw [e]
    exact add_nonneg (mul_nonneg hD5.le (neg_nonneg.2 h01)) (mul_nonneg hf.le (neg_nonneg.2 h12))
  refine cert_pos G _ E0V uV P.t P.rG E1V P.w4 P.w3 P.rc P.tR0
    (P.kap4 * (P.r - P.f)) (-P.kap4 * P.g2) (P.kap4 * (1 - P.c)) P.yK4 P.th4 (-P.kap4 * P.L)
    P.D5 0 (hI_s4a P _) (hII_g4 P hdet4.ne' hden.ne) P.rc_eq P.tR0_eq ?_ ?_ ?_ hyK hth hC hK hOB hT
    (neg_bE0u G h00 h01)
  · exact (mul_pos hκ (sub_pos.2 hrf)).le
  · nlinarith [mul_pos hκ (neg_pos.2 hg2)]
  · exact (mul_pos hκ (sub_pos.2 hc)).le

end Pt

/-! Satisfiability: the exact shape `s208tailP3023_005542` (K4) of `w351/rowsC.txt` and an exact
symmetric positive definite `G0` (leading minors `8/5, 4.48, > 0`) with off-diagonals `<= 0` and
all four rows strictly positive; every hypothesis of the three theorems holds. -/

noncomputable def P0 : Pt := ⟨11316890267/12500000000, 761983780017/500000000000, 65523034143/125000000000,
  1041139/1000000, 77411/1000000, 299749/500000, 432563/500000, 1626327/1000000, 857/6250⟩

noncomputable def G0 : Gm := ⟨8/5, 29/10, 17/10, -2/5, 0, -11/10⟩

set_option maxHeartbeats 1000000 in
theorem ex_g3 : 0 < G0.b P0.F3 uV := by
  apply Pt.tailK34_g3 P0 G0 <;>
  norm_num [Pt.W, Pt.D5, Pt.sg4, Pt.k, Pt.sig5, Pt.X, Pt.d4, Pt.b3, Pt.b5, Pt.d5, Pt.d0, Pt.k1, Pt.g1, Pt.g2, Pt.g3, Pt.g4, Pt.c46, Pt.A1, Pt.A2, Pt.detM, Pt.nrG, Pt.WDG, Pt.L, Pt.Q, Pt.det4, Pt.kap3, Pt.th3, Pt.yK3num, Pt.kap2, Pt.th2, Pt.yK2num, Pt.kap4, Pt.TH4num, Pt.th4, Pt.yK4num, Pt.w4, Pt.w3, Pt.t, Pt.rc, Pt.tR, Pt.tR0, Pt.rho, Pt.rG, Pt.F3, Pt.F2, Pt.F4, P0, G0, Gm.b, bil, uV]

set_option maxHeartbeats 1000000 in
theorem ex_g2 : 0 < G0.b P0.F2 uV := by
  apply Pt.tailK34_g2 P0 G0 <;>
  norm_num [Pt.W, Pt.D5, Pt.sg4, Pt.k, Pt.sig5, Pt.X, Pt.d4, Pt.b3, Pt.b5, Pt.d5, Pt.d0, Pt.k1, Pt.g1, Pt.g2, Pt.g3, Pt.g4, Pt.c46, Pt.A1, Pt.A2, Pt.detM, Pt.nrG, Pt.WDG, Pt.L, Pt.Q, Pt.det4, Pt.kap3, Pt.th3, Pt.yK3num, Pt.kap2, Pt.th2, Pt.yK2num, Pt.kap4, Pt.TH4num, Pt.th4, Pt.yK4num, Pt.w4, Pt.w3, Pt.t, Pt.rc, Pt.tR, Pt.tR0, Pt.rho, Pt.rG, Pt.F3, Pt.F2, Pt.F4, P0, G0, Gm.b, bil, uV]

set_option maxHeartbeats 1000000 in
theorem ex_g4 : 0 < G0.b P0.F4 uV := by
  apply Pt.tailK34_g4_S4a P0 G0 <;>
  norm_num [Pt.W, Pt.D5, Pt.sg4, Pt.k, Pt.sig5, Pt.X, Pt.d4, Pt.b3, Pt.b5, Pt.d5, Pt.d0, Pt.k1, Pt.g1, Pt.g2, Pt.g3, Pt.g4, Pt.c46, Pt.A1, Pt.A2, Pt.detM, Pt.nrG, Pt.WDG, Pt.L, Pt.Q, Pt.det4, Pt.kap3, Pt.th3, Pt.yK3num, Pt.kap2, Pt.th2, Pt.yK2num, Pt.kap4, Pt.TH4num, Pt.th4, Pt.yK4num, Pt.w4, Pt.w3, Pt.t, Pt.rc, Pt.tR, Pt.tR0, Pt.rho, Pt.rG, Pt.F3, Pt.F2, Pt.F4, P0, G0, Gm.b, bil, uV]

theorem ex_g1 : 0 < G0.b E1V uV := tailK34_g1 G0 (by norm_num [G0]) (by norm_num [G0])

theorem ex_z01 : 0 < G0.b ![-1, 0, 0] uV := tailK34_z01 G0 (by norm_num [G0]) (by norm_num [G0])

end Minimality.TailK34Facts
