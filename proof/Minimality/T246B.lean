module

public import Minimality.G10Core3
public import Minimality.Type24ViewCell
public import Minimality.ChainAssembly
public import Minimality.FootView126

@[expose] public section

/-!
# The covector `bM` of the plane `246`

`bM x` is the covector with `⟪x 0 - x 1, b⟫ = e + f - 1`, `⟪x 2 - x 1, b⟫ = ⟪x 6 - x 1, b⟫ = -d`
(`(d, e, f) = Yf x 5`), i.e. `b = Σ coef_a E_a` with `G coef = (e+f-1, -d, -d)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.T246B

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView126 Minimality.ChainAssembly
  Minimality.T24.Sym Minimality.Frame Minimality.CoverOB1
  Minimality.H24K.SAT Minimality.TailK1aClose

variable {x : Fin 7 → ℝ³}

/-! ### pure algebra -/

theorem b0_pos {g i j k X Y d e f B0 B1 B2 mu h : ℝ}
    (hR0 : g * B0 - i * B1 - j * B2 = -(e + f - 1))
    (hR1 : -i * B0 + X * B1 - k * B2 = d) (hR2 : -j * B0 - k * B1 + Y * B2 = d)
    (hdet : 0 < g * (X * Y - k ^ 2) - i * (i * Y + j * k) - j * (i * k + j * X))
    (hM : 0 < X * Y - k ^ 2) (hmu : mu * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j)
    (hh : h = (e + f) - d * mu) (h1 : h < 1) : 0 < B0 := by
  have key : (g * (X * Y - k ^ 2) - i * (i * Y + j * k) - j * (i * k + j * X)) * B0 =
      (X * Y - k ^ 2) * (1 - h) := by
    rw [hh]
    linear_combination (X * Y - k ^ 2) * hR0 + (i * Y + j * k) * hR1 + (i * k + j * X) * hR2
      - d * hmu
  have : 0 < (g * (X * Y - k ^ 2) - i * (i * Y + j * k) - j * (i * k + j * X)) * B0 := by
    rw [key]; exact mul_pos hM (by linarith)
  exact pos_of_mul_pos_right this hdet.le

/-- Instance (A605 sec. 3: `G = diag(2,1,2)`, `(d,e,f) = (9/10,3/5,1/10)`). -/
example : (0 : ℝ) < 3 / 20 :=
  b0_pos (g := 2) (i := 0) (j := 0) (k := 0) (X := 1) (Y := 2) (d := 9 / 10) (e := 3 / 5)
    (f := 1 / 10) (B0 := 3 / 20) (B1 := 9 / 10) (B2 := 9 / 20) (mu := 0) (h := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### frame vectors and the covector `bM` -/

/-- `α₀ E₀ + α₁ E₁ + α₂ E₂` with `E₀ = x 0 - x 1`, `E₁ = x 2 - x 1`, `E₂ = x 6 - x 1`. -/
noncomputable def vec (x : Fin 7 → ℝ³) (α : Fin 3 → ℝ) : ℝ³ :=
  α 0 • (x 0 - x 1) + α 1 • (x 2 - x 1) + α 2 • (x 6 - x 1)

/-! ### facet pairings -/

private theorem inner_vec_N (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (α : Fin 3 → ℝ) :
    ⟪F.N t, vec x α⟫ = α 0 * (F.f t (x 0) - F.f t (x 1)) + α 1 * (F.f t (x 2) - F.f t (x 1)) +
      α 2 * (F.f t (x 6) - F.f t (x 1)) := by
  simp only [vec, inner_add_right, real_inner_smul_right, F.hN]

/-- Facet 7: `⟪N7, vec α⟫ = m (-ω3 α₀ + α₁ + α₂)`, `m = -f7(x 1) > 0`. -/
theorem pair7 (F : S0xFac 9 s0x_S24 x) (α : Fin 3 → ℝ) :
    ⟪F.N 7, vec x α⟫ = (-F.f 7 (x 1)) * (-omega3 x * α 0 + α 1 + α 2) ∧ 0 < -F.f 7 (x 1) := by
  have T := T24.M4.type24OfFac F
  have hm : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have z2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have z6 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  have z3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have e := T24.M4.fac_eval F 7 3
  rw [z3, z2, z6] at e
  have e3 := T24.M4.eq3 F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have key : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    have : oblX0 x 3 * (F.f 7 (x 0) - F.f 7 (x 1) - omega3 x * F.f 7 (x 1)) = 0 := by
      linear_combination (-1 : ℝ) * e + F.f 7 (x 1) * e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  refine ⟨?_, by linarith⟩
  rw [inner_vec_N, z2, z6, key]; ring

/-! ### the closing theorem -/

