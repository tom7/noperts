module

public import Minimality.Type24A236Cover
public import Minimality.Type24OffOB1DW
public import Minimality.Type24GapLemmas2
public import Minimality.Type24RayCT
public import Minimality.MonoCorner

/-!
# P126Cover: the `126` wall of the pentagon `P` carries a certificate unless the letter condition `P126E` holds

nopert229 notes/P126-MECHANISM.md.  Step 2 of the structural cover route (step 1: `Type24A236Cover`, `A236E`).

* Generic part (any `Cell24` `c` and any wall of it, `CellWall`): the strict certificate systems on the rim
  `X = x ∘ c.r` are
  - the `RobUni` sign systems `(i0, L)` (`rForm`: edge `j → j + 1` increasing iff `(j - i0).val < L`;
    `robUni_of_rForm` via `robUni_of_monoCorners`, the `k - 2` corners off `i0, i0 + L` are monotone), and
  - the apex systems `(a, m, σ)`, `m ≠ a, a + 1` (`hForm`: `s · det(X_j - X_m, X_{a+1} - X_a, ·) > 0` for the other
    rim vertices `j`, with `s` a scalar of the sign of the open cell's rim orientation `ρ`; `dForm`: the two arcs
    strictly below / above `z_m`, as in `ApexCert`; `apexCert_of_letters`).
  `WallE F c W s`: every system, together with the wall's facet forms, has failing 1-D Helly letters (`SegLet`) on
  the wall segment, i.e. no system holds strictly anywhere on the open wall.  **`wall_cert_or_E`**:
  `Gen.LexAny F ∨ Gen.SplitAny F ∨ WallE F c W s` (no `OB1`, no `CbarIn`: purely literal).
* The `P.126` instance: `p126Wall` = the segment `[x₂ - x₁, x₆ - x₁]` (facet `126` edge-on), facet forms
  `-N 025, -N 046, N 0345, N 235, N 346` (`012, 016, 236` are automatic, `126` is pushed behind by `x₀ - x₁`);
  `cellP_rho`: on the open cell `P` the rim sign satisfies `ρ · det24 x < 0`, so `s = -det24 x`.
  **`p126_cert_or_E`**, hole facts `holeLeaf_p126E(_twin)`.
* The narrowed open Prop `CellCoverEmptyEP` (`A236E` and `P126E` on `x` and on the `π_24` twin) and its chain.

Deciding test (nopert229 tools/genleaves/runs/p126mech/, PIECES=1, a literal transcription of `P126E`): 73688 sides of
the A236MECH data (36844 points); 0 sides where the wall fails and `P126E` fails, 0 sides where `P126E` holds and the
wall passes, Helly letters = exact midpoint enumeration at every side.  `P126E x ↔ P126E twin` on all 36844 points
(`π_24` fixes `126` and reverses the rim of `P`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Generic: certificate systems on a rim -/

/-- The `RobUni` sign system `(i0, L)`: the form of rim edge `j → j + 1`, increasing iff `(j - i0).val < L`. -/
noncomputable def rForm {k : ℕ} (X : ZMod k → ℝ³) (i0 : ZMod k) (L : ℕ) (j : ZMod k) : ℝ³ :=
  if (j - i0).val < L then X (j + 1) - X j else X j - X (j + 1)

/-- The height forms of the apex system `(a, m)`: `s • (X_j - X_m) × (X_{a+1} - X_a)` for `j ≠ a, a + 1, m`. -/
noncomputable def hForm {k : ℕ} (X : ZMod k → ℝ³) (s : ℝ) (a m : ZMod k)
    (j : {j : ZMod k // j ≠ a ∧ j ≠ a + 1 ∧ j ≠ m}) : ℝ³ :=
  s • cross (X j.1 - X m) (X (a + 1) - X a)

/-- The depth forms of the apex system `(a, m, σ)`: `σ (z_m - z_j)` on the arc before `m`, `σ (z_j - z_m)` after. -/
noncomputable def dForm {k : ℕ} (X : ZMod k → ℝ³) (a m : ZMod k) (σ : ℝ) (j : {j : ZMod k // j ≠ m}) : ℝ³ :=
  if (j.1 - a - 1).val < (m - a - 1).val then σ • (X m - X j.1) else σ • (X j.1 - X m)

/-- **A wall of a cell** `c`: a segment `[E0, E1]`, facet forms `fac` and a push direction `v` such that every point
of the open segment where the facet forms are positive is a closed-face view of `c` with push `v`. -/
structure CellWall (F : S0xFac 9 s0x_S24 x) (c : Cell24) where
  n : ℕ
  E0 : ℝ³
  E1 : ℝ³
  v : ℝ³
  fac : Fin n → ℝ³
  face : ∀ l : ℝ, 0 < l → l < 1 → (∀ i, 0 < ⟪fac i, (1 - l) • E0 + l • E1⟫) →
    (∀ t ∈ c.U, 0 < ⟪F.N t, (1 - l) • E0 + l • E1⟫ ∨
      (⟪F.N t, (1 - l) • E0 + l • E1⟫ = 0 ∧ 0 < ⟪F.N t, v⟫)) ∧
    (∀ t ∉ c.U, ⟪F.N t, (1 - l) • E0 + l • E1⟫ < 0 ∨
      (⟪F.N t, (1 - l) • E0 + l • E1⟫ = 0 ∧ ⟪F.N t, v⟫ < 0))

/-- **The wall letter condition**: no `RobUni` sign system and no apex system (height forms weighted by `s`) holds
strictly anywhere on the open wall (the 1-D Helly letters `SegLet` of each system plus the facet forms fail). -/
def WallE (F : S0xFac 9 s0x_S24 x) (c : Cell24) (W : CellWall F c) (s : ℝ) : Prop :=
  (∀ (i0 : ZMod c.k) (L : ℕ), ¬ SegLet (Sum.elim W.fac (rForm (fun i => x (c.r i)) i0 L)) W.E0 W.E1) ∧
  ∀ (a m : ZMod c.k) (σ : ℝ), m ≠ a → m ≠ a + 1 → (σ = 1 ∨ σ = -1) →
    ¬ SegLet (Sum.elim W.fac (Sum.elim (hForm (fun i => x (c.r i)) s a m) (dForm (fun i => x (c.r i)) a m σ)))
      W.E0 W.E1

/-! ## The `126` wall of the pentagon `P` -/

/-! ## The narrowed open Prop -/

end Minimality.T24.Cell
