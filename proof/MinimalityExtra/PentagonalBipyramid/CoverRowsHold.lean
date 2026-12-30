module

public import MinimalityExtra.PentagonalBipyramid.CoverStepsG
public import MinimalityExtra.PentagonalBipyramid.CoverStepsX
public import MinimalityExtra.PentagonalBipyramid.CoverGates
public import MinimalityExtra.PentagonalBipyramid.CoverBoxes

/-!
# From the rows in real numbers to the systems of the cover

* `rowsG_hold`, `rowsX_hold`: the numbers of `RowsG` and `RowsX` satisfy the rows of `sysG` and `sysX`.
* `no_rowsG`, `no_rowsX`: if the checker has closed a box, the box contains no solution of the rows.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.OpenShape.Cover

open MinimalityLibrary.EmptyBoxCertificate

set_option maxRecDepth 100000

variable {n w z D g x tau rho nu lam Q S : ℝ}

/-- `Box` as the list of the ends. -/
theorem inBox {n0 n1 z0 D0 D1 g0 g1 tau1 nu1 lam1 : ℤ} (h : Box n0 n1 z0 D0 D1 g0 g1 tau1 nu1 lam1 n w z D g tau rho nu lam Q S) :
    InBox [(n0, n1), (0, 16777216), (z0, 16777216), (D0, D1), (g0, g1), (0, tau1), (0, 16777216), (0, nu1), (0, lam1), (0, 16777216), (0, 16777216)]
      [n, w, z, D, g, tau, rho, nu, lam, Q, S] := by
  simp only [InBox, and_true, Int.cast_zero, Int.cast_ofNat]
  exact ⟨h.n, h.w, h.z, h.D, h.g, h.tau, h.rho, h.nu, h.lam, h.Q, h.S⟩

theorem rowG80 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 80 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG80 h
  exact fun _ => k
theorem rowG101 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 101 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG101 h
  exact fun _ => k
theorem rowG94 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 94 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG94 h
  exact fun _ => k
theorem rowG113 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 113 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG113 h
  exact fun _ => k
theorem rowG125 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 125 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG125 h
  exact fun _ => k
theorem rowG139 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 139 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG139 h
  exact fun _ => k
theorem rowG155 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 155 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG155 h
  exact fun _ => k
theorem rowG219 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 219 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG219 h
  exact fun _ => k
theorem rowG58 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 58 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG58 h
  exact fun _ => k
theorem rowG240 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 240 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG240 h
  exact fun _ => k
theorem rowG243 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 243 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG243 h
  exact fun _ => k
theorem rowG29 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 29 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG29 h
  exact fun _ => k
theorem rowG51 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 51 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG51 h
  exact fun _ => k
theorem rowG13 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 13 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG13 h
  exact fun _ => k
theorem rowG248 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 248 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG248 h
  exact fun _ => k
theorem rowG272 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 272 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG272 h
  exact fun _ => k
theorem rowG279 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 279 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG279 h
  exact fun _ => k
theorem rowG286 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 286 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG286 h
  exact fun _ => k
theorem rowG289 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 289 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG289 h
  exact fun _ => k
theorem rowG147 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 147 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG147 h
  exact fun _ => k
theorem rowG40 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 40 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG40 h
  exact fun _ => k
theorem rowG298 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 298 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG298 h
  exact fun _ => k
theorem rowG300 (h : RowsG n w z D g tau rho nu lam Q S) : ({ reg := 300 } : Row).Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) := by
  have k := gateG300 h
  exact fun _ => k

/-- All rows. -/
theorem rowsG_hold (h : RowsG n w z D g tau rho nu lam Q S) : ∀ r ∈ sysG.rows, r.Holds (sysG.value [n, w, z, D, g, tau, rho, nu, lam, Q, S]) :=
  List.forall_mem_cons.2 ⟨rowG80 h, List.forall_mem_cons.2 ⟨rowG101 h, List.forall_mem_cons.2 ⟨rowG94 h, List.forall_mem_cons.2 ⟨rowG113 h, List.forall_mem_cons.2 ⟨rowG125 h, List.forall_mem_cons.2 ⟨rowG139 h, List.forall_mem_cons.2 ⟨rowG155 h, List.forall_mem_cons.2 ⟨rowG219 h, List.forall_mem_cons.2 ⟨rowG58 h, List.forall_mem_cons.2 ⟨rowG240 h, List.forall_mem_cons.2 ⟨rowG243 h, List.forall_mem_cons.2 ⟨rowG29 h, List.forall_mem_cons.2 ⟨rowG51 h, List.forall_mem_cons.2 ⟨rowG13 h, List.forall_mem_cons.2 ⟨rowG248 h, List.forall_mem_cons.2 ⟨rowG272 h, List.forall_mem_cons.2 ⟨rowG279 h, List.forall_mem_cons.2 ⟨rowG286 h, List.forall_mem_cons.2 ⟨rowG289 h, List.forall_mem_cons.2 ⟨rowG147 h, List.forall_mem_cons.2 ⟨rowG40 h, List.forall_mem_cons.2 ⟨rowG298 h, List.forall_mem_cons.2 ⟨rowG300 h, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem rowX87 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 87 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX87 h
  exact fun _ => k
theorem rowX108 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 108 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX108 h
  exact fun _ => k
theorem rowX101 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 101 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX101 h
  exact fun _ => k
theorem rowX121 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 121 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX121 h
  exact fun _ => k
theorem rowX133 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 133 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX133 h
  exact fun _ => k
theorem rowX147 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 147 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX147 h
  exact fun _ => k
theorem rowX163 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 163 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX163 h
  exact fun _ => k
theorem rowX227 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 227 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX227 h
  exact fun _ => k
theorem rowX65 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 65 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX65 h
  exact fun _ => k
theorem rowX248 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 248 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX248 h
  exact fun _ => k
theorem rowX251 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 251 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX251 h
  exact fun _ => k
theorem rowX36 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 36 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX36 h
  exact fun _ => k
theorem rowX58 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 58 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX58 h
  exact fun _ => k
theorem rowX4 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 4 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX4 h
  exact fun _ => k
theorem rowX256 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 256 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX256 h
  exact fun _ => k
theorem rowX280 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 280 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX280 h
  exact fun _ => k
theorem rowX287 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 287 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX287 h
  exact fun _ => k
theorem rowX294 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 294 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX294 h
  exact fun _ => k
theorem rowX297 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 297 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX297 h
  exact fun _ => k
theorem rowX155 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 155 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX155 h
  exact fun _ => k
theorem rowX47 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 47 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX47 h
  exact fun _ => k
theorem rowX306 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 306 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX306 h
  exact fun _ => k
theorem rowX308 (h : RowsX n w z D x tau rho nu lam Q S) : ({ reg := 308 } : Row).Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) := by
  have k := gateX308 h
  exact fun _ => k

/-- All rows. -/
theorem rowsX_hold (h : RowsX n w z D x tau rho nu lam Q S) : ∀ r ∈ sysX.rows, r.Holds (sysX.value [n, w, z, D, x, tau, rho, nu, lam, Q, S]) :=
  List.forall_mem_cons.2 ⟨rowX87 h, List.forall_mem_cons.2 ⟨rowX108 h, List.forall_mem_cons.2 ⟨rowX101 h, List.forall_mem_cons.2 ⟨rowX121 h, List.forall_mem_cons.2 ⟨rowX133 h, List.forall_mem_cons.2 ⟨rowX147 h, List.forall_mem_cons.2 ⟨rowX163 h, List.forall_mem_cons.2 ⟨rowX227 h, List.forall_mem_cons.2 ⟨rowX65 h, List.forall_mem_cons.2 ⟨rowX248 h, List.forall_mem_cons.2 ⟨rowX251 h, List.forall_mem_cons.2 ⟨rowX36 h, List.forall_mem_cons.2 ⟨rowX58 h, List.forall_mem_cons.2 ⟨rowX4 h, List.forall_mem_cons.2 ⟨rowX256 h, List.forall_mem_cons.2 ⟨rowX280 h, List.forall_mem_cons.2 ⟨rowX287 h, List.forall_mem_cons.2 ⟨rowX294 h, List.forall_mem_cons.2 ⟨rowX297 h, List.forall_mem_cons.2 ⟨rowX155 h, List.forall_mem_cons.2 ⟨rowX47 h, List.forall_mem_cons.2 ⟨rowX306 h, List.forall_mem_cons.2 ⟨rowX308 h, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- A closed box contains no solution of the rows with the letter `g`. -/
theorem no_rowsG {n0 n1 z0 D0 D1 g0 g1 tau1 nu1 lam1 : ℤ} {X : ℕ} (h : sysG.Closed X 0)
    (hX : boxNumber [(n0, n1), (0, 16777216), (z0, 16777216), (D0, D1), (g0, g1), (0, tau1), (0, 16777216), (0, nu1), (0, lam1), (0, 16777216), (0, 16777216)] = X)
    (hr : ([(n0, n1), (0, 16777216), (z0, 16777216), (D0, D1), (g0, g1), (0, tau1), (0, 16777216), (0, nu1), (0, lam1), (0, 16777216), (0, 16777216)].all
      fun b => decide (-281474976710656 ≤ b.1 ∧ b.2 ≤ 281474976710656)) = true)
    (hB : Box n0 n1 z0 D0 D1 g0 g1 tau1 nu1 lam1 n w z D g tau rho nu lam Q S) (R : RowsG n w z D g tau rho nu lam Q S) : False :=
  h.absurd (by decide +kernel) hX hr rfl (inBox hB) (rowsG_hold R) (by simp [sysG])

/-- A closed box contains no solution of the rows with the letter `x`. -/
theorem no_rowsX {n0 n1 z0 D0 D1 g0 g1 tau1 nu1 lam1 : ℤ} {X : ℕ} (h : sysX.Closed X 0)
    (hX : boxNumber [(n0, n1), (0, 16777216), (z0, 16777216), (D0, D1), (g0, g1), (0, tau1), (0, 16777216), (0, nu1), (0, lam1), (0, 16777216), (0, 16777216)] = X)
    (hr : ([(n0, n1), (0, 16777216), (z0, 16777216), (D0, D1), (g0, g1), (0, tau1), (0, 16777216), (0, nu1), (0, lam1), (0, 16777216), (0, 16777216)].all
      fun b => decide (-281474976710656 ≤ b.1 ∧ b.2 ≤ 281474976710656)) = true)
    (hB : Box n0 n1 z0 D0 D1 g0 g1 tau1 nu1 lam1 n w z D x tau rho nu lam Q S) (R : RowsX n w z D x tau rho nu lam Q S) : False :=
  h.absurd (by decide +kernel) hX hr rfl (inBox hB) (rowsX_hold R) (by simp [sysX])

end MinimalityExtra.PentagonalBipyramid.OpenShape.Cover
