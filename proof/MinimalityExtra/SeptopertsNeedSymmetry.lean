module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.OneVertexMoves

/-!
# The certificates for the Septopert and for Septopert Classic

`septopert` and `classic` are the integer coordinates of the two solids.  For each of them the vertices 0,
3 and 6 get their poses and first-order motions (see `OneVertexMoves.lean`), checked in integer
arithmetic.  `one_vertex_septopert` and `one_vertex_classic` are the results.
-/

@[expose] public section

namespace SymReq
open Minimality SymOpen Finset

/-- The Septopert. -/
def septopert : Fin 7 → Fin 3 → ℤ :=
  ![![-7, 7, 7], ![7, -7, 7], ![7, 7, -7], ![3, -4, -4], ![-4, 3, -4], ![-4, -4, 3], ![7, 7, 7]]

/-- Septopert Classic. -/
def classic : Fin 7 → Fin 3 → ℤ :=
  ![![-940638, 327651, 327651], ![327651, -940638, 327651], ![327651, 327651, -940638],
    ![703968, 47788, 47788], ![47788, 703968, 47788], ![47788, 47788, 703968],
    ![-514207, -514207, -514207]]

def septopert_v6a : Pose :=
  ⟨ps01, ss01, ![-2, 6, 3],
    ![![1, 4, 5], ![1, 6, 5], ![2, 4, 6], ![1, 6, 4], ![4, 5, 2], ![5, 1, 4], ![6, 2, 1]]⟩

def septopert_v6b : Pose :=
  ⟨ps12, ss12, ![-3, 2, -6],
    ![![0, 6, 5], ![0, 3, 5], ![2, 3, 6], ![3, 5, 2], ![0, 6, 3], ![5, 0, 3], ![6, 2, 0]]⟩

def septopert_v6c : Pose :=
  ⟨ps02, ss02, ![-6, -3, 2],
    ![![0, 4, 6], ![1, 6, 3], ![0, 4, 3], ![3, 1, 4], ![4, 3, 0], ![0, 4, 1], ![6, 0, 1]]⟩

def septopert_v0p : Pose :=
  ⟨ps12, ss12, ![-3, 2, -6],
    ![![0, 6, 5], ![0, 3, 5], ![2, 3, 6], ![3, 5, 2], ![0, 6, 3], ![5, 0, 3], ![6, 2, 0]]⟩

def septopert_v0m : Pose :=
  ⟨ps12, ss12, ![-3, -6, 2],
    ![![0, 4, 6], ![1, 6, 3], ![0, 4, 3], ![3, 1, 4], ![4, 3, 0], ![0, 4, 1], ![6, 0, 1]]⟩

def septopert_v3p : Pose :=
  ⟨ps12, ss12, ![-6, -3, 2],
    ![![0, 4, 6], ![1, 6, 3], ![0, 4, 3], ![3, 1, 4], ![4, 3, 0], ![0, 4, 1], ![6, 0, 1]]⟩

def septopert_v3m : Pose :=
  ⟨ps12, ss12, ![-6, 2, -3],
    ![![0, 6, 5], ![0, 3, 5], ![2, 3, 6], ![3, 5, 2], ![0, 6, 3], ![5, 0, 3], ![6, 2, 0]]⟩

def septopert_v0arc0 : Pose :=
  ⟨pr, sr, ![-2, 3, 6],
    ![![1, 4, 5], ![1, 6, 5], ![2, 4, 6], ![1, 6, 4], ![4, 5, 2], ![5, 1, 4], ![6, 2, 1]]⟩

def septopert_v0arc1 : Pose :=
  ⟨pr2, sr2, ![6, -5, -2],
    ![![1, 5, 2], ![1, 5, 6], ![2, 6, 4], ![1, 5, 4], ![4, 2, 5], ![5, 4, 1], ![6, 1, 2]]⟩

def septopert_v0arc2 : Pose :=
  ⟨pr2, sr2, ![-3, -6, 2],
    ![![0, 4, 6], ![1, 6, 3], ![0, 4, 3], ![3, 1, 4], ![4, 3, 0], ![0, 4, 1], ![6, 0, 1]]⟩

def septopert_v0arc3 : Pose :=
  ⟨pr2, sr2, ![-2, -5, 6],
    ![![0, 4, 6], ![1, 6, 3], ![0, 4, 1], ![3, 1, 4], ![4, 3, 0], ![0, 4, 3], ![6, 0, 1]]⟩

def septopert_v3arc0 : Pose :=
  ⟨pr, sr, ![5, 1, 2],
    ![![0, 1, 2], ![1, 3, 0], ![2, 0, 3], ![3, 2, 1], ![0, 1, 2], ![0, 1, 3], ![0, 1, 2]]⟩

def septopert_v3arc1 : Pose :=
  ⟨pr, sr, ![-2, 6, 3],
    ![![1, 4, 5], ![1, 6, 5], ![2, 4, 6], ![1, 6, 4], ![4, 5, 2], ![5, 1, 4], ![6, 2, 1]]⟩

def septopert_v3arc2 : Pose :=
  ⟨pr, sr, ![2, 5, 1],
    ![![0, 1, 4], ![1, 2, 0], ![2, 4, 1], ![0, 1, 2], ![4, 0, 2], ![0, 1, 2], ![0, 1, 2]]⟩

def septopert_v3arc3 : Pose :=
  ⟨pr2, sr2, ![-6, -3, 2],
    ![![0, 4, 6], ![1, 6, 3], ![0, 4, 3], ![3, 1, 4], ![4, 3, 0], ![0, 4, 1], ![6, 0, 1]]⟩

theorem septopert_v0_sector0 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (-27) * b - (-9) * a)
    (h2 : 0 ≤ a * (-9) - b * (27)) : Opens {pts septopert} (pts septopert) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v0arc0 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v0arc0 0
    ![-27, -9, -9] ![-9, -6, 2] ![4, -1, 0])
   (by decide +kernel : Good septopert septopert_v0arc0 0
    ![27, -9, -9] ![-6, -4, 1] ![6, -7, 0])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v0_sector1 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (27) * b - (-9) * a)
    (h2 : 0 ≤ a * (8) - b * (24)) : Opens {pts septopert} (pts septopert) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v0arc1 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v0arc1 0
    ![27, -9, -9] ![3, 5, -4] ![0, -5, -8])
   (by decide +kernel : Good septopert septopert_v0arc1 0
    ![24, 8, 8] ![3, 5, -4] ![0, -5, -8])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v0_sector2 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (27) * b - (9) * a)
    (h2 : 0 ≤ a * (9) - b * (-27)) : Opens {pts septopert} (pts septopert) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v0arc2 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v0arc2 0
    ![27, 9, 9] ![-6, 2, -9] ![-1, 0, 4])
   (by decide +kernel : Good septopert septopert_v0arc2 0
    ![-27, 9, 9] ![-4, 1, -6] ![-7, 0, 6])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v0_sector3 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (-27) * b - (9) * a)
    (h2 : 0 ≤ a * (-8) - b * (-24)) : Opens {pts septopert} (pts septopert) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v0arc3 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v0arc3 0
    ![-27, 9, 9] ![4, -5, -3] ![-8, -5, 0])
   (by decide +kernel : Good septopert septopert_v0arc3 0
    ![-24, -8, -8] ![4, -5, -3] ![-8, -5, 0])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v0_plane (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Opens {pts septopert} (pts septopert) (Pi.single 0 !₂[a, b, b]) := by
  rcases le_total 0 ((-27) * b - (-9) * a) with h0 | h0 <;>
  rcases le_total 0 ((27) * b - (-9) * a) with h1 | h1 <;>
  rcases le_total 0 ((27) * b - (9) * a) with h2 | h2 <;>
  rcases le_total 0 ((-27) * b - (9) * a) with h3 | h3 <;>
  first
    | exact septopert_v0_sector0 h (by linarith) (by linarith)
    | exact septopert_v0_sector1 h (by linarith) (by linarith)
    | exact septopert_v0_sector2 h (by linarith) (by linarith)
    | exact septopert_v0_sector3 h (by linarith) (by linarith)

theorem septopert_v0 : Movable (pts septopert) 0 fun p => p ≠ pts septopert 0 :=
  movable_of_opens (opens_of_mirror12 (by decide) (by norm_num)
    (by decide +kernel : Pose.Fits septopert septopert_v0p)
    (by decide +kernel : Good septopert septopert_v0p 0
    ![0, 10, -10] ![5, 7, -2] ![-7, 6, 0])
    (by decide +kernel : Pose.Fits septopert septopert_v0m)
    (by decide +kernel : Good septopert septopert_v0m 0
    ![0, -10, 10] ![-5, 2, -7] ![-7, 0, 6])
    septopert_v0_plane)

theorem septopert_v3_sector0 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (-81) * b - (-54) * a)
    (h2 : 0 ≤ a * (0) - b * (117)) : Opens {pts septopert} (pts septopert) (Pi.single 3 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v3arc0 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v3arc0 3
    ![-81, -54, -54] ![-1, -3, 6] ![0, -40, -20])
   (by decide +kernel : Good septopert septopert_v3arc0 3
    ![117, 0, 0] ![-1, -3, 6] ![0, -39, -20])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v3_sector1 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (46) * b - (0) * a)
    (h2 : 0 ≤ a * (8) - b * (12)) : Opens {pts septopert} (pts septopert) (Pi.single 3 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v3arc1 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v3arc1 3
    ![46, 0, 0] ![12, -1, 8] ![0, 0, 2])
   (by decide +kernel : Good septopert septopert_v3arc1 3
    ![12, 8, 8] ![9, 0, 6] ![2, 0, -8])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v3_sector2 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (81) * b - (54) * a)
    (h2 : 0 ≤ a * (0) - b * (-117)) : Opens {pts septopert} (pts septopert) (Pi.single 3 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v3arc2 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v3arc2 3
    ![81, 54, 54] ![6, -1, -3] ![-20, 0, -40])
   (by decide +kernel : Good septopert septopert_v3arc2 3
    ![-117, 0, 0] ![6, -1, -3] ![-20, 0, -39])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v3_sector3 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (-46) * b - (0) * a)
    (h2 : 0 ≤ a * (-8) - b * (-12)) : Opens {pts septopert} (pts septopert) (Pi.single 3 !₂[a, b, b]) :=
  have hP : Pose.Fits septopert septopert_v3arc3 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good septopert septopert_v3arc3 3
    ![-46, 0, 0] ![-1, 8, 12] ![0, 2, 0])
   (by decide +kernel : Good septopert septopert_v3arc3 3
    ![-12, -8, -8] ![0, 6, 9] ![0, -8, 2])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem septopert_v3_plane (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Opens {pts septopert} (pts septopert) (Pi.single 3 !₂[a, b, b]) := by
  rcases le_total 0 ((-81) * b - (-54) * a) with h0 | h0 <;>
  rcases le_total 0 ((46) * b - (0) * a) with h1 | h1 <;>
  rcases le_total 0 ((81) * b - (54) * a) with h2 | h2 <;>
  rcases le_total 0 ((-46) * b - (0) * a) with h3 | h3 <;>
  first
    | exact septopert_v3_sector0 h (by linarith) (by linarith)
    | exact septopert_v3_sector1 h (by linarith) (by linarith)
    | exact septopert_v3_sector2 h (by linarith) (by linarith)
    | exact septopert_v3_sector3 h (by linarith) (by linarith)

theorem septopert_v3 : Movable (pts septopert) 3 fun p => p ≠ pts septopert 3 :=
  movable_of_opens (opens_of_mirror12 (by decide) (by norm_num)
    (by decide +kernel : Pose.Fits septopert septopert_v3p)
    (by decide +kernel : Good septopert septopert_v3p 3
    ![0, 9, -9] ![-1, 8, 12] ![0, -5, 1])
    (by decide +kernel : Pose.Fits septopert septopert_v3m)
    (by decide +kernel : Good septopert septopert_v3m 3
    ![0, -9, 9] ![1, -12, -8] ![0, 1, -5])
    septopert_v3_plane)

theorem septopert_v6 : Movable (pts septopert) 6 fun p => ¬∃ c : ℝ, p = !₂[c, c, c] :=
  movable_apex (t := 7) (by simp [pts, toR, septopert]) (opens_apex (by norm_num)
    (by decide +kernel : Pose.Fits septopert septopert_v6a)
    (by decide +kernel : Good septopert septopert_v6a 6
    ![8, -8, 0] ![3, 1, 1] ![3, 0, 2])
    (by decide +kernel : Pose.Fits septopert septopert_v6b)
    (by decide +kernel : Good septopert septopert_v6b 6
    ![0, 8, -8] ![1, 3, 1] ![2, 3, 0])
    (by decide +kernel : Pose.Fits septopert septopert_v6c)
    (by decide +kernel : Good septopert septopert_v6c 6
    ![-8, 0, 8] ![1, 1, 3] ![0, 2, 3]))

def classic_v6a : Pose :=
  ⟨ps01, ss01, ![-3, 1, -1],
    ![![1, 5, 4], ![1, 5, 6], ![2, 6, 4], ![1, 4, 2], ![4, 2, 5], ![5, 4, 1], ![6, 1, 2]]⟩

def classic_v6b : Pose :=
  ⟨ps12, ss12, ![-1, -3, 1],
    ![![0, 6, 5], ![0, 2, 3], ![2, 3, 6], ![3, 5, 2], ![0, 6, 5], ![5, 0, 3], ![6, 2, 0]]⟩

def classic_v6c : Pose :=
  ⟨ps02, ss02, ![-1, 1, 3],
    ![![0, 6, 4], ![1, 3, 6], ![0, 6, 4], ![3, 4, 1], ![4, 0, 3], ![0, 1, 3], ![6, 1, 0]]⟩

def classic_v0p : Pose :=
  ⟨ps12, ss12, ![-2, -6, -1],
    ![![0, 2, 5], ![1, 5, 3], ![2, 3, 0], ![3, 1, 2], ![0, 2, 3], ![5, 0, 1], ![0, 2, 3]]⟩

def classic_v0m : Pose :=
  ⟨ps12, ss12, ![-2, -1, -6],
    ![![0, 4, 1], ![1, 0, 3], ![2, 3, 4], ![3, 1, 2], ![4, 2, 0], ![0, 4, 1], ![0, 4, 1]]⟩

def classic_v3p : Pose :=
  ⟨ps12, ss12, ![-1, 1, 4],
    ![![0, 6, 4], ![1, 3, 6], ![0, 3, 4], ![3, 4, 1], ![4, 0, 3], ![0, 1, 3], ![6, 1, 0]]⟩

def classic_v3m : Pose :=
  ⟨ps12, ss12, ![-1, 4, 1],
    ![![0, 5, 6], ![0, 5, 3], ![2, 6, 3], ![3, 2, 5], ![0, 5, 2], ![5, 3, 0], ![6, 0, 2]]⟩

def classic_v0arc0 : Pose :=
  ⟨pr, sr, ![-6, 2, 3],
    ![![1, 5, 2], ![1, 5, 6], ![2, 6, 4], ![1, 5, 4], ![4, 2, 5], ![5, 4, 1], ![6, 1, 2]]⟩

def classic_v0arc1 : Pose :=
  ⟨pr2, sr2, ![-6, -1, -2],
    ![![0, 4, 5], ![1, 5, 2], ![2, 1, 4], ![0, 2, 1], ![4, 2, 0], ![5, 0, 1], ![0, 2, 1]]⟩

def classic_v0arc2 : Pose :=
  ⟨pr2, sr2, ![-2, -3, 6],
    ![![0, 6, 4], ![1, 3, 6], ![0, 6, 3], ![3, 4, 1], ![4, 0, 3], ![0, 3, 4], ![6, 1, 0]]⟩

def classic_v0arc3 : Pose :=
  ⟨pr, sr, ![-2, -6, -1],
    ![![0, 2, 5], ![1, 5, 3], ![2, 3, 0], ![3, 1, 2], ![0, 2, 3], ![5, 0, 1], ![0, 2, 3]]⟩

def classic_v3arc0 : Pose :=
  ⟨pr2, sr2, ![-4, -1, 1],
    ![![1, 5, 4], ![1, 5, 6], ![2, 6, 4], ![1, 5, 2], ![4, 2, 5], ![5, 4, 1], ![6, 1, 2]]⟩

def classic_v3arc1 : Pose :=
  ⟨pr, sr, ![-1, -6, -2],
    ![![0, 2, 5], ![1, 5, 3], ![2, 3, 0], ![3, 1, 2], ![0, 2, 3], ![5, 0, 1], ![0, 2, 3]]⟩

def classic_v3arc2 : Pose :=
  ⟨pr2, sr2, ![-2, 0, -1],
    ![![0, 4, 5], ![1, 5, 2], ![2, 1, 4], ![0, 2, 1], ![4, 2, 0], ![5, 0, 1], ![0, 2, 1]]⟩

theorem classic_v0_sector0 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (0) * b - (-1964000) * a)
    (h2 : 0 ≤ a * (-1495000) - b * (2990000)) : Opens {pts classic} (pts classic) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits classic classic_v0arc0 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good classic classic_v0arc0 0
    ![0, -1964000, -1964000] ![-1, -4, 1] ![0, 156000, 826000])
   (by decide +kernel : Good classic classic_v0arc0 0
    ![2990000, -1495000, -1495000] ![-1, -5, 1] ![0, 96000, 773000])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem classic_v0_sector1 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (1840000) * b - (-920000) * a)
    (h2 : 0 ≤ a * (1585000) - b * (0)) : Opens {pts classic} (pts classic) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits classic classic_v0arc1 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good classic classic_v0arc1 0
    ![1840000, -920000, -920000] ![-3, -1, 11] ![0, -2117000, -393000])
   (by decide +kernel : Good classic classic_v0arc1 0
    ![0, 1585000, 1585000] ![-5, 3, 16] ![0, -3133000, 665000])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem classic_v0_sector2 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (0) * b - (1964000) * a)
    (h2 : 0 ≤ a * (1495000) - b * (-2990000)) : Opens {pts classic} (pts classic) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits classic classic_v0arc2 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good classic classic_v0arc2 0
    ![0, 1964000, 1964000] ![-4, 1, -1] ![156000, 826000, 0])
   (by decide +kernel : Good classic classic_v0arc2 0
    ![-2990000, 1495000, 1495000] ![-5, 1, -1] ![96000, 773000, 0])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem classic_v0_sector3 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (-1840000) * b - (920000) * a)
    (h2 : 0 ≤ a * (-1585000) - b * (0)) : Opens {pts classic} (pts classic) (Pi.single 0 !₂[a, b, b]) :=
  have hP : Pose.Fits classic classic_v0arc3 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good classic classic_v0arc3 0
    ![-1840000, 920000, 920000] ![11, -3, -1] ![-393000, 0, -2117000])
   (by decide +kernel : Good classic classic_v0arc3 0
    ![0, -1585000, -1585000] ![16, -5, 3] ![665000, 0, -3133000])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem classic_v0_plane (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Opens {pts classic} (pts classic) (Pi.single 0 !₂[a, b, b]) := by
  rcases le_total 0 ((0) * b - (-1964000) * a) with h0 | h0 <;>
  rcases le_total 0 ((1840000) * b - (-920000) * a) with h1 | h1 <;>
  rcases le_total 0 ((0) * b - (1964000) * a) with h2 | h2 <;>
  rcases le_total 0 ((-1840000) * b - (920000) * a) with h3 | h3 <;>
  first
    | exact classic_v0_sector0 h (by linarith) (by linarith)
    | exact classic_v0_sector1 h (by linarith) (by linarith)
    | exact classic_v0_sector2 h (by linarith) (by linarith)
    | exact classic_v0_sector3 h (by linarith) (by linarith)

theorem classic_v0 : Movable (pts classic) 0 fun p => p ≠ pts classic 0 :=
  movable_of_opens (opens_of_mirror12 (by decide) (by norm_num)
    (by decide +kernel : Pose.Fits classic classic_v0p)
    (by decide +kernel : Good classic classic_v0p 0
    ![0, 371000, -371000] ![9, -3, 1] ![12000, 0, -1689000])
    (by decide +kernel : Pose.Fits classic classic_v0m)
    (by decide +kernel : Good classic classic_v0m 0
    ![0, -371000, 371000] ![-9, -1, 3] ![12000, -1689000, 0])
    classic_v0_plane)

theorem classic_v3_sector0 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (-756000) * b - (-252000) * a)
    (h2 : 0 ≤ a * (-1443000) - b * (481000)) : Opens {pts classic} (pts classic) (Pi.single 3 !₂[a, b, b]) :=
  have hP : Pose.Fits classic classic_v3arc0 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good classic classic_v3arc0 3
    ![-756000, -252000, -252000] ![-1, -2, -6] ![0, 396000, 37000])
   (by decide +kernel : Good classic classic_v3arc0 3
    ![481000, -1443000, -1443000] ![-1, -2, -6] ![0, 581000, -87000])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem classic_v3_sector1 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (758000) * b - (-2274000) * a)
    (h2 : 0 ≤ a * (1950000) - b * (650000)) : Opens {pts classic} (pts classic) (Pi.single 3 !₂[a, b, b]) :=
  have hP : Pose.Fits classic classic_v3arc1 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good classic classic_v3arc1 3
    ![758000, -2274000, -2274000] ![-1, 3, -11] ![-1524000, 0, -4000])
   (by decide +kernel : Good classic classic_v3arc1 3
    ![650000, 1950000, 1950000] ![-2, 7, -26] ![-4385000, 0, 279000])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem classic_v3_sector2 {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h1 : 0 ≤ (2634000) * b - (7902000) * a)
    (h2 : 0 ≤ a * (-2436000) - b * (-7308000)) : Opens {pts classic} (pts classic) (Pi.single 3 !₂[a, b, b]) :=
  have hP : Pose.Fits classic classic_v3arc2 := by decide +kernel
  opens_sector hP (self_family hP)
   (by decide +kernel : Good classic classic_v3arc2 3
    ![2634000, 7902000, 7902000] ![-1, -9, 11] ![0, -2580000, 147000])
   (by decide +kernel : Good classic classic_v3arc2 3
    ![-7308000, -2436000, -2436000] ![-1, -9, 11] ![0, -2597000, 148000])
    (by norm_num) h (by push_cast; linarith) (by push_cast; linarith)

theorem classic_v3_plane (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Opens {pts classic} (pts classic) (Pi.single 3 !₂[a, b, b]) := by
  rcases le_total 0 ((-756000) * b - (-252000) * a) with h0 | h0 <;>
  rcases le_total 0 ((758000) * b - (-2274000) * a) with h1 | h1 <;>
  rcases le_total 0 ((2634000) * b - (7902000) * a) with h2 | h2 <;>
  first
    | exact classic_v3_sector0 h (by linarith) (by linarith)
    | exact classic_v3_sector1 h (by linarith) (by linarith)
    | exact classic_v3_sector2 h (by linarith) (by linarith)

theorem classic_v3 : Movable (pts classic) 3 fun p => p ≠ pts classic 3 :=
  movable_of_opens (opens_of_mirror12 (by decide) (by norm_num)
    (by decide +kernel : Pose.Fits classic classic_v3p)
    (by decide +kernel : Good classic classic_v3p 3
    ![0, 689000, -689000] ![10, 3, 1] ![-250000, 1041000, 0])
    (by decide +kernel : Pose.Fits classic classic_v3m)
    (by decide +kernel : Good classic classic_v3m 3
    ![0, -689000, 689000] ![-10, -1, -3] ![-250000, 0, 1041000])
    classic_v3_plane)

theorem classic_v6 : Movable (pts classic) 6 fun p => ¬∃ c : ℝ, p = !₂[c, c, c] :=
  movable_apex (t := -514207) (by simp [pts, toR, classic]) (opens_apex (by norm_num)
    (by decide +kernel : Pose.Fits classic classic_v6a)
    (by decide +kernel : Good classic classic_v6a 6
    ![1304000, -1304000, 0] ![1, 2, 3] ![0, -839000, -117000])
    (by decide +kernel : Pose.Fits classic classic_v6b)
    (by decide +kernel : Good classic classic_v6b 6
    ![0, 1304000, -1304000] ![3, 1, 2] ![-117000, 0, -839000])
    (by decide +kernel : Pose.Fits classic classic_v6c)
    (by decide +kernel : Good classic classic_v6c 6
    ![-1304000, 0, 1304000] ![2, 3, 1] ![-839000, -117000, 0]))

/-- Move one vertex of the Septopert by less than `r`, the apex not along the axis: the solid is Rupert. -/
theorem one_vertex_septopert :
    ∃ r > 0, ∀ (i : Fin 7) (p : ℝ³), dist p (pts septopert i) < r → p ≠ pts septopert i →
      (i = 6 → ¬∃ c : ℝ, p = !₂[c, c, c]) →
      IsRupert (univ.image (Function.update (pts septopert) i p)) :=
  all_vertices (by decide) septopert_v0 septopert_v3 septopert_v6

/-- The same for Septopert Classic. -/
theorem one_vertex_classic :
    ∃ r > 0, ∀ (i : Fin 7) (p : ℝ³), dist p (pts classic i) < r → p ≠ pts classic i →
      (i = 6 → ¬∃ c : ℝ, p = !₂[c, c, c]) →
      IsRupert (univ.image (Function.update (pts classic) i p)) :=
  all_vertices (by decide) classic_v0 classic_v3 classic_v6

end SymReq

namespace MinimalityExtra

theorem septopertNeedsItsSymmetry : SeptopertNeedsItsSymmetry := by
  have e : SymReq.pts SymReq.septopert = ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4],
      !₂[-4, 3, -4], !₂[-4, -4, 3], !₂[7, 7, 7]] := by
    funext j; fin_cases j <;> simp [SymReq.pts, SymReq.toR, SymReq.septopert]
  have h := SymReq.one_vertex_septopert
  rw [e] at h
  exact h

theorem septopertClassicNeedsItsSymmetry : SeptopertClassicNeedsItsSymmetry := by
  have e : SymReq.pts SymReq.classic = ![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] := by
    funext j; fin_cases j <;> simp [SymReq.pts, SymReq.toR, SymReq.classic]
  have h := SymReq.one_vertex_classic
  rw [e] at h
  exact h

end MinimalityExtra
