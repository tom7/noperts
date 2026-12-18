module

public import Minimality.A100
public import Minimality.A20OrbitMirror

@[expose] public section

set_option autoImplicit false

/-!
# LeafB: skeleton of the leaf-b emptiness proof (`A100.LeafBRestP1T4`) as named Parts

Astra A121 .. A132.  Frame (x1 at the origin): `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`;
`x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)` in the basis `A, B, C`
(`p = oblX0 x 3`, `q = oblX2 x 3 = Yf x 3 1`, `r = oblX6 x 3 = Yf x 3 2`, `a = oblX0 x 4`, `b = oblX2 x 4`,
`c = oblX6 x 4`, `d = oblX0 x 5`, `e = oblX2 x 5`, `f = oblX6 x 5`); `w = omega3 x = (q + r - 1)/p`.
Gram `Gm x` of `(A, B, C)`: `g = Gm 0 0`, `X = Gm 1 1`, `Y = Gm 2 2`, `i = -Gm 0 1`, `j = -Gm 0 2`, `k = -Gm 1 2`.
`α = 1 - a`, `β = 1 - d`, `W = α f - β c` (`WW`), `Δ = c e - b f`.
Quad normal covector `n3 = (1, U, V)` (`Uq`, `Vq`); `W = -Δ U`, `W(mirror) = -Δ V`, `Δ > 0` (A121 1b).
`M = x4 - x0`, `N = x5 - x0`, `S = x2 - x0`, `E5 = x5 - x2`, `T0 = x5 - x3`; `R = A81.Rst x = N + η S`,
`zv = (xv - x1).R` (`zR x v`).  Endpoint rows: `H5 = N.T0`, `H6 = E5.T0`, `B2 = E - LB = B.T0`.

Case division (A121 1b, A124 1c): `W > 0` in the given frame, or in the `pi24` frame, or `U, V >= 0`.
`W > 0` frame (frame-generic context `PW`): Parts 0, 2-10.  `U, V >= 0`: Part 11.
OPEN: `Part10_SysIIipos` (System II with `i > 0`) and `Part11_UV` (the `U, V >= 0` branch).
-/

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close Minimality.T24.Corner

variable {x : Fin 7 → ℝ³}

/-! ### scalar names -/

/-- Astra's `W = α f - β c` (the second conjunct of `A100.RecipOK`). -/
noncomputable def WW (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4

/-- Astra's `U`: `n3 = (1, U, V)`, i.e. `U = <N3, B> / <N3, A>` (`<N3, A> > 0`). -/
noncomputable def Uq (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 3, x 2 - x 1⟫ / ⟪F.N 3, x 0 - x 1⟫

/-- Astra's `V = <N3, C> / <N3, A>`. -/
noncomputable def Vq (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 3, x 6 - x 1⟫ / ⟪F.N 3, x 0 - x 1⟫

/-- reciprocal depth `zv(R) = (xv - x1).Rst`. -/
noncomputable def zR (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 1, A81.Rst x⟫

/-- `H5 = N.T0 = (x5 - x0).(x5 - x3)` (A128 (15)). -/
noncomputable def H5 (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 0, x 5 - x 3⟫
/-- `H6 = E5.T0 = (x5 - x2).(x5 - x3)` (A128 (15)). -/
noncomputable def H6 (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 2, x 5 - x 3⟫
/-- `B2 = E - LB = B.T0 = (x2 - x1).(x5 - x3)` (A128 (15): `E > LB`). -/
noncomputable def B2 (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 5 - x 3⟫

/-- The three endpoint rows (15) of A128. -/
def EndRows (x : Fin 7 → ℝ³) : Prop := 0 < B2 x ∧ H5 x ≤ 0 ∧ H6 x ≤ 0

/-- Astra's System I (A128 (38)): `z6 <= 0`, `z5 <= 0`, `e + f < d w`. -/
def SysI (x : Fin 7 → ℝ³) : Prop :=
  zR x 6 ≤ 0 ∧ zR x 5 ≤ 0 ∧ oblX2 x 5 + oblX6 x 5 < oblX0 x 5 * omega3 x

/-- Astra's System II (A128 (38)): `J8 > 0`, `z6 > 0`, `z4 <= z6`. -/
def SysII (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < A59.J8 F ∧ 0 < zR x 6 ∧ zR x 4 ≤ zR x 6

/-! ### the frame-generic positive-W context -/

/-- The leaf hypotheses Astra uses on the `W > 0` branch (A124 1b), stated in one frame so that they
transport to the `pi24` frame (`pw_mirror`).  `J6 >= 0` is `j6`; `¬OrientA` is automatic for `W > 0`
(its guard is `-W > 0`, A128 1e); `Residue236 F` is kept (`res`; Astra's end rows and crossings use it) and
transports to the mirror by `A20Mirror.residue236_iff_pi24`. -/
structure PW (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  cr : CoreRestDomain x F s t
  q1 : Yf x 3 1 ≤ 1
  r1 : Yf x 3 2 ≤ 1
  res : U36g.Residue236 F
  p4 : Res236K.P4 x ≤ 0
  p5 : Res236K.P5 x ≤ 0
  j8 : 0 ≤ A59.J8 F
  j6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫
  s1 : s < 1
  t1 : t < 1
  oB : ¬ EdgeOrbitMirror.OrientB x t
  pm : oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5)
  p1 : oblX0 x 3 < 1
  tau : A65.tau x ≤ 0
  W : 0 < WW x

/-! ### the Parts -/

/-- **Part 1 (proved by hand, A121 1b / A124 1c).** `W = -ΔU`, `W(mirror) = -ΔV` with `Δ > 0`:
if `W <= 0` in both frames then `U, V >= 0`. -/
def Part1_Division : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    WW x ≤ 0 → WW (x ∘ Sym.pi24) ≤ 0 → 0 ≤ Uq F ∧ 0 ≤ Vq F

/-- **Part 0 (proved by hand, A124 1c / A128 1c (12)).** `η > 0` (`η (c - r) = (1 - s) W`, `c > r` from
`Z > 0`, also on `J8 = 0` where `Z = (1 - r)/p`, `r < 1` by (9)); cf. the `hη` step of `A86.recipSplitWJ`. -/
def Part0_Eta : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → 0 < A81.etaS x

/-- **Part 2 (proved by hand, A122 / A124 1d, repaired in A128 2b-2c).** The upper comparison
`N.N > M.N` (`N = x5 - x0`, `M = x4 - x0`); with `η > 0`, `K5 = H5 + P5 <= 0` and `H6 <= 0` it gives the
third conjunct of `RecipOK` by `third_conj` (A129L, Astra (17)). -/
def Part2_Upper : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → EndRows x →
    ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫

/-- **Part 3 (proved by hand, A124 / A128 2a (18)).** `j > k ⟹ J8 > 0`. -/
def Part3_JK : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t →
    Gm x 0 2 < Gm x 1 2 → 0 < A59.J8 F

/-- **Part 4 (proved by hand, A128 1d, A127 2a, A131 3).** Endpoint rows (15): `E > LB`, `H5, H6 <= 0`,
from `¬LexAny` (rims `rm0125_cyc` / `rm06125_cyc` at `T0`) and the failed A61 crossing split (11). -/
def Part4_EndRows : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → EndRows x

/-- **Part 5 (proved by hand, A128 3b).** `z6 <= 0 < z5` is closed (splits on rims 125346 / 12536 at `R`,
`(30)` when `z4 > 0`); `0 < J8 → z4 <= 0` is what `¬RecipOK` leaves there (given Part 2). -/
def Part5_SplitZ6Z5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → EndRows x →
    (0 < A59.J8 F → zR x 4 ≤ 0) → zR x 6 ≤ 0 → 0 < zR x 5 → False

/-- **Part 6 (proved by hand, A128 3c).** `J8 = 0`, `z6 > 0` is closed (A127 comparison; `j <= k` from (18)). -/
def Part6_J8Zero : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → EndRows x →
    A59.J8 F = 0 → Gm x 1 2 ≤ Gm x 0 2 → 0 < zR x 6 → False

/-- **Part 7 (proved by hand, A128 3d).** `e + f >= d w ⟹ z5(R) > 0`. -/
def Part7_Z5PosQ : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t →
    oblX0 x 5 * omega3 x ≤ oblX2 x 5 + oblX6 x 5 → 0 < zR x 5

/-- **Part 8 (proved by hand, A129 sec. 2: System I is empty).** `e + f < d w ⟹ (x5 - x1).(B - A) > 0`
(2a-2c) and then `z5(R) > 0` (2d); inputs caps, 236 foot, A20, `P5 <= 0`, `H6 <= 0`. -/
def Part8_SysI : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → H6 x ≤ 0 →
    oblX2 x 5 + oblX6 x 5 < oblX0 x 5 * omega3 x → 0 < zR x 5

/-- **Part 9 (proved by hand, A130 sec. 3a).** System II is empty on `i = 0` (both `¬OrientB` alternatives). -/
def Part9_SysIIi0 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → EndRows x →
    0 < ⟪x 5 - x 4, A81.Rst x⟫ → SysII F → Gm x 0 1 = 0 → False

/-- **Part 10 (OPEN, A131 candidate, A132 split 04625/25/6 + `BoxApplies` near the limit).**
System II with `i > 0` is empty. -/
def Part10_SysIIipos : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → EndRows x →
    0 < ⟪x 5 - x 4, A81.Rst x⟫ → SysII F → Gm x 0 1 ≠ 0 → False

/-- **Part 11 (OPEN, A124 3b, A125, A127).** The `U, V >= 0` branch (`W <= 0` in both frames, so
`RecipOK` fails in both frames automatically) is empty: no quad letter (A125), stratum (17) without LC/Sig36. -/
def Part11_UV : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), A100.LeafHyp x F s t →
    WW x ≤ 0 → WW (x ∘ Sym.pi24) ≤ 0 → 0 ≤ Uq F → 0 ≤ Vq F →
    ¬ A100.Sig36 F → ¬ A100.Sig36 (Sym.sym24 F) → False

/-- All Parts. -/
def Parts : Prop :=
  Part0_Eta ∧ Part1_Division ∧ Part2_Upper ∧ Part3_JK ∧ Part4_EndRows ∧ Part5_SplitZ6Z5 ∧ Part6_J8Zero ∧
    Part7_Z5PosQ ∧ Part8_SysI ∧ Part9_SysIIi0 ∧ Part10_SysIIipos ∧ Part11_UV

/-! ### mirror transport of the context -/

theorem tau_pi24 (x : Fin 7 → ℝ³) : A65.tau (x ∘ Sym.pi24) = A65.tau x := by
  have h1 : A65.nu (x ∘ Sym.pi24) = A65.rho x := by
    simp only [A65.nu, A65.rho, Function.comp_apply, Sym.pi24_5, Sym.pi24_0, Sym.pi24_2, Sym.pi24_6]
    rw [← inner_neg_right, neg_sub]
  have h2 : A65.rho (x ∘ Sym.pi24) = A65.nu x := by
    simp only [A65.nu, A65.rho, Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_6, Sym.pi24_4]
    rw [← inner_neg_right, neg_sub]
  unfold A65.tau
  rw [h1, h2, Sym.oblX0_comp_pi24, Sym.oblX0_comp_pi24, Sym.pi24_4, Sym.pi24_5]
  ring

theorem VVm_pi24 (x : Fin 7 → ℝ³) : EdgeOrbitMirror.VVm (x ∘ Sym.pi24) = EdgeOrbit.VV x := by
  unfold EdgeOrbitMirror.VVm EdgeOrbit.VV
  simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_4, Sym.pi24_5]

theorem orientA_of_mirror {s : ℝ} (h : EdgeOrbitMirror.OrientB (x ∘ Sym.pi24) s) :
    EdgeOrbitMirror.OrientA x s := by
  unfold EdgeOrbitMirror.OrientB at h
  rw [VVm_pi24] at h
  simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5,
    Sym.pi24_6, Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24] at h
  exact h

theorem j6_sym_of_j8 (F : S0xFac 9 s0x_S24 x) (h : 0 ≤ A59.J8 F) :
    0 ≤ ⟪(Sym.sym24 F).N 6, (x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 1⟫ := by
  have hd : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  unfold A59.J8 at h
  have e : ⟪(Sym.sym24 F).N 6, (x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 1⟫ = ⟪F.N 8, x 2 - x 1⟫ := by
    simp only [Sym.sym24_N, Function.comp_apply, Sym.pi24_6, Sym.pi24_1, Sym.sig24_6]
  rw [e]
  exact (div_nonneg_iff.1 h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.2 hd))

theorem pw_of_leaf {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A100.LeafHyp x F s t) (hW : 0 < WW x) :
    PW x F s t := by
  obtain ⟨hCR, hq, hr, hRes, hP4, hP5, hJ, hJ', hs1, ht1, -, hB, hm, hp, hτ⟩ := h
  exact ⟨hCR, hq, hr, hRes, hP4, hP5, hJ, A95.j6_of_j8mirror F hJ', hs1, ht1, hB, hm, hp, hτ, hW⟩

theorem pw_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A100.LeafHyp x F s t)
    (hW : 0 < WW (x ∘ Sym.pi24)) : PW (x ∘ Sym.pi24) (Sym.sym24 F) t s := by
  obtain ⟨hCR, hq, hr, hRes, hP4, hP5, hJ, hJ', hs1, ht1, hA, -, hm, hp, hτ⟩ := h
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have o3 : oblX0 (x ∘ Sym.pi24) 3 = oblX0 x 3 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_3]
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_4]
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_5]
  refine ⟨hCR', by rw [y31]; exact hr, by rw [y32]; exact hq, (A20Mirror.residue236_iff_pi24 F).2 hRes, ?_, ?_, hJ', j6_sym_of_j8 F hJ, ht1, hs1,
    fun hO => hA (orientA_of_mirror hO), by rw [o3, o4, o5, max_comm]; exact hm, by rw [o3]; exact hp,
    by rw [tau_pi24]; exact hτ, hW⟩
  · show Res236K.P4 (x ∘ Sym.pi24) ≤ 0
    have : Res236K.P4 (x ∘ Sym.pi24) = Res236K.P5 x := by
      simp only [Res236K.P4, Res236K.P5, Function.comp_apply, Sym.pi24_4, Sym.pi24_0, Sym.pi24_3,
        Sym.pi24_6]
    rw [this]; exact hP5
  · have : Res236K.P5 (x ∘ Sym.pi24) = Res236K.P4 x := by
      simp only [Res236K.P4, Res236K.P5, Function.comp_apply, Sym.pi24_5, Sym.pi24_0, Sym.pi24_3,
        Sym.pi24_2]
    rw [this]; exact hP4

/-! ### wiring -/

/-- Copy of `A129L.third_conj` (Astra (17)); land one of the two. -/
theorem third_conj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x0 x2 x3 x4 x5 : V)
    (s t η : ℝ) (hL : x3 - x0 = s • (x4 - x0) + t • (x5 - x0))
    (hs : 0 < s) (hst : 1 < s + t) (hη : 0 < η)
    (hNP : ⟪x4 - x0, x5 - x0⟫ < ⟪x5 - x0, x5 - x0⟫)
    (hD0 : ⟪x5 - x0, x5 - x0⟫ ≤ ⟪x2 - x0, x5 - x0⟫)
    (hH6 : ⟪x5 - x2, x5 - x3⟫ ≤ 0) :
    0 < ⟪x5 - x4, (x5 - x0) + η • (x2 - x0)⟫ := by
  set M := x4 - x0 with hM
  set N := x5 - x0 with hN
  set S := x2 - x0 with hS
  have h53 : x5 - x3 = (1 - t) • N - s • M := by
    have : x5 - x3 = N - (x3 - x0) := by rw [hN]; abel
    rw [this, hL]; module
  have h52 : x5 - x2 = N - S := by rw [hN, hS]; abel
  have h54 : x5 - x4 = N - M := by rw [hN, hM]; abel
  rw [h53, h52] at hH6
  rw [h54]
  simp only [inner_sub_left, inner_sub_right, inner_add_right,
    inner_smul_right] at hH6 ⊢
  have c1 : ⟪M, N⟫ = ⟪N, M⟫ := real_inner_comm _ _
  have c2 : ⟪S, N⟫ = ⟪N, S⟫ := real_inner_comm _ _
  have c3 : ⟪S, M⟫ = ⟪M, S⟫ := real_inner_comm _ _
  have key : 0 < s * (⟪S, N⟫ - ⟪S, M⟫) := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 hD0), mul_pos hs (sub_pos.2 hNP)]
  have hDB : 0 < ⟪S, N⟫ - ⟪S, M⟫ := (pos_iff_pos_of_mul_pos key).1 hs
  have : 0 < ⟪N, N⟫ - ⟪M, N⟫ + η * (⟪S, N⟫ - ⟪S, M⟫) := by
    have := mul_pos hη hDB; linarith
  rw [← c2, ← c3]; linarith [this]

/-- `N.N - S.N = K5 = H5 + P5`. -/
theorem K5_eq (x : Fin 7 → ℝ³) :
    ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 2 - x 0, x 5 - x 0⟫ = H5 x + Res236K.P5 x := by
  unfold H5 Res236K.P5
  rw [real_inner_comm (x 5 - x 0) (x 2 - x 0), ← inner_sub_right, ← inner_add_right]
  congr 1
  abel

/-- RecipOK conjunct 3 from Parts 0, 2, 4. -/
theorem upper_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) (hE : EndRows x)
    (hη : 0 < A81.etaS x) (hNP : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫) :
    0 < ⟪x 5 - x 4, A81.Rst x⟫ := by
  have hst := B17.hst_of_fac F h.cr.2.2.2.2.2.2.1 h.cr.2.2.2.2.1 h.cr.2.2.2.2.2.1
  have hD0 : ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := by
    have := K5_eq x; linarith [hE.2.1, h.p5]
  exact third_conj (x 0) (x 2) (x 3) (x 4) (x 5) s t _ h.cr.2.2.2.2.2.2.1 h.cr.2.2.2.2.1 hst hη hNP hD0
    hE.2.2

theorem inner_x46 (x : Fin 7 → ℝ³) : ⟪x 4 - x 6, A81.Rst x⟫ = zR x 4 - zR x 6 := by
  unfold zR
  rw [← inner_sub_left]
  congr 1
  abel

/-- The `W > 0` frame is closed by Parts 2-10 (with `¬RecipOK` in that frame). -/
theorem posW_closed (hP : Parts) {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t)
    (hR : ¬ A100.RecipOK F) : False := by
  obtain ⟨P0, -, P2, P3, P4, P5, P6, P7, P8, P9, P10, -⟩ := hP
  have hE := P4 x F s t h
  have hup := upper_of h hE (P0 x F s t h) (P2 x F s t h hE)
  have hz5 : 0 < zR x 5 := by
    rcases le_or_gt (oblX0 x 5 * omega3 x) (oblX2 x 5 + oblX6 x 5) with hQ | hQ
    · exact P7 x F s t h hQ
    · exact P8 x F s t h hE.2.2 hQ
  -- `¬RecipOK` in this frame, conjuncts 2 and 3 known
  have hRec : ∀ _ : 0 < A59.J8 F, 0 < zR x 4 → zR x 6 < zR x 4 → False := by
    intro hJ h4 h46
    refine hR ⟨hJ, h.W, hup, h4, ?_⟩
    rw [inner_x46]; linarith
  rcases le_or_gt (zR x 6) 0 with h6 | h6
  · refine P5 x F s t h hE (fun hJ => ?_) h6 hz5
    by_contra h4
    exact hRec hJ (lt_of_not_ge h4) (by linarith [lt_of_not_ge h4])
  · rcases h.j8.lt_or_eq with hJ | hJ
    · rcases le_or_gt (zR x 4) (zR x 6) with h46 | h46
      · have hII : SysII F := ⟨hJ, h6, h46⟩
        by_cases hi : Gm x 0 1 = 0
        · exact P9 x F s t h hE hup hII hi
        · exact P10 x F s t h hE hup hII hi
      · exact hRec hJ (by linarith) h46
    · have hjk : Gm x 1 2 ≤ Gm x 0 2 := by
        by_contra hc
        have := P3 x F s t h (lt_of_not_ge hc)
        linarith
      exact P6 x F s t h hE hJ.symm hjk h6

/-- **Leaf b from the Parts.** -/
theorem leafB_of_parts (hP : Parts) : A100.LeafBRestP1T4 := by
  intro x F s t hL hS hS' hR hR'
  rcases lt_or_ge 0 (WW x) with hW | hW
  · exact posW_closed hP (pw_of_leaf hL hW) hR
  rcases lt_or_ge 0 (WW (x ∘ Sym.pi24)) with hW' | hW'
  · exact posW_closed hP (pw_mirror hL hW') hR'
  obtain ⟨hU, hV⟩ := hP.2.1 x F s t hL.1 hW hW'
  exact hP.2.2.2.2.2.2.2.2.2.2.2 x F s t hL hW hW' hU hV hS hS'

end Minimality.LeafB
