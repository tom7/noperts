module

public import Minimality.Res236K

@[expose] public section

set_option autoImplicit false

/-!
# o38keys: three standalone `Gen.LexAny` closers from Astra A30

* `quad_normal_lexAny` : (12), view `Q = N_3`, tilt with `M.T = N.T = 1`, rims `016435` / `06435`.
* `n56_lexAny`         : (13), the nondiagonal `N5 ∩ N6` key, rim `0125`.
* `d024_lexAny`        : (14), the `024` key, rims `05264` / `0625`.

Only the facets that carry an edge of the chosen rim are used (the others need no sign).
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Kenobi
open Minimality.LexCell Minimality.B17 Minimality.H24K.SAT Minimality.Res236K Minimality.T24.ViewGen

namespace Minimality.O38Keys

variable {x : Fin 7 → ℝ³}

/-! ## helpers -/

theorem N_ne (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : F.N t ≠ 0 := by
  obtain ⟨j, i, hj, hi⟩ := s24_off t
  intro h
  have e := F.inner_sub t i j
  rw [h, inner_zero_left] at e
  have := F.zero t j hj
  have := F.neg t i hi
  linarith

/-- Any facet can be resolved lexicographically (up or down) at a view pair `(Z, T)`, with a third
vector `e` if `Z`, `T` are both tangent. -/
theorem facet_res (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (Z T : ℝ³) :
    ∃ e : ℝ³, FU F Z T e t ∨ FD F Z T e t := by
  rcases lt_trichotomy ⟪F.N t, Z⟫ 0 with h | h | h
  · exact ⟨0, Or.inr (lp_neg h)⟩
  · rcases lt_trichotomy ⟪F.N t, T⟫ 0 with h1 | h1 | h1
    · exact ⟨0, Or.inr (lp_tie (neg_eq_zero.2 h) (neg_pos.2 h1))⟩
    · refine ⟨F.N t, Or.inl (lp_tie2 h h1 ?_)⟩
      exact lt_of_le_of_ne real_inner_self_nonneg (fun h2 => N_ne F t (inner_self_eq_zero.1 h2.symm))
    · exact ⟨0, Or.inl (lp_tie h h1)⟩
  · exact ⟨0, Or.inl (lp_pos h)⟩

/-- A view with prescribed inner products with two vectors `M`, `N` (independent). -/
theorem exists_tilt2 (M N : ℝ³) (a b : ℝ) (hM : M ≠ 0) (hN : N - (⟪M, N⟫ / ⟪M, M⟫) • M ≠ 0) :
    ∃ T : ℝ³, ⟪M, T⟫ = a ∧ ⟪N, T⟫ = b := by
  set lam : ℝ := ⟪M, N⟫ / ⟪M, M⟫ with hlam
  set N' : ℝ³ := N - lam • M with hN'
  have hMM : 0 < ⟪M, M⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (fun h => hM (inner_self_eq_zero.1 h.symm))
  have hNN : 0 < ⟪N', N'⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (fun h => hN (inner_self_eq_zero.1 h.symm))
  have hMN' : ⟪M, N'⟫ = 0 := by
    rw [hN', inner_sub_right, real_inner_smul_right, hlam]; field_simp; ring
  have hN'M : ⟪N', M⟫ = 0 := by rw [real_inner_comm]; exact hMN'
  have hNeq : N = N' + lam • M := by rw [hN']; abel
  refine ⟨(a / ⟪M, M⟫) • M + ((b - lam * a) / ⟪N', N'⟫) • N', ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hMN']
    field_simp; ring
  · have h1 : ⟪N', (a / ⟪M, M⟫) • M + ((b - lam * a) / ⟪N', N'⟫) • N'⟫ = b - lam * a := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hN'M]
      field_simp; ring
    have h2 : ⟪M, (a / ⟪M, M⟫) • M + ((b - lam * a) / ⟪N', N'⟫) • N'⟫ = a := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hMN']
      field_simp; ring
    rw [hNeq, inner_add_left, real_inner_smul_left, h1, h2]; ring

/-! ## (12) the quad-normal closer -/

def qUp : ZMod 6 → Fin 7 := ![0, 1, 6, 4, 3, 5]
def qDn : ZMod 5 → Fin 7 := ![0, 6, 4, 3, 5]
theorem qUp_inj : Function.Injective qUp := by decide
theorem qDn_inj : Function.Injective qDn := by decide
theorem qUp_cyc : S0xCycUD s0x_S24 qUp {1, 3, 4} {0, 2, 5, 6, 8} := by decide +kernel
theorem qDn_cyc : S0xCycUD s0x_S24 qDn {3, 4} {1, 2, 6, 8} := by decide +kernel
example : pairsRU 6 [(1, 0), (1, 2), (2, 3), (3, 4), (5, 4), (0, 5)] = true := by decide
example : pairsRU 5 [(1, 0), (1, 2), (2, 3), (4, 3), (0, 4)] = true := by decide

/-- (12), general form.  A view `Z` with `z0 = z3 = z4 = z5`, `z1 < z6 < z4`, and a tilt `T` with
`z4, z5 < z3`, `z0 < z5`, and facet signs `n0,n2,n5,n6,n8 < 0 < n3,n4` (no condition on `n1`,
and none on `n7`) gives `Gen.LexAny F`. -/
theorem quad_lexAny (F : S0xFac 9 s0x_S24 x) (Z T : ℝ³)
    (hZ30 : ⟪x 3, Z⟫ = ⟪x 0, Z⟫) (hZ40 : ⟪x 4, Z⟫ = ⟪x 0, Z⟫) (hZ50 : ⟪x 5, Z⟫ = ⟪x 0, Z⟫)
    (hZ16 : ⟪x 1, Z⟫ < ⟪x 6, Z⟫) (hZ64 : ⟪x 6, Z⟫ < ⟪x 4, Z⟫)
    (hT43 : ⟪x 4, T⟫ < ⟪x 3, T⟫) (hT53 : ⟪x 5, T⟫ < ⟪x 3, T⟫) (hT05 : ⟪x 0, T⟫ < ⟪x 5, T⟫)
    (n0 : ⟪F.N 0, Z⟫ < 0) (n2 : ⟪F.N 2, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : ⟪F.N 6, Z⟫ < 0)
    (n8 : ⟪F.N 8, Z⟫ < 0) (n3 : 0 < ⟪F.N 3, Z⟫) (n4 : 0 < ⟪F.N 4, Z⟫) :
    Gen.LexAny F := by
  obtain ⟨e, h1⟩ := facet_res F 1 Z T
  have l43 : LL x Z T e 4 3 := ll_of_eq_lt (hZ40.trans hZ30.symm) hT43
  have l53 : LL x Z T e 5 3 := ll_of_eq_lt (hZ50.trans hZ30.symm) hT53
  have l05 : LL x Z T e 0 5 := ll_of_eq_lt hZ50.symm hT05
  have l64 : LL x Z T e 6 4 := ll_of_lt hZ64
  rcases h1 with h1 | h1
  · -- facet 1 up: rim 016435
    have l10 : LL x Z T e 1 0 := ll_of_lt (by linarith)
    have l16 : LL x Z T e 1 6 := ll_of_lt hZ16
    refine gen_closer F qUp (by norm_num) qUp_inj _ _ qUp_cyc Z T e ?_ ?_
      [(1, 0), (1, 2), (2, 3), (3, 4), (5, 4), (0, 5)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact h1
      · exact lp_pos n3
      · exact lp_pos n4
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact lp_neg n0
      · exact lp_neg n2
      · exact lp_neg n5
      · exact lp_neg n6
      · exact lp_neg n8
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact l10
      · exact l16
      · exact l64
      · exact l43
      · exact l53
      · exact l05
  · -- facet 1 down: rim 06435
    have l60 : LL x Z T e 6 0 := ll_of_lt (by linarith)
    refine gen_closer F qDn (by norm_num) qDn_inj _ _ qDn_cyc Z T e ?_ ?_
      [(1, 0), (1, 2), (2, 3), (4, 3), (0, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact lp_pos n3
      · exact lp_pos n4
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact h1
      · exact lp_neg n2
      · exact lp_neg n6
      · exact lp_neg n8
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact l60
      · exact l64
      · exact l43
      · exact l53
      · exact l05

/-- The tilt of (12): `M.T = N.T = 1` for `M = x4 - x0`, `N = x5 - x0`. -/
theorem quad_tilt_exists (F : S0xFac 9 s0x_S24 x) :
    ∃ T : ℝ³, ⟪x 4 - x 0, T⟫ = 1 ∧ ⟪x 5 - x 0, T⟫ = 1 := by
  have hM : x 4 - x 0 ≠ 0 := by
    intro h
    have e := F.inner_sub 2 4 0
    rw [h, inner_zero_right] at e
    have := F.zero 2 0 (by decide)
    have := F.neg 2 4 (by decide)
    linarith
  refine exists_tilt2 _ _ 1 1 hM ?_
  intro h
  have e := congrArg (fun v => ⟪F.N 4, v⟫) h
  simp only [inner_sub_right, real_inner_smul_right, inner_zero_right, F.inner_sub] at e
  have := F.zero 4 0 (by decide)
  have := F.zero 4 4 (by decide)
  have := F.neg 4 5 (by decide)
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide)] at e
  linarith

/-- (12), concrete: `Q = N_3` itself, with `x3 - x0 = s M + t N`, `s + t > 1`, `0 < V < 1` read as
`z1 < z6 < z0` at `N_3`.  Facet signs at `N_3`: `n0,n2,n5,n6,n8 < 0 < n4` (`n3 > 0` is automatic). -/
theorem quad_normal_lexAny (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hrel : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (h16 : ⟪x 1, F.N 3⟫ < ⟪x 6, F.N 3⟫) (h60 : ⟪x 6, F.N 3⟫ < ⟪x 0, F.N 3⟫)
    (n0 : ⟪F.N 0, F.N 3⟫ < 0) (n2 : ⟪F.N 2, F.N 3⟫ < 0) (n5 : ⟪F.N 5, F.N 3⟫ < 0)
    (n6 : ⟪F.N 6, F.N 3⟫ < 0) (n8 : ⟪F.N 8, F.N 3⟫ < 0) (n4 : 0 < ⟪F.N 4, F.N 3⟫) :
    Gen.LexAny F := by
  obtain ⟨T, hM, hN⟩ := quad_tilt_exists F
  have z : ∀ v : Fin 7, v ∈ s0x_S24 3 → ⟪x v, F.N 3⟫ = ⟪x 0, F.N 3⟫ := by
    intro v hv
    have h := F.inner_sub 3 v 0
    rw [F.zero 3 v hv, F.zero 3 0 (by decide), sub_self, inner_sub_right] at h
    have a := real_inner_comm (F.N 3) (x v)
    have b := real_inner_comm (F.N 3) (x 0)
    linarith
  have e3 : ⟪x 3 - x 0, T⟫ = s + t := by
    rw [hrel, inner_add_left, real_inner_smul_left, real_inner_smul_left, hM, hN]; ring
  have i4 : ⟪x 4 - x 0, T⟫ = ⟪x 4, T⟫ - ⟪x 0, T⟫ := inner_sub_left _ _ _
  have i5 : ⟪x 5 - x 0, T⟫ = ⟪x 5, T⟫ - ⟪x 0, T⟫ := inner_sub_left _ _ _
  have i3 : ⟪x 3 - x 0, T⟫ = ⟪x 3, T⟫ - ⟪x 0, T⟫ := inner_sub_left _ _ _
  have n3 : 0 < ⟪F.N 3, F.N 3⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (fun h => N_ne F 3 (inner_self_eq_zero.1 h.symm))
  refine quad_lexAny F (F.N 3) T (z 3 (by decide)) (z 4 (by decide)) (z 5 (by decide)) h16
    (by rw [z 4 (by decide)]; exact h60) ?_ ?_ ?_ n0 n2 n5 n6 n8 n3 n4
  · linarith
  · linarith
  · linarith

/-! ## (13) the nondiagonal `N5 ∩ N6` key -/

def rim0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem rim0125_inj : Function.Injective rim0125 := by decide
theorem rim0125_cyc : S0xCycUD s0x_S24 rim0125 {1, 3, 5, 6} {0, 2} := by decide +kernel
example : pairsRU 4 [(1, 0), (2, 1)] = true := by decide
example : pairsRU 4 [(0, 1), (2, 1), (3, 0)] = true := by decide
example : pairsRU 4 [(0, 1), (2, 1), (3, 2)] = true := by decide

/-- (13), general form.  `Z` with facets 5, 6 tangent, `n0, n2 < 0 < n1, n3`, `z2 < z1`, and
depth alternative `z0 > z1` or `z5 < max (z0, z2)`; tilt `T` with `n5, n6 > 0` and `z0 < z1`. -/
theorem n56_lexAny (F : S0xFac 9 s0x_S24 x) (Z T : ℝ³)
    (hz21 : ⟪x 2, Z⟫ < ⟪x 1, Z⟫) (hT01 : ⟪x 0, T⟫ < ⟪x 1, T⟫)
    (hdep : ⟪x 1, Z⟫ < ⟪x 0, Z⟫ ∨ ⟪x 5, Z⟫ < max ⟪x 0, Z⟫ ⟪x 2, Z⟫)
    (n0 : ⟪F.N 0, Z⟫ < 0) (n2 : ⟪F.N 2, Z⟫ < 0) (n1 : 0 < ⟪F.N 1, Z⟫) (n3 : 0 < ⟪F.N 3, Z⟫)
    (n5 : ⟪F.N 5, Z⟫ = 0) (n6 : ⟪F.N 6, Z⟫ = 0)
    (t5 : 0 < ⟪F.N 5, T⟫) (t6 : 0 < ⟪F.N 6, T⟫) : Gen.LexAny F := by
  have l21 : LL x Z T 0 2 1 := ll_of_lt hz21
  have hU : ∀ t ∈ ({1, 3, 5, 6} : Finset (Fin 9)), LexPos3 ⟪F.N t, Z⟫ ⟪F.N t, T⟫ ⟪F.N t, (0 : ℝ³)⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos n1
    · exact lp_pos n3
    · exact lp_tie n5 t5
    · exact lp_tie n6 t6
  have hD : ∀ t ∈ ({0, 2} : Finset (Fin 9)), LexPos3 (-⟪F.N t, Z⟫) (-⟪F.N t, T⟫) (-⟪F.N t, (0 : ℝ³)⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_neg n0
    · exact lp_neg n2
  by_cases h10 : ⟪x 1, Z⟫ < ⟪x 0, Z⟫
  · refine gen_closer F rim0125 (by norm_num) rim0125_inj _ _ rim0125_cyc Z T 0 hU hD
      [(1, 0), (2, 1)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ll_of_lt h10
    · exact l21
  · have h01 : ⟪x 0, Z⟫ ≤ ⟪x 1, Z⟫ := not_lt.1 h10
    have l01 : LL x Z T 0 0 1 := ll_of_le_tie h01 hT01
    have h5 : ⟪x 5, Z⟫ < ⟪x 0, Z⟫ ∨ ⟪x 5, Z⟫ < ⟪x 2, Z⟫ := by
      rcases hdep with h | h
      · exact absurd h h10
      · exact lt_max_iff.1 h
    rcases h5 with h5 | h5
    · refine gen_closer F rim0125 (by norm_num) rim0125_inj _ _ rim0125_cyc Z T 0 hU hD
        [(0, 1), (2, 1), (3, 0)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact l01
      · exact l21
      · exact ll_of_lt h5
    · refine gen_closer F rim0125 (by norm_num) rim0125_inj _ _ rim0125_cyc Z T 0 hU hD
        [(0, 1), (2, 1), (3, 2)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact l01
      · exact l21
      · exact ll_of_lt h5

/-- The tilt `-A + hB` of (13), `A = x0 - x1`, `B = x2 - x1`: it makes facets 5, 6 up and `z0 < z1`
(given `A . B <= 0`, i.e. `i >= 0`). -/
theorem n56_tilt_exists (F : S0xFac 9 s0x_S24 x) (hAB : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) :
    ∃ T : ℝ³, 0 < ⟪F.N 5, T⟫ ∧ 0 < ⟪F.N 6, T⟫ ∧ ⟪x 0, T⟫ < ⟪x 1, T⟫ := by
  have a5 := F.neg 5 0 (by decide)
  have b6 := F.neg 6 1 (by decide)
  have a6 := F.neg 6 0 (by decide)
  have z51 := F.zero 5 1 (by decide)
  have z52 := F.zero 5 2 (by decide)
  have z62 := F.zero 6 2 (by decide)
  have hA : x 0 - x 1 ≠ 0 := by
    intro h
    have e := F.inner_sub 5 0 1
    rw [h, inner_zero_right] at e
    linarith
  have hAA : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (fun h => hA (inner_self_eq_zero.1 h.symm))
  set h : ℝ := max 0 ((F.f 6 (x 0) - F.f 6 (x 1)) / (-F.f 6 (x 1))) + 1 with hh
  have hh0 : 0 < h := by have := le_max_left 0 ((F.f 6 (x 0) - F.f 6 (x 1)) / (-F.f 6 (x 1))); linarith
  have hhg : (F.f 6 (x 0) - F.f 6 (x 1)) / (-F.f 6 (x 1)) < h := by
    have := le_max_right 0 ((F.f 6 (x 0) - F.f 6 (x 1)) / (-F.f 6 (x 1))); linarith
  have hhg' : F.f 6 (x 0) - F.f 6 (x 1) < h * (-F.f 6 (x 1)) := by
    rw [div_lt_iff₀ (by linarith)] at hhg; exact hhg
  refine ⟨-(x 0 - x 1) + h • (x 2 - x 1), ?_, ?_, ?_⟩
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
    rw [z51, z52]; linarith
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
    rw [z62]; linarith
  · have e : ⟪x 0, -(x 0 - x 1) + h • (x 2 - x 1)⟫ - ⟪x 1, -(x 0 - x 1) + h • (x 2 - x 1)⟫ =
        ⟪x 0 - x 1, -(x 0 - x 1) + h • (x 2 - x 1)⟫ := by rw [inner_sub_left]
    have e2 : ⟪x 0 - x 1, -(x 0 - x 1) + h • (x 2 - x 1)⟫ < 0 := by
      rw [inner_add_right, inner_neg_right, real_inner_smul_right]
      nlinarith [mul_nonneg hh0.le (neg_nonneg.2 hAB)]
    linarith

/-! ## (14) the 024 key -/

def rim0625 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
def rim05264 : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
theorem rim0625_inj : Function.Injective rim0625 := by decide
theorem rim05264_inj : Function.Injective rim05264 := by decide
theorem rim0625_cyc : S0xCycUD s0x_S24 rim0625 {3, 4, 6, 7} {1, 2, 5} := by decide +kernel
theorem rim05264_cyc : S0xCycUD s0x_S24 rim05264 {3, 6, 7, 8} {2, 4, 5} := by decide +kernel
example : pairsRU 4 [(1, 2), (2, 3)] = true := by decide
example : pairsRU 5 [(3, 4), (4, 0), (0, 1)] = true := by decide

/-- (14), general form.  `Z` with `z0 = z2 = z4`, `z6 < z0 < z5`; tilt `T` with `z4 < z0`;
facets `n1,n2,n5 < 0 < n3,n6,n7,n8` (no condition on `n4`, `n0`). -/
theorem d024_lexAny (F : S0xFac 9 s0x_S24 x) (Z T : ℝ³)
    (hZ20 : ⟪x 2, Z⟫ = ⟪x 0, Z⟫) (hZ40 : ⟪x 4, Z⟫ = ⟪x 0, Z⟫)
    (hZ60 : ⟪x 6, Z⟫ < ⟪x 0, Z⟫) (hZ05 : ⟪x 0, Z⟫ < ⟪x 5, Z⟫) (hT40 : ⟪x 4, T⟫ < ⟪x 0, T⟫)
    (n1 : ⟪F.N 1, Z⟫ < 0) (n2 : ⟪F.N 2, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0)
    (n3 : 0 < ⟪F.N 3, Z⟫) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n8 : 0 < ⟪F.N 8, Z⟫) :
    Gen.LexAny F := by
  obtain ⟨e, h4⟩ := facet_res F 4 Z T
  have l62 : LL x Z T e 6 2 := ll_of_lt (by linarith)
  have l25 : LL x Z T e 2 5 := ll_of_lt (by linarith)
  rcases h4 with h4 | h4
  · refine gen_closer F rim0625 (by norm_num) rim0625_inj _ _ rim0625_cyc Z T e ?_ ?_
      [(1, 2), (2, 3)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact lp_pos n3
      · exact h4
      · exact lp_pos n6
      · exact lp_pos n7
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact lp_neg n1
      · exact lp_neg n2
      · exact lp_neg n5
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact l62
      · exact l25
  · have l64 : LL x Z T e 6 4 := ll_of_lt (by linarith)
    have l40 : LL x Z T e 4 0 := ll_of_eq_lt hZ40 hT40
    have l05 : LL x Z T e 0 5 := ll_of_lt hZ05
    refine gen_closer F rim05264 (by norm_num) rim05264_inj _ _ rim05264_cyc Z T e ?_ ?_
      [(3, 4), (4, 0), (0, 1)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact lp_pos n3
      · exact lp_pos n6
      · exact lp_pos n7
      · exact lp_pos n8
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact lp_neg n2
      · exact h4
      · exact lp_neg n5
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact l64
      · exact l40
      · exact l05

/-- The tilt of (14): `x0 - x4` has `z4 < z0`. -/
theorem d024_tilt_exists (F : S0xFac 9 s0x_S24 x) : ∃ T : ℝ³, ⟪x 4, T⟫ < ⟪x 0, T⟫ := by
  have hM : x 4 - x 0 ≠ 0 := by
    intro h
    have e := F.inner_sub 2 4 0
    rw [h, inner_zero_right] at e
    have := F.zero 2 0 (by decide)
    have := F.neg 2 4 (by decide)
    linarith
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (fun h => hM (inner_self_eq_zero.1 h.symm))
  refine ⟨x 0 - x 4, ?_⟩
  have : ⟪x 4 - x 0, x 0 - x 4⟫ = -⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [← neg_sub (x 4) (x 0), inner_neg_right]
  rw [inner_sub_left] at this
  linarith

/-- The view `D024 = G^{-1}(1, 1, h)`, `h = (1 - a - b)/c`, `x4 - x1 = a A + b B + c C`:
`z0 = z2 = z4` and `z6 < z0` iff `a + b + c > 1` (with `c > 0`). -/
theorem d024_view_exists (F : S0xFac 9 s0x_S24 x) (hsum : 1 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4) :
    ∃ Z : ℝ³, ⟪x 2, Z⟫ = ⟪x 0, Z⟫ ∧ ⟪x 4, Z⟫ = ⟪x 0, Z⟫ ∧ ⟪x 6, Z⟫ < ⟪x 0, Z⟫ := by
  have Tt := M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  obtain ⟨Z, hZa, hZb, hZc⟩ := exists_view (det3_e026_ne F) 1 1 ((1 - oblX0 x 4 - oblX2 x 4) / oblX6 x 4)
  have r4 := hrep' F 4
  have i4 : ⟪x 4 - x 1, Z⟫ = oblX0 x 4 * ⟪x 0 - x 1, Z⟫ + oblX2 x 4 * ⟪x 2 - x 1, Z⟫ +
      oblX6 x 4 * ⟪x 6 - x 1, Z⟫ := by
    rw [r4]; simp only [capView, inner_add_left, real_inner_smul_left]
  rw [hZa, hZb, hZc] at i4
  have s : ∀ (j : Fin 7), ⟪x j, Z⟫ = ⟪x j - x 1, Z⟫ + ⟪x 1, Z⟫ := fun j => by
    rw [inner_sub_left]; ring
  have hh : (1 - oblX0 x 4 - oblX2 x 4) / oblX6 x 4 < 1 := by
    rw [div_lt_one hc]; linarith
  refine ⟨Z, ?_, ?_, ?_⟩
  · rw [s 2, s 0, hZa, hZb]
  · rw [s 4, s 0, hZa, i4]; field_simp; ring
  · rw [s 6, s 0, hZa, hZc]; linarith

end Minimality.O38Keys
