module

public import Minimality.SeamRoute9
public import Minimality.FaceTieBridge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam358

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337

/-! ### 1. The tie `⟪N 5, x 3 - x 5⟫ = 0`: facet 5 edge-on, tilted up; facets 3, 6 edge-on, tilted down -/

/-- Edge-on data at `u = x 3 - x 5` when facet 5 is edge-on: `N3.u = N6.u = 0` (edge 35 lies on facets 3, 6)
and the tilt `d0 = x 1 - x 3` has `N5.d0 > 0` (1 in facet 5, 3 not), `N3.d0 < 0`, `N6.d0 < 0`
(3 in facets 3, 6; 1 in neither). -/
theorem tie53_data {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, x 3 - x 5⟫ = 0 ∧ ⟪F.N 6, x 3 - x 5⟫ = 0 ∧
    ∃ d₀ : ℝ³, (∀ t ∈ ({5} : Finset (Fin 9)), 0 < ⟪F.N t, d₀⟫) ∧
      ∀ t ∈ ({3, 6} : Finset (Fin 9)), ⟪F.N t, d₀⟫ < 0 := by
  refine ⟨?_, ?_, x 1 - x 3, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  · rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact face_up_of_mem F (by decide) (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)

/-- **Tie case of view 53** (`N5 . (x3 - x5) = 0`, i.e. `p = d`): same remaining hypotheses as
`isRupert_seam53b`.  Facet 5 is edge-on at `u = x3 - x5`; `FaceTieBridge.isRupert_edgeOn_closedTie`
with `Zu = {5}`, `Zd = {3, 6}`, the tilt `d0 = x1 - x3`. -/
theorem isRupert_seam53_tie {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : ⟪F.N 5, x 3 - x 5⟫ = 0)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (d0 : det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0)
    (d1 : 0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5))
    (d2 : 0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f23 : 0 < ⟪x 3 - x 2, x 3 - x 5⟫)
    (f24 : 0 < ⟪x 4 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨z3, z6, hOne⟩ := tie53_data F
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F (EdgeViewLink.inj_of_fac24 F) (u := x 3 - x 5)
    {5} {3, 6} ?_ ?_ hOne {I53, I6k} ((Set.finite_singleton _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_singleton] at ht; subst ht; exact fF
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact z3
    · exact z6
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact cyc53
    · exact cyc6
  · intro I hI t ht
    have hU : ∀ t ∈ ({5, 7, 8} : Finset (Fin 9)), t ∈ ({5} : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 3 - x 5⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    have hD : ∀ t ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)),
        t ∈ ({3, 6} : Finset (Fin 9)) ∨ ⟪F.N t, x 3 - x 5⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr fA
      · exact Or.inr fB
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inr fE
      · exact Or.inl (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact pp53 c0 c1 c2
    · exact pp6 d0 d1 d2
  · exact cover53_two (x := x) (x 3 - x 5) _ I53 I6k (by simp) (by simp) shape53 shape6
      f16 f23 f24 f63 f64

/-- `isRupert_seam53b` with `0 ≤ ⟪N5, x3 - x5⟫`: strict (old lemma) or tie. -/
theorem isRupert_seam53b' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 ≤ ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (d0 : det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0)
    (d1 : 0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5))
    (d2 : 0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f23 : 0 < ⟪x 3 - x 2, x 3 - x 5⟫)
    (f24 : 0 < ⟪x 4 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) := by
  rcases fF.lt_or_eq with h | h
  · exact isRupert_seam53b F fA fB fE h c0 c1 c2 d0 d1 d2 f16 f23 f24 f63 f64
  · exact isRupert_seam53_tie F fA fB fE h.symm c0 c1 c2 d0 d1 d2 f16 f23 f24 f63 f64

/-- `isRupert_seam53c` with `0 ≤ ⟪N5, x3 - x5⟫`. -/
theorem isRupert_seam53c' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 ≤ t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hd : 1 ≤ frameY x 1 0 2 6 5 0) (hD : 0 < Delta x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 ≤ ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f23 : 0 < ⟪x 3 - x 2, x 3 - x 5⟫)
    (f24 : 0 < ⟪x 4 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨d0, d1, d2⟩ := d_lits_of_frame F hs ht1 hx3 hg hd hD c2
  exact isRupert_seam53b' F fA fB fE fF c0 c1 c2 d0 d1 d2 f16 f23 f24 f63 f64

/-- Single-instance view 53 (`isRupert_seam53`) with `0 ≤ ⟪N5, x3 - x5⟫` (case C'). -/
theorem isRupert_seam53' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 ≤ ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f26 : 0 < ⟪x 6 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) := by
  rcases fF.lt_or_eq with h | h
  · exact isRupert_seam53 F fA fB fE h c0 c1 c2 f16 f26 f63 f64
  obtain ⟨z3, z6, hOne⟩ := tie53_data F
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F (EdgeViewLink.inj_of_fac24 F) (u := x 3 - x 5)
    {5} {3, 6} ?_ ?_ hOne {I53} (Set.finite_singleton _) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_singleton] at ht; subst ht; exact h.symm
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact z3
    · exact z6
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact cyc53
  · intro I hI t ht; rw [Set.mem_singleton_iff] at hI; subst hI
    replace ht : t ∈ ({5, 7, 8} : Finset (Fin 9)) := ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
  · intro I hI t ht; rw [Set.mem_singleton_iff] at hI; subst hI
    replace ht : t ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)) := ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr fA
    · exact Or.inr fB
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inl (by simp)
    · exact Or.inr fE
    · exact Or.inl (by simp)
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact pp53 c0 c1 c2
  · exact cover53_one (x := x) (x 3 - x 5) _ I53 (by simp) shape53 f16 f26 f63 f64

/-! ### 2. Literal bundles with the weakened facing `0 ≤ ⟪N5, x3 - x5⟫` -/

structure SeamLitsB6' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 ≤ ⟪F.N 5, x 3 - x 5⟫
  hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    (D53 x s t β α).dl < (D53 x s t β α).d0
  s23 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    StarLits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).dl 0 0)
  s24 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (1 + (1 - s) * β))
      ((D53 x s t β α).dl * ((s - 1) * α)) ((D53 x s t β α).dl * (-t)))
  s16 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    StarLits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  s64 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * β)
        ((D53 x s t β α).dl * (1 - α)) 0)) ∨ F3Alt64 x s t
  s63 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (s * β))
        ((D53 x s t β α).dl * (1 - s * α)) ((D53 x s t β α).dl * t))) ∨ F3Alt63 x s t

structure SeamLitsC5' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 ≤ ⟪F.N 5, x 3 - x 5⟫
  h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫
  p2a : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    CpLits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)
  p2b : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    CpLits (D53 x s t β α) (p2T (D53 x s t β α) (s * β) (1 - s * α) t)
  p3 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    C4Lits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  p4 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    C4Lits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).c6
      ((D53 x s t β α).d5 - (D53 x s t β α).d0) (-(D53 x s t β α).d0))

/-- Case B literals: `S*` is replaced by the sign of `Nn` (strict: `m60 = a1 K_e n / (alpha beta)`),
`L2 <= 0` (gives `m1 >= 0`), and `h0 >= 0` for `z2 < z4`, `z1 < z6`; `z6 < z4`, `z6 < z3` keep the
`F3` alternative for `Nn <= 0`. -/
structure SeamLitsB7' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 ≤ ⟪F.N 5, x 3 - x 5⟫
  hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    (D53 x s t β α).dl < (D53 x s t β α).d0
  hL2 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).L2 ≤ 0
  n23 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).dl 0 0)
  n24 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (1 + (1 - s) * β))
      ((D53 x s t β α).dl * ((s - 1) * α)) ((D53 x s t β α).dl * (-t)))
  g24 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 ≤ sth0 (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (1 + (1 - s) * β))
      ((D53 x s t β α).dl * ((s - 1) * α)) ((D53 x s t β α).dl * (-t)))
  n16 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  g16 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 ≤ sth0 (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  s64 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * β)
        ((D53 x s t β α).dl * (1 - α)) 0)) ∨ F3Alt64 x s t
  s63 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (s * β))
        ((D53 x s t β α).dl * (1 - s * α)) ((D53 x s t β α).dl * t))) ∨ F3Alt63 x s t

theorem caseB_route' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) (L : SeamLitsB6' x F s t) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  obtain ⟨ht1, pc1, pc2⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd L.hdl
  have pc0 := pc0_of F hx3 hs ht1 hD hK1
  have f23 := Minimality.Seam333.star_f23 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.s23
  have f24 := Minimality.Seam333.star_f24 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.s24
  have f16 := Minimality.Seam333.star_f16 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.s16
  by_contra hnotR
  have f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫ := by
    rcases L.s64 with h | ⟨hR, hC, h⟩
    · exact Minimality.Seam333.star_f64 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB h
    · exact Minimality.Seam336.f3_f64 F hO hs1 hx3 hb hg h5 h60 h43 h40' hB
        (s225Gram_of_rows F hs ht hx3 hg hd hb hS hQ hnf hR hD hnotR)
        (c12_of_rows F hs ht hx3 hC hD hnotR) h
  have f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫ := by
    rcases L.s63 with h | ⟨hR, hC, h⟩
    · exact Minimality.Seam333.star_f63 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB h
    · exact Minimality.Seam336.f3_f63 F hO hs1 hx3 hb hg h5 h60 h43 h40' hB
        (s225Gram_of_rows F hs ht hx3 hg hd hb hS hQ hnf hR hD hnotR)
        (c12_of_rows F hs ht hx3 hC hD hnotR) h
  exact hnotR (isRupert_seam53c' F hs ht1.le hx3 hg hd.le hD (fA53_of F hx3 hs ht1)
    (fB53_of F hx3 hs ht1) (fE53_of F hx3 ht1) L.fF53 pc0 pc1 pc2 f16 f23 f24 f63 f64)


theorem SeamLitsB7'.toB6' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hs1 : 1 < s) (ht : 0 < t) (ht1 : 1 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hD : 0 < Delta x) (hO : Minimality.H24K.SAT.OB1 x)
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) (L : SeamLitsB7' x F s t) :
    SeamLitsB6' x F s t := by
  have PK : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      Pk (D53 x s t β α) ∧ 0 < stDn (D53 x s t β α) := fun α β hq =>
    pk_x F hO hs1 ht ht1 hx3 hb h5 h60 ha5 ha56 h43 h40' hB hd hD hQ hq (L.hdl α β hq)
      (L.hL2 α β hq)
  refine ⟨L.fF53, L.hdl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun α β hq => pk_f23 _ (PK α β hq).1 (PK α β hq).2 (L.n23 α β hq)
  · exact fun α β hq => pk_f24 _ (PK α β hq).1 (PK α β hq).2 (L.n24 α β hq) (L.g24 α β hq)
  · exact fun α β hq => pk_f16 _ (PK α β hq).1 (PK α β hq).2 (L.n16 α β hq) (L.g16 α β hq)
  · rcases L.s64 with h | h
    · exact Or.inl fun α β hq => pk_f64 _ (PK α β hq).1 (PK α β hq).2 (h α β hq)
    · exact Or.inr h
  · rcases L.s63 with h | h
    · exact Or.inl fun α β hq => pk_f63 _ (PK α β hq).1 (PK α β hq).2 (h α β hq)
    · exact Or.inr h

/-- `caseB_route'` with the `S*` literals replaced by `SeamLitsB7'` (adds `ha56`). -/
theorem caseB_route7' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) (L : SeamLitsB7' x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd L.hdl
  exact caseB_route' F hO hnf ht hx3 hb hg h5 h60 ha5 h43 h40' hd hs1 hD hS hQ hB
    (L.toB6' hs1 ht ht1 hx3 hb h5 h60 ha5 ha56 h43 h40' hB hd hD hO hQ)

private theorem frameY_neg_eq' {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY (fun i => -x i) 1 0 2 6 = frameY x 1 0 2 6 := by
  have hE' : frameE (fun i => -x i) 1 0 2 6 = -frameE x 1 0 2 6 := by
    ext i c; simp [frameE]; ring
  have hinv : (-frameE x 1 0 2 6)⁻¹ = -(frameE x 1 0 2 6)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE))
  ext i j
  dsimp [frameY]
  have hx_eq : -(x i).ofLp - -(x 1).ofLp = -((x i).ofLp - (x 1).ofLp) := by abel
  rw [hE', hinv, hx_eq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]

private theorem Delta_neg (x : Fin 7 → ℝ³) : Delta (fun i => -x i) = -Delta x := by
  simp [Delta, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring

private theorem Delta_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Delta x ≠ 0 := by
  have T := type24OfFac F
  have h : Delta x = det24 x := by
    simp [Delta, det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [h]; exact T.det_ne

private theorem i1 (a b c : ℝ³) : ⟪-a, -b - -c⟫ = ⟪a, b - c⟫ := by
  simp only [inner_sub_right, inner_neg_left, inner_neg_right]; ring

private theorem i2 (a b c d : ℝ³) : ⟪-a - -b, -c - -d⟫ = ⟪a - b, c - d⟫ := by
  simp only [inner_sub_right, inner_sub_left, inner_neg_left, inner_neg_right]; ring

private theorem q45_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (h : Minimality.T24.Q45.Q45HalfHyp (facNeg F) s t) : Minimality.T24.Q45.Q45HalfHyp F s t := by
  have hd1 : det3 (-x 5 - -x 6) (-x 2 - -x 6) (-x 4 - -x 6) =
      -det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hd2 : det3 (-x 0 - -x 1) (-x 2 - -x 1) (-x 6 - -x 1) =
      -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hi : ∀ u v : ℝ³, ⟪-F.N 5, -u - -v⟫ = ⟪F.N 5, u - v⟫ := fun u v => i1 _ _ _
  unfold Minimality.T24.Q45.Q45HalfHyp at h ⊢
  dsimp [facNeg] at h
  rw [hd1, hd2] at h
  simp only [hi, neg_mul_neg, neg_eq_zero] at h
  exact h

theorem seam_core10 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA8 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5' x F s t) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  have fA53 := fA53_of F hx3 hs
  have fB53 := fB53_of F hx3 hs
  have fE53 := fE53_of F hx3
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · rcases LB hB with L | L
    · exact caseB_route' F hO hnf ht hx3 hb hg h5 h60 ha5 h43 h40' hd hs1 hD hS hQ hB L
    · exact caseB_route7' F hO hnf ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hd hs1 hD hS hQ hB L
  · push Not at hB
    by_cases hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫
    · have L := LC hB hC
      obtain ⟨ht1, pc1, pc2⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
        (fun α β hq => (L.p2a α β hq).2.1)
      have pc0 := pc0_of F hx3 hs ht1 hD hK1
      have z64 := seam53_z6_lt_z4_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2a
      have z63 := seam53_z6_lt_z3_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2b
      have z16 := seam53_z1_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC L.p3
      have z26 := seam53_z2_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC hd L.p4
      refine isRupert_seam53' F (fA53 ht1) (fB53 ht1) (fE53 ht1) L.fF53 pc0 pc1 pc2 ?_ ?_ ?_ ?_
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
    · push Not at hC
      have L := LA hB hC
      have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
      have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
      have z26 : ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
        rcases L.z26 with h | ⟨h21, h⟩ | h
        · exact seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z6_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z6_c F hO hs1 hx3 hb hg h5 h60 ha5 ha56 hB.le h
      by_contra hnotR
      have z20 : ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
        rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩ | ⟨h21, hCH, h⟩ | h | h
        · exact seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z0_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z0_Bc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hB.le h
        · exact seam34_z2_lt_z0_Cc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hC.le hc h
        · exact Minimality.Seam321.seam34_z2_lt_z0_C12 F hO hx3 hb hg h5 h60 ha5 h21 h40'
            (c12_of_rows F hs ht hx3 hCH hD hnotR) h
        · exact seam34_z2_lt_z0_F3a F hO hx3 hb hg h5 ha5 hC h
        · exact seam34_z2_lt_z0_F1 F hO hx3 hb hg h5 ha5 h43 h
      refine hnotR (isRupert_seam34 F (fA34_of F hx3 hs1 ht) (fB34_of F hx3 hs1 ht) (fC34_of F hx3 hs1)
        (fF34_of F hs1 ht hx3 hS) (pa0_of F hx3 hs1 ht hD hK1) (pa1_of F hx3 hs1 hD hK1)
        (pa2_of F hx3 hs1 ht hD hK1) (pb0_of F hx3 hs1 hD) (pb1_of F hx3 hs1 hD)
        (pb2_of F hx3 hs1 hD hK1) ?_ ?_ ?_ ?_ ?_ ?_)
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith


theorem seam_route8' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA8 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5' x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  rcases lt_or_gt_of_ne (Delta_ne F) with hneg | hpos
  swap
  · exact seam_core10 x F s t hO hnf ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hd hs1 hpos hS hQ
      LA LB LC
  refine isRupert_neg _ ?_
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have himg : (univ.image x).image Neg.neg = univ.image x' := by ext v; simp [x']
  rw [himg]
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := frameY_neg_eq' (frameE_det_ne F)
  have e53 : ∀ β α : ℝ, D53 x' s t β α = D53 x s t β α := by
    intro β α; unfold D53; rw [hY]
  have hq_of : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
    intro α β hq
    simp only [x'] at hq
    linear_combination (norm := module) -hq
  have tr : ∀ P : ℝ → ℝ → P1Data → Prop,
      (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P α β (D53 x s t β α)) →
      ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) → P α β (D53 x' s t β α) := by
    intro P h α β hq
    rw [e53]; exact h α β (hq_of α β hq)
  have h21tr : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ → ⟪x' 2, x' 0 - x' 6⟫ ≤ ⟪x' 1, x' 0 - x' 6⟫ := by
    intro h; simp only [x', i1]; exact h
  have hFn : ¬ Minimality.T24.Z0.FacetCellF (facNeg F) := by
    rintro ⟨k, u, hu, hn⟩
    apply hnf
    refine ⟨k, -u, ?_, ?_⟩
    · simpa [facNeg, inner_neg_left, inner_neg_right] using hu
    · intro s' hs'
      simpa [facNeg, inner_neg_left, inner_neg_right] using hn s' hs'
  have hRs : f3RsX x' = f3RsX x := by simp only [f3RsX, yF, hY]
  have a64 : F3Alt64 x s t → F3Alt64 x' s t := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hY]; exact h1, by rw [hY]; exact h2, ?_⟩
    rw [hRs, hY]
    exact tr (fun α β D => F3Lits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0) (f3RsX x)
      (zC12 D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))) h3
  have a63 : F3Alt63 x s t → F3Alt63 x' s t := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hY]; exact h1, by rw [hY]; exact h2, ?_⟩
    rw [hRs, hY]
    exact tr (fun α β D => F3Lits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t))
      (f3RsX x) (zC12 D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))) h3
  refine seam_core10 x' (facNeg F) s t ?_ hFn ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a, b, c⟩ := hO
    refine ⟨?_, ?_, ?_⟩ <;> simp only [x', i2] <;> assumption
  · simp only [x']; linear_combination (norm := module) -hx3
  · unfold b3; rw [hY]; exact hb
  · unfold gdet; rw [hY]; exact hg
  · simp only [x', i1, i2] at h5 ⊢; exact h5
  · simp only [x', i1, i2] at h60 ⊢; exact h60
  · simp only [x', i1, i2] at ha5 ⊢; exact ha5
  · simp only [x', i1, i2] at ha56 ⊢; exact ha56
  · simp only [x', i1, i2] at h43 ⊢; exact h43
  · simp only [x', i1, i2] at h40' ⊢; exact h40'
  · rw [hY]; exact hd
  · exact hs1
  · rw [show x' = fun i => -x i from rfl, Delta_neg]; linarith
  · rw [hY]; exact hS
  · intro h; exact hQ (q45_neg F s t h)
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LA h1' h2'
    refine ⟨?_, ?_⟩
    · rcases L.z26 with h | ⟨h21, h⟩ | h
      · exact Or.inl (tr (fun _ _ D => D.Lits) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D) h⟩)
      · exact Or.inr (Or.inr (tr (fun _ _ D => PcLits D (p1T D)) h))
    · rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩ | ⟨h21, hCH, h⟩ | h | h
      · exact Or.inl (tr (fun _ _ D => D.Lits ∧ D.dl ≤ D.m43) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D ∧ D.dl ≤ h21m43 D) h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h21tr h21, tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) h⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h21tr h21, fun β α hq => hc β α (hq_of α β hq), ?_⟩)))
        exact tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h21tr h21, by rw [hY]; exact hCH, ?_⟩))))
        rw [hY]
        exact tr (fun _ _ D => C12Lits D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
          (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1)) h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (tr (fun _ _ D => F3aLits D) h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (tr (fun _ _ D => F1Lits D) h))))))
  · intro h
    have h' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h; exact h
    rcases LB h' with L | L
    · left
      refine ⟨?_, tr (fun _ _ D => D.dl < D.d0) L.hdl,
        tr (fun _ _ D => StarLits D (p2T D D.dl 0 0)) L.s23,
        tr (fun _ _ D => StarLits D (p2T D (D.dl * (1 + (1 - s) * D.β)) (D.dl * ((s - 1) * D.α))
          (D.dl * (-t)))) L.s24,
        tr (fun _ _ D => StarLits D (p2T D D.e D.L2 (-D.q1))) L.s16, ?_, ?_⟩
      · have := L.fF53
        simp only [facNeg, x', i1]; exact this
      · rcases L.s64 with h | h
        · exact Or.inl (tr (fun α β D => StarLits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) h)
        · exact Or.inr (a64 h)
      · rcases L.s63 with h | h
        · exact Or.inl (tr (fun α β D => StarLits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α))
            (D.dl * t))) h)
        · exact Or.inr (a63 h)
    · right
      refine ⟨?_, tr (fun _ _ D => D.dl < D.d0) L.hdl, tr (fun _ _ D => D.L2 ≤ 0) L.hL2,
        tr (fun _ _ D => 0 < stNn D (p2T D D.dl 0 0)) L.n23,
        tr (fun _ _ D => 0 < stNn D (p2T D (D.dl * (1 + (1 - s) * D.β)) (D.dl * ((s - 1) * D.α))
          (D.dl * (-t)))) L.n24,
        tr (fun _ _ D => 0 ≤ sth0 D (p2T D (D.dl * (1 + (1 - s) * D.β)) (D.dl * ((s - 1) * D.α))
          (D.dl * (-t)))) L.g24,
        tr (fun _ _ D => 0 < stNn D (p2T D D.e D.L2 (-D.q1))) L.n16,
        tr (fun _ _ D => 0 ≤ sth0 D (p2T D D.e D.L2 (-D.q1))) L.g16, ?_, ?_⟩
      · have := L.fF53
        simp only [facNeg, x', i1]; exact this
      · rcases L.s64 with h | h
        · exact Or.inl (tr (fun α β D => 0 < stNn D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) h)
        · exact Or.inr (a64 h)
      · rcases L.s63 with h | h
        · exact Or.inl (tr (fun α β D => 0 < stNn D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α))
            (D.dl * t))) h)
        · exact Or.inr (a63 h)
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LC h1' h2'
    refine ⟨?_, h21tr L.h21, ?_, ?_, ?_, ?_⟩
    · have := L.fF53
      simp only [facNeg, x', i1]; exact this
    · exact tr (fun α β D => CpLits D (p2T D β (1 - α) 0)) L.p2a
    · exact tr (fun α β D => CpLits D (p2T D (s * β) (1 - s * α) t)) L.p2b
    · exact tr (fun _ _ D => C4Lits D (p2T D D.e D.L2 (-D.q1))) L.p3
    · exact tr (fun _ _ D => C4Lits D (p2T D D.c6 (D.d5 - D.d0) (-D.d0))) L.p4



/-- **The seam route, version 10**: `seam_route9` with `0 ≤ ⟪N5, x3 - x5⟫` (strict or tie `p = d`)
in the case-B / case-C' literal bundles. -/
theorem seam_route10 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA9 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5' x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, -, -, -, -, ht, hx3, -⟩, hb⟩ := id hM
  exact seam_route8' x F s t hM hg h5 h60 ha5 ha56 h43 h40' hd hs1 hS hQ
    (fun h1 h2 => (LA h1 h2).toA8 hO hs1 ht hx3 hb h5 h60 h40' hd hQ) LB LC

noncomputable def xtie : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1044107/1000000, 6078763748723536156927/3363993932455450000000, 2579660368148528723123/420499241556931250000], !₂[9313/10000, 202777/500000, 229773/62500], !₂[1044107/1000000, 172509/500000, 127303/1000000], !₂[0, 0, 1]]
noncomputable def Ntie : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -1, 0], !₂[127303/1000000, 127303/1000000, -3113/8000], !₂[1220806976228330291/293798596721000000, -85732093522153959/146899298360500000, 41727984298485229/293798596721000000], !₂[202777/500000, -901917/250000, 202777/500000], !₂[-1, 0, 0], !₂[13862647199925653293063668169/3363993932455450000000000000, 10550198197614503456426347419/1681996966227725000000000000, -5135049042307633575538232489/3363993932455450000000000000], !₂[-23352052761456315941911/3363993932455450000000, 1044107/1000000, 1044107/1000000], !₂[-9263757324373883244323/3363993932455450000000, -3343110210798014133217/1681996966227725000000, 4236697133222842715577/3363993932455450000000]]
noncomputable def ctie : Fin 9 → ℝ := ![0, 0, 127303/1000000, 1220806976228330291/293798596721000000, 202777/500000, 0, 10550198197614503456426347419/1681996966227725000000000000, 1044107/1000000, 4236697133222842715577/3363993932455450000000]

noncomputable def Ftie : S0xFac 9 s0x_S24 xtie where
  f t y := ⟪Ntie t, y⟫ - ctie t
  N := Ntie
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Ntie, xtie, ctie])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Ntie, xtie, ctie])

/-- The exact tie shape (`s345PB9_000000` of w345: frame `x1 = 0`, `x0 = e1`, `x2 = e2`, `x6 = e3`, `p = d`):
`N5 . (x3 - x5) = 0` and every other hypothesis of `isRupert_seam53_tie`. -/
theorem hyp_tie :
    (⟪Ntie 0, xtie 3 - xtie 5⟫ < 0 ∧ ⟪Ntie 1, xtie 3 - xtie 5⟫ < 0 ∧ ⟪Ntie 4, xtie 3 - xtie 5⟫ < 0 ∧
      ⟪Ntie 5, xtie 3 - xtie 5⟫ = 0) ∧
    (det3 (xtie 3 - xtie 2) (xtie 6 - xtie 2) (xtie 3 - xtie 5) < 0 ∧
      0 < det3 (xtie 3 - xtie 2) (xtie 1 - xtie 6) (xtie 3 - xtie 5) ∧
      0 < det3 (xtie 3 - xtie 2) (xtie 4 - xtie 6) (xtie 3 - xtie 5)) ∧
    (det3 (xtie 6 - xtie 4) (xtie 2 - xtie 4) (xtie 3 - xtie 5) < 0 ∧
      0 < det3 (xtie 6 - xtie 4) (xtie 1 - xtie 2) (xtie 3 - xtie 5) ∧
      0 < det3 (xtie 6 - xtie 4) (xtie 3 - xtie 2) (xtie 3 - xtie 5)) ∧
    (0 < ⟪xtie 6 - xtie 1, xtie 3 - xtie 5⟫ ∧ 0 < ⟪xtie 3 - xtie 2, xtie 3 - xtie 5⟫ ∧
      0 < ⟪xtie 4 - xtie 2, xtie 3 - xtie 5⟫ ∧ 0 < ⟪xtie 3 - xtie 6, xtie 3 - xtie 5⟫ ∧
      0 < ⟪xtie 4 - xtie 6, xtie 3 - xtie 5⟫) := by
  simp only [Ntie, xtie, Minimality.EdgeTieBridge.SeamInst.inner3, det3_expand, PiLp.sub_apply]
  norm_num

theorem rupert_tie : IsRupert (Finset.univ.image xtie) := by
  obtain ⟨⟨a, b, e, f⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨f16, f23, f24, f63, f64⟩⟩ := hyp_tie
  exact isRupert_seam53_tie Ftie a b e f c0 c1 c2 d0 d1 d2 f16 f23 f24 f63 f64

end Minimality.Seam358
