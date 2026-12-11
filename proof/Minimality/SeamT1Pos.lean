module

public import Minimality.FaceTieBridge
public import Minimality.SeamUniform

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MeasureTheory

namespace Minimality.SeamT1Pos
open Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.EdgeTieBridge
  Minimality.FaceTieBridge

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- First-order parallel-pair test along the tilt `d`: for each `j ≠ c` either the product of the
`u`-values is negative, or the `u`-value of `j` vanishes and the first-order term of `j` has the
sign opposite to `g_c`. -/
def ParPairFO {k : ℕ} (p : ZMod k → ℝ³) (u d : ℝ³) (a c : ZMod k) : Prop :=
  ∀ j, j ≠ c →
    (det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u < 0) ∨
    (det3 (p (a + 1) - p a) (p j - p c) u = 0 ∧
      det3 (p (a + 1) - p a) (p j - p c) d * det3 (p (a + 1) - p a) (p c - p a) u < 0)

theorem parPairFO_of_parPairAt {k : ℕ} {p : ZMod k → ℝ³} {u : ℝ³} {a c : ZMod k}
    (h : ParPairAt p u a c) (d : ℝ³) : ParPairFO p u d a c :=
  fun j hj => Or.inl (h j hj)

theorem isOpen_parPairFO {k : ℕ} [NeZero k] (p : ZMod k → ℝ³) (u : ℝ³) (a c : ZMod k) :
    IsOpen {d : ℝ³ | ParPairFO p u d a c} := by
  have : {d : ℝ³ | ParPairFO p u d a c} = ⋂ j : ZMod k, {d : ℝ³ | j ≠ c →
      ((det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u < 0) ∨
      (det3 (p (a + 1) - p a) (p j - p c) u = 0 ∧
        det3 (p (a + 1) - p a) (p j - p c) d * det3 (p (a + 1) - p a) (p c - p a) u < 0))} := by
    ext d; simp [ParPairFO]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hj : j = c
  · simp [hj]
  by_cases q : det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u < 0
  · simp [hj, q]
  by_cases r : det3 (p (a + 1) - p a) (p j - p c) u = 0
  · simp only [hj, r, ne_eq, not_false_eq_true, true_and, false_or, forall_const, zero_mul, lt_self_iff_false]
    have hc : Continuous fun d : ℝ³ => det3 (p (a + 1) - p a) (p j - p c) d *
        det3 (p (a + 1) - p a) (p c - p a) u := by
      simp only [det3]; fun_prop
    exact isOpen_lt hc continuous_const
  · simp [hj, q, r]

theorem ev_parPairFO {k : ℕ} [NeZero k] {p : ZMod k → ℝ³} {u d : ℝ³} {a c : ZMod k}
    (h : ParPairFO p u d a c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt p (u + ε • d) a c := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hj : j = c
  · exact Filter.Eventually.of_forall fun _ h => absurd hj h
  rcases h j hj with h1 | ⟨h1, h2⟩
  · have hc : ContinuousAt (fun ε : ℝ =>
        det3 (p (a + 1) - p a) (p j - p c) (u + ε • d) *
          det3 (p (a + 1) - p a) (p c - p a) (u + ε • d)) 0 := by
      simp only [det3_add_smul]; fun_prop
    have := hc.eventually_lt (continuousAt_const (y := (0 : ℝ))) (by simpa [det3_add_smul] using h1)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => hε
  · have hc : ContinuousAt (fun ε : ℝ =>
        det3 (p (a + 1) - p a) (p j - p c) d *
          (det3 (p (a + 1) - p a) (p c - p a) u + ε * det3 (p (a + 1) - p a) (p c - p a) d)) 0 := by
      fun_prop
    have := hc.eventually_lt (continuousAt_const (y := (0 : ℝ))) (by simpa using h2)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hpos _
    have hpos' : (0 : ℝ) < ε := hpos
    simp only [det3_add_smul, h1, zero_add]
    nlinarith [mul_neg_of_pos_of_neg hpos' hε]

theorem isRupert_edgeOn_closedTie' (F : S0xFac m S x) (hx : Function.Injective x) {u : ℝ³}
    (Zu Zd : Finset (Fin m)) (hZu : ∀ t ∈ Zu, ⟪F.N t, u⟫ = 0) (hZd : ∀ t ∈ Zd, ⟪F.N t, u⟫ = 0)
    (d₀ : ℝ³) (hd₀Z : (∀ t ∈ Zu, 0 < ⟪F.N t, d₀⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d₀⟫ < 0)
    (T : Set (EdgeInst m n S)) (hT : T.Finite)
    (hcyc : ∀ I ∈ T, S0xCycUD S I.c I.U I.Dn)
    (hU : ∀ I ∈ T, ∀ t ∈ I.U, t ∈ Zu ∨ 0 < ⟪F.N t, u⟫)
    (hD : ∀ I ∈ T, ∀ t ∈ I.Dn, t ∈ Zd ∨ ⟪F.N t, u⟫ < 0)
    (hpp' : ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d₀ I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (univ.image x) := by
  set O : Set ℝ³ := {d | ((∀ t ∈ Zu, 0 < ⟪F.N t, d⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d⟫ < 0) ∧
    ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d I.a I.b} with hO
  have hOopen : IsOpen O := by
    have e0 : IsOpen {d : ℝ³ | (∀ t ∈ Zu, 0 < ⟪F.N t, d⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d⟫ < 0} := by
      have e : {d : ℝ³ | (∀ t ∈ Zu, 0 < ⟪F.N t, d⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d⟫ < 0} =
          (⋂ t ∈ Zu, {d : ℝ³ | 0 < ⟪F.N t, d⟫}) ∩ ⋂ t ∈ Zd, {d : ℝ³ | ⟪F.N t, d⟫ < 0} := by
        ext d; simp
      rw [e]
      refine IsOpen.inter (isOpen_biInter_finset fun t _ => ?_) (isOpen_biInter_finset fun t _ => ?_)
      · exact isOpen_lt continuous_const (by fun_prop)
      · exact isOpen_lt (by fun_prop) continuous_const
    have e1 : IsOpen {d : ℝ³ | ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d I.a I.b} := by
      have : {d : ℝ³ | ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d I.a I.b} =
          ⋂ I ∈ T, {d : ℝ³ | ParPairFO (fun i => x (I.c i)) u d I.a I.b} := by
        ext d; simp
      rw [this]
      exact hT.isOpen_biInter fun I _ => isOpen_parPairFO _ _ _ _
    exact e0.inter e1
  have hOne' : O.Nonempty := ⟨d₀, hd₀Z, hpp'⟩
  have hWne : ∀ I ∈ T, Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a)) ≠ 0 :=
    fun I hI => by
      haveI : NeZero I.k := inferInstance
      obtain ⟨ε, hε⟩ := (ev_parPairFO (hpp' I hI)).exists
      exact wv_aux I.hk hε
  set V : Set ℝ³ := (Set.range fun q : Fin n × Fin n => x q.2 - x q.1) \ {0} ∪
    (fun I : EdgeInst m n S =>
      Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a))) '' T with hV
  have hVfin : V.Finite := ((Set.finite_range _).diff).union (hT.image _)
  have hVne : ∀ v ∈ V, v ≠ 0 := by
    rintro v (⟨-, hv⟩ | ⟨I, hI, rfl⟩)
    · exact hv
    · exact hWne I hI
  obtain ⟨d, hdO, hdV⟩ := exists_mem_open_avoid_hyperplanes volume hOopen hOne' hVfin hVne
  have hdpair : ∀ a b, a ≠ b → ⟪x b - x a, d⟫ ≠ 0 := fun a b hab =>
    hdV _ (Or.inl ⟨⟨(a, b), rfl⟩, fun h => hab (hx (sub_eq_zero.1 h).symm)⟩)
  have hdW : ∀ I ∈ T, ⟪Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a)), d⟫ ≠ 0 :=
    fun I hI => hdV _ (Or.inr ⟨I, hI, rfl⟩)
  have hord : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : Fin n, (0 < ⟪x b - x a, u + ε • d⟫ ↔
      (0 < ⟪x b - x a, u⟫ ∨ (⟪x b - x a, u⟫ = 0 ∧ 0 < ⟪x b - x a, d⟫))) :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ev_pos_iff_rule _ u d
  obtain ⟨ε₁, h₁⟩ := hord.exists
  have hw1 : ∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, u + ε₁ • d⟫ :=
    fun a b h => (h₁ a b).2 (Or.inl h)
  have hw2 : ∀ a b, a ≠ b → ⟪x b - x a, u + ε₁ • d⟫ ≠ 0 := by
    intro a b hab h0
    have e1 := h₁ a b
    have e2 := h₁ b a
    rw [show x a - x b = -(x b - x a) by abel] at e2
    simp only [inner_neg_left] at e2
    have hd := hdpair a b hab
    have A : ¬(0 < ⟪x b - x a, u⟫ ∨ (⟪x b - x a, u⟫ = 0 ∧ 0 < ⟪x b - x a, d⟫)) :=
      fun h => by have := e1.2 h; linarith
    have B : ¬(0 < -⟪x b - x a, u⟫ ∨ (-⟪x b - x a, u⟫ = 0 ∧ 0 < -⟪x b - x a, d⟫)) :=
      fun h => by have := e2.2 h; linarith
    push_neg at A B
    have hu0 : ⟪x b - x a, u⟫ = 0 := by linarith [A.1, B.1]
    have := A.2 hu0
    have := B.2 (by linarith)
    exact hd (by linarith)
  obtain ⟨I, hIT, hIz⟩ := hcov _ hw1 hw2
  haveI : NeZero I.k := inferInstance
  have hds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DepthSepAt (fun i => x (I.c i)) (u + ε • d) I.a I.b := by
    have hpe := ev_parPairFO (hdO.2 I hIT)
    filter_upwards [hpe, hord] with ε hε hε'
    refine depthSepAt_of hε (depthSepZ_congr (fun i j => ?_) hIz)
    have key : ∀ ε' : ℝ, (∀ a b : Fin n, (0 < ⟪x b - x a, u + ε' • d⟫ ↔
        (0 < ⟪x b - x a, u⟫ ∨ (⟪x b - x a, u⟫ = 0 ∧ 0 < ⟪x b - x a, d⟫)))) →
        (⟪x (I.c i), u + ε' • d⟫ < ⟪x (I.c j), u + ε' • d⟫ ↔
          (0 < ⟪x (I.c j) - x (I.c i), u⟫ ∨
            (⟪x (I.c j) - x (I.c i), u⟫ = 0 ∧ 0 < ⟪x (I.c j) - x (I.c i), d⟫))) := by
      intro ε' h
      rw [← h, inner_sub_left, sub_pos]
    rw [key ε₁ h₁, key ε hε']
  refine isRupert_of_cellTilt_depthSep_torque F hx I.hk I.hc (hcyc I hIT)
    (ev_cellAt_tilt F (U := I.U) (Dn := I.Dn) ?_ ?_) hds (Or.inr (hdW I hIT))
  · intro t ht
    rcases hU I hIT t ht with h | h
    · exact Or.inr ⟨hZu t h, hdO.1.1 t h⟩
    · exact Or.inl h
  · intro t ht
    rcases hD I hIT t ht with h | h
    · exact Or.inr ⟨hZd t h, hdO.1.2 t h⟩
    · exact Or.inl h

/-- The old bridge is the special case `hpp` -> `hpp'`. -/
theorem isRupert_edgeOn_closedTie_of_hpp (F : S0xFac m S x) (hx : Function.Injective x) {u : ℝ³}
    (Zu Zd : Finset (Fin m)) (hZu : ∀ t ∈ Zu, ⟪F.N t, u⟫ = 0) (hZd : ∀ t ∈ Zd, ⟪F.N t, u⟫ = 0)
    (hOne : ∃ d₀ : ℝ³, (∀ t ∈ Zu, 0 < ⟪F.N t, d₀⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d₀⟫ < 0)
    (T : Set (EdgeInst m n S)) (hT : T.Finite)
    (hcyc : ∀ I ∈ T, S0xCycUD S I.c I.U I.Dn)
    (hU : ∀ I ∈ T, ∀ t ∈ I.U, t ∈ Zu ∨ 0 < ⟪F.N t, u⟫)
    (hD : ∀ I ∈ T, ∀ t ∈ I.Dn, t ∈ Zd ∨ ⟪F.N t, u⟫ < 0)
    (hpp : ∀ I ∈ T, ParPairAt (fun i => x (I.c i)) u I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (univ.image x) := by
  obtain ⟨d₀, hd₀⟩ := hOne
  exact isRupert_edgeOn_closedTie' F hx Zu Zd hZu hZd d₀ hd₀ T hT hcyc hU hD
    (fun I hI => parPairFO_of_parPairAt (hpp I hI) d₀) hcov

end Minimality.SeamT1Pos

namespace Minimality.SeamT1Pos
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
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame
  Minimality.SeamView32One Minimality.SeamGeView32


set_option maxHeartbeats 1000000
open Minimality.SeamUniform

/-! ### Seam view 32 at `t = 1`, `kappa > 0` -/

section lits
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem lit1_g0 (C : Coord x B A s t) (hA : 0 < A) (hs : 0 < s) (ht1 : 1 ≤ t) (hD : 0 < Dv x) :
    0 < det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) := by
  rw [det_vb C 5 2 6 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [cfx]
  have : 0 < s * A := mul_pos hs hA
  have h : 0 < t + s * A - 1 := by linarith
  have := mul_pos hD h
  nlinarith

theorem lit1_g1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 5 - x 2) (x 0 - x 6) (x 2 - x 3) = 0 := by
  rw [det_vb C 5 2 0 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  subst ht; simp [cfx]; (try simp)

theorem lit1_g2 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) = 0 := by
  rw [det_vb C 5 2 4 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  subst ht; simp [cfx]; (try simp)

theorem lit1_h1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 5 - x 2) (x 0 - x 6) (x 4 - x 2) = Dv x * (-(1 - s * B)) := by
  rw [det_vb C 5 2 0 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  subst ht; simp [cfx]; (try ring)

theorem lit1_h2 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 5 - x 2) (x 4 - x 6) (x 4 - x 2) = Dv x * (-(1 - A - s * B)) := by
  rw [det_vb C 5 2 4 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; subst ht; simp [cfx]; ring

theorem lit1_g0c (C : Coord x B A s t) (hA1 : A < 1) (ht1 : 0 < t) (hD : 0 < Dv x) :
    0 < det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) := by
  have e : det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) = Dv x * ((1 - A) * t) := by
    rw [det_vb C 6 4 2 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    congr 1; simp [cfx]; ring
  rw [e]; exact mul_pos hD (mul_pos (sub_pos.2 hA1) ht1)

theorem lit1_g1c (C : Coord x B A s t) (hA1 : A < 1) (ht1 : 0 < t) (hD : 0 < Dv x) :
    det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) < 0 := by
  have e : det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) = -(Dv x * ((1 - A) * t)) := by
    rw [det_vb C 6 4 0 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [cfx]; ring
  rw [e]; exact neg_neg_of_pos (mul_pos hD (mul_pos (sub_pos.2 hA1) ht1))

theorem lit1_g2c (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 6 - x 4) (x 5 - x 2) (x 2 - x 3) = 0 := by
  rw [det_vb C 6 4 5 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  subst ht; simp [cfx]; (try simp)

theorem lit1_h2c (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 6 - x 4) (x 5 - x 2) (x 4 - x 2) = Dv x * (-(1 - A - s * B)) := by
  rw [det_vb C 6 4 5 2 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; subst ht; simp [cfx]; ring

theorem lit1_g0d (C : Coord x B A s t) (hA0 : 0 < A) (ht1 : 0 < t) (hD : 0 < Dv x) :
    0 < det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) := by
  have e : det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) = Dv x * (A * t) := by
    rw [det_vb C 4 0 2 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    congr 1; simp [cfx]
  rw [e]; exact mul_pos hD (mul_pos hA0 ht1)

theorem lit1_g1d (C : Coord x B A s t) (hA0 : 0 < A) (ht1 : 0 < t) (hD : 0 < Dv x) :
    det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) < 0 := by
  have e : det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) = -(Dv x * (A * t)) := by
    rw [det_vb C 4 0 6 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [cfx]
  rw [e]; exact neg_neg_of_pos (mul_pos hD (mul_pos hA0 ht1))

theorem lit1_g2d (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 4 - x 0) (x 5 - x 2) (x 2 - x 3) = 0 := by
  rw [det_vb C 4 0 5 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  subst ht; simp [cfx]; (try simp)

theorem lit1_h2d (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 4 - x 0) (x 5 - x 2) (x 4 - x 2) = Dv x * (-A) := by
  rw [det_vb C 4 0 5 2 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  subst ht; simp [cfx]; (try ring)

end lits

/-- First-order ParPair literals for `I32a`. -/
theorem pp32a' {x : Fin 7 → ℝ³} {d : ℝ³}
    (g0 : 0 < det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3))
    (g1 : det3 (x 5 - x 2) (x 0 - x 6) (x 2 - x 3) = 0)
    (h1 : det3 (x 5 - x 2) (x 0 - x 6) d < 0)
    (g2 : det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) = 0)
    (h2 : det3 (x 5 - x 2) (x 4 - x 6) d < 0) :
    ParPairFO (fun i => x (I32a.c i)) (x 2 - x 3) d I32a.a I32a.b := by
  have n3 : det3 (x 5 - x 2) (x 2 - x 6) (x 2 - x 3) = - det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n4 : det3 (x 5 - x 2) (x 5 - x 6) (x 2 - x 3) = - det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · right
    exact ⟨g1, mul_neg_of_neg_of_pos h1 g0⟩
  · right
    exact ⟨g2, mul_neg_of_neg_of_pos h2 g0⟩
  · exact absurd rfl hj
  · left
    change det3 (x 5 - x 2) (x 2 - x 6) (x 2 - x 3) * det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) < 0
    rw [n3]; nlinarith
  · left
    change det3 (x 5 - x 2) (x 5 - x 6) (x 2 - x 3) * det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) < 0
    rw [n4]; nlinarith

/-- First-order ParPair literals for `I32c`. -/
theorem pp32c' {x : Fin 7 → ℝ³} {d : ℝ³}
    (g0 : 0 < det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3))
    (g1 : det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) < 0)
    (g2 : det3 (x 6 - x 4) (x 5 - x 2) (x 2 - x 3) = 0)
    (h2 : det3 (x 6 - x 4) (x 5 - x 2) d < 0) :
    ParPairFO (fun i => x (I32c.c i)) (x 2 - x 3) d I32c.a I32c.b := by
  have n1 : det3 (x 6 - x 4) (x 4 - x 2) (x 2 - x 3) = - det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  have n2 : det3 (x 6 - x 4) (x 6 - x 2) (x 2 - x 3) = - det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · left
    change det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) * det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · left
    change det3 (x 6 - x 4) (x 4 - x 2) (x 2 - x 3) * det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) < 0
    rw [n1]; nlinarith
  · left
    change det3 (x 6 - x 4) (x 6 - x 2) (x 2 - x 3) * det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) < 0
    rw [n2]; nlinarith
  · exact absurd rfl hj
  · right
    exact ⟨g2, mul_neg_of_neg_of_pos h2 g0⟩

/-- First-order ParPair literals for `I32d`. -/
theorem pp32d' {x : Fin 7 → ℝ³} {d : ℝ³}
    (g0 : 0 < det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3))
    (g1 : det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) < 0)
    (g2 : det3 (x 4 - x 0) (x 5 - x 2) (x 2 - x 3) = 0)
    (h2 : det3 (x 4 - x 0) (x 5 - x 2) d < 0) :
    ParPairFO (fun i => x (I32d.c i)) (x 2 - x 3) d I32d.a I32d.b := by
  have n0 : det3 (x 4 - x 0) (x 0 - x 2) (x 2 - x 3) = - det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  have n1 : det3 (x 4 - x 0) (x 4 - x 2) (x 2 - x 3) = - det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · left
    change det3 (x 4 - x 0) (x 0 - x 2) (x 2 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) < 0
    rw [n0]; nlinarith
  · left
    change det3 (x 4 - x 0) (x 4 - x 2) (x 2 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) < 0
    rw [n1]; nlinarith
  · left
    change det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · exact absurd rfl hj
  · right
    exact ⟨g2, mul_neg_of_neg_of_pos h2 g0⟩

/-- **Seam view-32 closer at `t = 1`** (the tie literals `g1, g2` of the seam cover are first order):
`kappa = 1 - A - s B > 0`, where `A, B` are the frame coordinates of `x 4 - x 0`. -/
theorem isRupert_seam_t1_kappa_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 0 < 1 - A - s * B) :
    IsRupert (Finset.univ.image x) := by
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs ht0 hx3 hg
  have hk := hκ B A C
  have hDv := Dv_pos_free F hs ht0 hx3 hD
  have hom := one_sub_sB_pos F C hD hDv
  have f20 := f20_of F C hs hA0 hom h5 h60
  have f25 := f25_of h5 f20
  have f06 := lit_f06 h60
  have f46 := lit_f46 C hB hA1 h60
  have f56 := f56_of_h5_h60 h5 h60
  have fB := lit_fB F C hB
  have fE := lit_fE F C hB
  have neg : ∀ {v : ℝ}, 0 < Dv x * v → v < 0 → False := fun h h' => by
    nlinarith [mul_pos hDv (neg_pos.2 h')]
  have g0 := lit1_g0 C hA0 hs (le_of_eq ht.symm) hDv
  have g0c := lit1_g0c C hA1 ht0 hDv
  have g0d := lit1_g0d C hA0 ht0 hDv
  have hneg : ∀ v : ℝ, 0 < v → Dv x * (-v) < 0 := fun v hv => by
    nlinarith [mul_pos hDv hv]
  have h1 := lit1_h1 C ht
  have h2 := lit1_h2 C ht
  have h2c := lit1_h2c C ht
  have h2d := lit1_h2d C ht
  obtain ⟨z6, z7, -⟩ := tie32_data F
  refine isRupert_edgeOn_closedTie' F (EdgeViewLink.inj_of_fac24 F)
    (u := x 2 - x 3) {4} {6, 7} ?_ ?_ (x 4 - x 2) ?_ {I32a, I32c, I32d}
    (((Set.finite_singleton _).insert _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_singleton] at ht; subst ht; exact fE
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact z6
    · exact z7
  · constructor
    · intro t ht
      rw [Finset.mem_singleton] at ht; subst ht
      exact face_up_of_mem F (by decide) (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cyc32a
    · exact cyc32c
    · exact cyc32d
  · intro I hI t ht
    have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
        t ∈ ({4} : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 2 - x 3⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr fB
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    have hD' : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
        t ∈ ({6, 7} : Finset (Fin 9)) ∨ ⟪F.N t, x 2 - x 3⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hD' t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · refine pp32a' g0 (lit1_g1 C ht) ?_ (lit1_g2 C ht) ?_
      · rw [h1]; exact hneg _ hom
      · rw [h2]; exact hneg _ hk
    · refine pp32c' g0c (lit1_g1c C hA1 ht0 hDv) (lit1_g2c C ht) ?_
      rw [h2c]; exact hneg _ hk
    · refine pp32d' g0d (lit1_g1d C hA0 ht0 hDv) (lit1_g2d C ht) ?_
      rw [h2d]; exact hneg _ hA0
  · exact cover32_two (x := x) (x 2 - x 3) I32a I32c I32d shape32a shape32c shape32d
      f06 f46 f56 f20 f25

end Minimality.SeamT1Pos
