module

public import MinimalityExtra
public import ProofOfMinimalityExtra.Basics
public import Minimality.Crossing
public import Minimality.Planes
public import Minimality.Thm73
public import Minimality.Tilt
public import MinimalityExtra.ClosedCellQ4
public import MinimalityExtra.ClusterLimit
public import MinimalityExtra.Counterforces
public import MinimalityExtra.HiddenCap
public import MinimalityExtra.HiddenEnd
public import MinimalityExtra.MirrorPlaneView
public import MinimalityExtra.RimCell
public import MinimalityExtra.TwoShears
public import MinimalityExtra.WallView

/-!
# Proofs and axiom checks: when a view is free or rigid

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

namespace MinimalityExtra

section Core

open scoped RealInnerProductSpace

open Finset

open scoped RealInnerProductSpace

theorem coplanarSilhouetteIsRupert : CoplanarSilhouetteIsRupert := by
  intro V W u hWV hW _ hu h
  exact Minimality.isRupert_of_admissibleViews_nonempty V W hWV hW ⟨u, hu, h⟩

theorem triangleShadowIsRupert : TriangleShadowIsRupert := by
  classical
  intro V a b c u ha hb hc hai hu h
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ³) := by
    rw [affineIndependent_iff_not_collinear_set] at hai
    exact hai
  have hsub : ({a, b, c} : Finset ℝ³) ⊆ V := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hco : (({a, b, c} : Finset ℝ³) : Set ℝ³) = {a, b, c} := by simp
  refine Minimality.isRupert_of_admissibleViews_nonempty V {a, b, c} hsub (by rwa [hco]) ⟨u, by rwa [hco], ?_⟩
  intro v hv hvW
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvW
  rw [hco]; exact h v hv hvW.1 hvW.2.1 hvW.2.2

open scoped RealInnerProductSpace

open Finset

theorem unimodalViewIsRupert : UnimodalViewIsRupert := by
  classical
  intro x ⟨u, k, hk, lab, h3, hinj, hrim, hz⟩
  have hu : u ≠ 0 := by
    rintro rfl
    have h2 : (2 : ZMod k) ≠ 0 := by
      intro h
      have h' : ((2:ℕ) : ZMod k) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'; omega
    have h1 : (2 : ZMod k) ≠ 1 := by
      intro h
      have h' : ((1:ℕ) : ZMod k) = 0 := by
        have : (2 : ZMod k) - 1 = 0 := by rw [h]; simp
        have e : ((1:ℕ) : ZMod k) = (2 : ZMod k) - 1 := by norm_num
        rw [e]; exact this
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'; omega
    have := hrim (lab 2) 0 (fun h => h2 (hinj h)) (fun h => by simp at h; exact h1 (hinj h))
    simp [det3_eq, Minimality.det3, Minimality.cross] at this
  let z0 : ZMod k → ℝ := fun i => ⟪x (lab i), u⟫
  have hz' : Minimality.IsCyclicUnimodal z0 := hz
  refine Minimality.isRupert_of_tilted_unimodal (Finset.univ.image x) u 0 hu h3 (fun i => x (lab i))
    (fun i => mem_image_of_mem _ (mem_univ _)) ?_ ?_
    (fun z => ∀ i, (z0 i < z0 (i+1) → z i < z (i+1)) ∧ (z0 (i+1) < z0 i → z (i+1) < z i))
    ?_ ?_ ?_ ?_
  · intro i j hji hji1
    left
    have := hrim (lab j) i (fun h => hji (hinj h)) (fun h => hji1 (hinj h))
    rwa [det3_eq] at this
  · intro y hy hyx i
    left
    obtain ⟨m, -, rfl⟩ := mem_image.mp hy
    have := hrim m i (fun h => hyx i (by rw [h])) (fun h => hyx (i+1) (by rw [h]))
    rwa [det3_eq] at this
  · rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    refine IsOpen.inter
      (s := {z : ZMod k → ℝ | z0 i < z0 (i+1) → z i < z (i+1)})
      (t := {z : ZMod k → ℝ | z0 (i+1) < z0 i → z (i+1) < z i}) ?_ ?_
    · by_cases c : z0 i < z0 (i+1)
      · simp only [c, true_imp_iff]; exact isOpen_lt (continuous_apply i) (continuous_apply (i+1))
      · simp only [c, false_imp_iff]; exact isOpen_univ
    · by_cases c : z0 (i+1) < z0 i
      · simp only [c, true_imp_iff]; exact isOpen_lt (continuous_apply (i+1)) (continuous_apply i)
      · simp only [c, false_imp_iff]; exact isOpen_univ
  · intro z c hc hQ i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (hQ i).1 h; simp only; nlinarith
    · have := (hQ i).2 h; simp only; nlinarith
  · intro i; exact ⟨fun h => h, fun h => h⟩
  · intro z zi hQ
    have key : ∀ i, (z i < z (i+1) ↔ z0 i < z0 (i+1)) ∧ (z (i+1) < z i ↔ z0 (i+1) < z0 i) := by
      intro i
      have hne : z0 i ≠ z0 (i+1) → True := fun _ => trivial
      constructor
      · refine ⟨fun h => ?_, (hQ i).1⟩
        rcases lt_trichotomy (z0 i) (z0 (i+1)) with c | c | c
        · exact c
        · have := hz'.1 c; rw [← this] at h; exact absurd h (lt_irrefl _) 
        · linarith [(hQ i).2 c]
      · refine ⟨fun h => ?_, (hQ i).2⟩
        rcases lt_trichotomy (z0 i) (z0 (i+1)) with c | c | c
        · linarith [(hQ i).1 c]
        · have := hz'.1 c; rw [← this] at h; exact absurd h (lt_irrefl _)
        · exact c
    refine ⟨zi, ?_⟩
    have hf := hz'.2
    rw [← hf]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have a : z (i-1) < z i ↔ z0 (i-1) < z0 i := by simpa using (key (i-1)).1
    have b : z (i+1) < z i ↔ z0 (i+1) < z0 i := (key i).2
    exact and_congr a b

/--
info: 'MinimalityExtra.unimodalViewIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unimodalViewIsRupert

/--
info: 'MinimalityExtra.coplanarSilhouetteIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coplanarSilhouetteIsRupert

/--
info: 'MinimalityExtra.triangleShadowIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms triangleShadowIsRupert

end Core

/--
info: 'MinimalityExtra.hiddenEndLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hiddenEndLemma

/--
info: 'MinimalityExtra.hiddenCapLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hiddenCapLemma

/--
info: 'MinimalityExtra.clusterLimitLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clusterLimitLemma

/--
info: 'MinimalityExtra.wallViewLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wallViewLemma

/--
info: 'MinimalityExtra.rimCellUnimodal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rimCellUnimodal

/--
info: 'MinimalityExtra.rimCellRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rimCellRupert

/--
info: 'MinimalityExtra.closedCellQ4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms closedCellQ4

end MinimalityExtra

/--
info: 'MinimalityExtra.motionWithoutCounterforcesIsFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.motionWithoutCounterforcesIsFree

/--
info: 'MinimalityExtra.noCounterforcesNearViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.noCounterforcesNearViewLocally

-- A view in a mirror plane: The depth increases along half of the outline.
/-- info: 'MinimalityExtra.viewInAMirrorPlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.viewInAMirrorPlaneLocally

-- The same without a mirror.
/-- info: 'MinimalityExtra.MirrorPlaneView.isLocallyRupert_of_climbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.MirrorPlaneView.isLocallyRupert_of_climbs

-- Two perpendicular shears of the shadow add up to a turn.
/-- info: 'MinimalityExtra.viewIsFreeIffSomeMotionIsInward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.viewIsFreeIffSomeMotionIsInward

/-- info: 'MinimalityExtra.twoPerpendicularShearsMakeAFreeView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoPerpendicularShearsMakeAFreeView

/-- info: 'MinimalityExtra.rightAngleOfShearsMakesAFreeView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.rightAngleOfShearsMakesAFreeView

/-- info: 'MinimalityExtra.shearsForAnOrderOfDepthsMakeAnAcuteAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.shearsForAnOrderOfDepthsMakeAnAcuteAngle
