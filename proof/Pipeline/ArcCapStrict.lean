module

public import Pipeline.ArcCapDecode
public import Pipeline.KCapStrict

@[expose] public section

/-!
# Arc caps for fits with contact

`ArcCap.lean` and `ArcCapClaim.lean` exclude passages. Here the same certificates are checked with the strict test `strictRed` of a
leaf: The witness polynomials are positive where the blow-up variables in `tipVars` are. Then the only fit with
contact over the charts is the identity (`FitGood`, `closed_of_strictCert`).
-/

namespace Noperts.Pipeline

namespace ArcCap

open Noperts.Pipeline.KCap
open Noperts.Pipeline.KCap.PVec

variable {K : Type} [ExactScalarOps K]

/-- Chart variables ≥ 0 on the root box, at whose zeros the rotation is the identity (`chartW_tip`): those of `redVars`,
but not p₁ in the pieces W1 and W2, where p₁ = 0 is the lower end of the views. -/
def tipVars : ChartId → List (Fin 5)
  | .w .w1 (.cone _ _ _) => [0, 2]
  | .w .w1 _ => [0]
  | .w .w2 (.cone _ _ _) => [0, 2]
  | .w .w2 _ => [0]
  | id => redVars id

/-- As `chartCheck`, with the strict test of a leaf. -/
def strictChartCheck (V : Array (KCap.KVec K)) (fr : Frame K) (pr : Params) (id : ChartId) (t : KTree) : Bool :=
  let cd := chartCd V fr pr id
  t.check (fun l box => l.checkBy V (strictRed (tipVars id) box) cd box) (coneOk pr id) (rootBox pr id)

/-- Every chart of an arc cap has a strictly checked tree. -/
def strictCertCheck (V : Array (KCap.KVec K)) (fr : Frame K) (pr : Params) (c : Cert) : Bool :=
  requiredCharts.all fun id => c.any fun e => decide (e.1 = id) && strictChartCheck V fr pr id e.2

/-- `strictCertCheck` with the work items of `certCheckPar` as native tasks. -/
def strictCertCheckPar (V : Array (KCap.KVec K)) (fr : Frame K) (pr : Params) (c : Cert) : Bool :=
  let its := items requiredCharts V fr pr c
  requiredCharts.all (fun id => (entry c id).isSome) &&
    ParallelBool.allParB (fun i => match its[i]? with
      | some it => it.2.2.1.check (fun l b => l.checkBy V (strictRed (tipVars it.1) b) it.2.1 b) (coneOk pr it.1) it.2.2.2
      | none => true) its.size 512

theorem strictCertCheck_of_par (V : Array (KCap.KVec K)) (fr : Frame K) (pr : Params) (c : Cert)
    (h : strictCertCheckPar V fr pr c = true) : strictCertCheck V fr pr c = true := by
  simp only [strictCertCheckPar, Bool.and_eq_true, List.all_eq_true] at h
  refine List.all_eq_true.mpr fun id hid => ?_
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (h.1 id hid)
  obtain ⟨e, he, rfl, rfl⟩ := exists_mem_of_entry ht
  refine List.any_eq_true.mpr ⟨e, he, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
  refine KTree.check_of_frontier _ _ 20 _ _ fun f hf => ?_
  obtain ⟨i, hi, hfi⟩ := exists_item V fr pr hid ht hf
  have := ParallelBool.all_of_parB h.2 i hi
  rwa [hfi] at this

section real

variable [ExactScalarVal K]

/-- A fit with contact over these apex coordinates is the identity. -/
def FitGood (V : Array (KCap.KVec K)) (fr : Frame K) (a b x y z : ℝ) : Prop :=
  ∀ (p : MatrixPose) (ξ : ℝ), p.view = ξ • uR fr a b →
    p.relativeRotation = cayleyMatrix (wR fr x y z 0) (wR fr x y z 1) (wR fr x y z 2) →
    FitsWithin 0 p (hull V) → wR fr x y z = 0

theorem tipVars_subset (id : ChartId) : ∀ i ∈ tipVars id, i ∈ redVars id := by
  intro i hi
  cases id with
  | w π k => cases π <;> cases k <;> simp [tipVars, redVars] at hi ⊢ <;> tauto
  | _ => exact hi

/-- Where a variable of `tipVars` is 0, the Cayley vector is 0. -/
theorem chartW_tip (fr : Frame K) (pr : Params) (id : ChartId) (y : Fin 5 → ℝ) (h : ∃ i ∈ tipVars id, y i = 0) :
    (chartW fr pr id).eval y = 0 := by
  obtain ⟨i, hi, h0⟩ := h
  rw [chartW, eval_wOf]
  have h3 : KPoly.eval 5 (coords (K := K) pr id).x y = 0 ∧ KPoly.eval 5 (coords (K := K) pr id).y y = 0 ∧
      KPoly.eval 5 (coords (K := K) pr id).z y = 0 := by
    cases id with
    | u side k =>
      cases k <;> simp [tipVars, redVars] at hi <;> (rcases hi with rfl | rfl) <;>
        simp [coords, uCoords, uS, KPoly.eval_mul, eval_pconst, eval_pvar, h0]
    | pu side k =>
      cases k <;> simp [tipVars, redVars] at hi <;> (rcases hi with rfl | rfl) <;>
        simp [coords, uCoords, uS, KPoly.eval_mul, eval_pconst, eval_pvar, h0]
    | w π k =>
      cases π <;> cases k <;> simp [tipVars, redVars] at hi <;> (rcases hi with rfl | rfl | rfl) <;>
        simp [coords, wCoords, wS1, wS2, wS3, wCone, pT, KPoly.eval_mul, KPoly.eval_add, eval_pconst, eval_pvar, h0]
    | p k =>
      cases k <;> simp [tipVars, redVars] at hi <;> (rcases hi with rfl | rfl | rfl) <;>
        simp [coords, pCoords, pS, pCone, KPoly.eval_mul, eval_pconst, eval_pvar, h0]
  rw [h3.1, h3.2.1, h3.2.2]
  simp [wR]

theorem strict_leaf_good (V : Array (KCap.KVec K)) (fr : Frame K) (pr : Params) (id : ChartId) (l : Leaf) (box : Box)
    (h : l.checkBy V (strictRed (tipVars id) box) (chartCd V fr pr id) box = true) (hb : ∀ i, 0 ≤ (box i).2)
    (y : Fin 5 → ℝ) (hy : KPoly.InBox box y) (hr : KPoly.InBox (rootBox pr id) y) : PointGood K (FitGood V fr) pr id y := by
  intro p ξ hview hR hfit
  simp only [chartCd, KCap.PVec.force_eq] at h
  rw [← eval_uOf] at hview
  rw [← eval_wOf] at hR ⊢
  by_contra hne
  exact Leaf.checkBy_strict_sound _ _ (tipVars id) V l box h hb y hy
    (fun i hi => (rootBox_red id y hr i (tipVars_subset id i hi)).lt_of_ne fun h0 =>
      hne (chartW_tip fr pr id y ⟨i, hi, h0.symm⟩)) _ rfl p ξ hview hR hfit

theorem closed_of_strictCert {V : Array (KCap.KVec K)} {fr : Frame K} {pr : Params} {c : Cert} (hp : pr.Ok)
    (hc : strictCertCheck V fr pr c = true) : Closed K (FitGood V fr) pr requiredCharts := by
  intro id hid hcone y hy
  obtain ⟨e, -, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc id hid)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨rfl, h⟩ := he
  exact KTree.check_sound _ (coneOk pr e.1)
    (fun y => KPoly.InBox (rootBox pr e.1) y → PointGood K (FitGood V fr) pr e.1 y)
    (fun l box hb hl y hyb hyr => strict_leaf_good V fr pr e.1 l box hl hb y hyb hyr)
    (fun box _ hc y hyb hyr => hcone box hc y hyb hyr) e.2 (rootBox pr e.1) (rootBox_width hp e.1) h y hy hy

end real

end ArcCap

end Noperts.Pipeline
