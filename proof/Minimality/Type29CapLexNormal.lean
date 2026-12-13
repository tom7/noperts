module

public import Minimality.Type29CapSplitTies

@[expose] public section

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace Minimality.H29

/-- Strict one-sided sign of a linear form on the arc from u to v.
The slope equals the second endpoint value when the first value is zero. -/
def CapLexPos (a b : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ 0 < b)

theorem CapLexPos.eventually {a b : ℝ} (h : CapLexPos a b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a + t*(b-a) := by
  rcases h with h | ⟨rfl,h⟩
  · exact Split.HEL.ev_pos_of_cont (g := fun t : ℝ => a+t*(b-a)) (by fun_prop) (by simpa)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using mul_pos ht h

private theorem capLexDet_ev (P E u v : ℝ³)
    (h : CapLexPos (Split.det3 P E u) (Split.det3 P E v)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Split.det3 P E (capArcView u v t) := by
  simpa only [capArcView_det] using h.eventually

private theorem capLexInner (D u v : ℝ³) (t : ℝ) :
    ⟪D,capArcView u v t⟫ = ⟪D,u⟫+t*(⟪D,v⟫-⟪D,u⟫) := by
  simp only [capArcView,inner_add_right,real_inner_smul_right]
  ring

/-- One-sided triangle orientation. -/
def CapLexDet (P E u v : ℝ³) : Prop :=
  CapLexPos (Split.det3 P E u) (Split.det3 P E v)

/-- One-sided product sign for one split row, with fixed orientation. -/
def CapLexSplitRow (D P E u v : ℝ³) (positive : Bool) : Prop :=
  let a := ⟪D,u⟫
  let b := ⟪D,v⟫
  let c := Split.det3 P E u
  let d := Split.det3 P E v
  if positive then
    (CapLexPos a b ∧ CapLexPos c d) ∨ (CapLexPos (-a) (-b) ∧ CapLexPos (-c) (-d))
  else
    (CapLexPos a b ∧ CapLexPos (-c) (-d)) ∨ (CapLexPos (-a) (-b) ∧ CapLexPos c d)

private theorem capLexSplitRow_ev (D P E u v : ℝ³) (positive : Bool)
    (h : CapLexSplitRow D P E u v positive) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (if positive then (1 : ℝ) else -1) *
      (⟪D,capArcView u v t⟫ * Split.det3 P E (capArcView u v t)) := by
  have hn (a b : ℝ) (h : CapLexPos (-a) (-b)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), a+t*(b-a) < 0 := by
    filter_upwards [h.eventually] with t ht
    apply neg_pos.mp
    convert ht using 1
    ring
  simp only [capLexInner,capArcView_det]
  cases positive
  · rcases h with ⟨hd,ho⟩ | ⟨hd,ho⟩
    · filter_upwards [hd.eventually, hn _ _ ho] with t ht hs
      exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg ht hs)
    · filter_upwards [hn _ _ hd, ho.eventually] with t ht hs
      exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos ht hs)
  · rcases h with ⟨hd,ho⟩ | ⟨hd,ho⟩
    · filter_upwards [hd.eventually, ho.eventually] with t ht hs
      exact mul_pos zero_lt_one (mul_pos ht hs)
    · filter_upwards [hn _ _ hd, hn _ _ ho] with t ht hs
      exact mul_pos zero_lt_one (mul_pos_of_neg_of_neg ht hs)

/-- The full one-sided split certificate at the foot normal.
Both factors of a split row and the silhouette itself can tie. -/
def CapLexNormalSplit (x : Fin 7 → ℝ³) (u v : ℝ³) {k : ℕ} [NeZero k]
    (lab : ZMod k → Fin 6) (a c : ZMod k) (positive : Bool) : Prop :=
  let X := capBase29 x
  let Y := fun i => X (lab i)
  let E := Y (a+1)-Y a
  let C := Y c-Y a
  let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
  (∀ m i, m ≠ lab i → m ≠ lab (i+1) → CapLexDet (Y (i+1)-Y i) (X m-Y i) u v) ∧
  (∀ m, (∀ i, m ≠ lab i) → ∃ p q r : Fin 6,
    CapLexDet (X q-X p) (X r-X p) u v ∧ CapLexDet (X q-X p) (X m-X p) u v ∧
    CapLexDet (X r-X q) (X m-X q) u v ∧ CapLexDet (X p-X r) (X m-X r) u v) ∧
  (∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i+1) → j ≠ c →
    CapLexSplitRow (Y j-Y c) (Y (i+1)-Y i) E u v positive) ∧
  (⟪E,u⟫ ≠ 0 ∨ ⟪E,v⟫ ≠ 0) ∧ (⟪G,u⟫ ≠ 0 ∨ ⟪G,v⟫ ≠ 0)

set_option maxHeartbeats 800000 in
theorem capSandwichClosedFree29_of_lexNormal {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) (a c : ZMod k) (positive : Bool)
    (h : CapLexNormalSplit x (x 3-f) (x j-f) (k := k) lab a c positive) :
    CapSandwichClosedFree29 x := by
  let u := x 3-f
  let v := x j-f
  let X := capBase29 x
  let Y := fun i => X (lab i)
  let σ : ℝ := if positive then 1 else -1
  obtain ⟨hR,hH,hS,hE,hG⟩ := h
  have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.StrictRimN X (capArcView u v t) lab := by
    unfold Split.StrictRimN
    refine eventually_all.2 fun m => eventually_all.2 fun i => ?_
    by_cases h0 : m = lab i
    · exact Eventually.of_forall (fun _ hn => (hn h0).elim)
    by_cases h1 : m = lab (i+1)
    · exact Eventually.of_forall (fun _ _ hn => (hn h1).elim)
    exact (capLexDet_ev _ _ u v (hR m i h0 h1)).mono (fun _ h _ _ => h)
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.HiddenInTriangles X (capArcView u v t) lab := by
    unfold Split.HiddenInTriangles
    refine eventually_all.2 fun m => ?_
    by_cases hm : ∀ i, m ≠ lab i
    · obtain ⟨p,q,r,h1,h2,h3,h4⟩ := hH m hm
      filter_upwards [capLexDet_ev _ _ u v h1,capLexDet_ev _ _ u v h2,
        capLexDet_ev _ _ u v h3,capLexDet_ev _ _ u v h4] with t h1 h2 h3 h4
      intro _
      exact ⟨X p,mem_image_of_mem X (mem_univ _),X q,mem_image_of_mem X (mem_univ _),
        X r,mem_image_of_mem X (mem_univ _),h1,h2,h3,h4⟩
    · exact Eventually.of_forall (fun _ h => (hm h).elim)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.SplitRows Y (capArcView u v t) a c σ := by
    unfold Split.SplitRows
    refine eventually_all.2 fun i => eventually_all.2 fun l => ?_
    by_cases hi : i = a
    · exact Eventually.of_forall (fun _ h => (h hi).elim)
    by_cases hl : l = i ∨ l = i+1
    · by_cases hc : l = c
      · exact Eventually.of_forall (fun _ _ _ h => (h hc).elim)
      exact (capLexSplitRow_ev _ _ _ u v positive (hS i l hi hl hc)).mono (fun _ h _ _ _ => h)
    · exact Eventually.of_forall (fun _ _ h => (hl h).elim)
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      Split.HEL.ev_pos_of_cont (g := fun t : ℝ => 1-t) (by fun_prop) (by simp)] with t h0 h1
    exact ⟨h0.le,(sub_pos.mp h1).le⟩
  obtain ⟨t,ht,hr,hh,hs⟩ := (hI.and (hr.and (hh.and hs))).exists
  exact capSandwichClosedFree29_of_arcSplitRows_on_tie hf ht j hj hk lab a c σ hinj
    ⟨hr,hh,hs,hE,hG⟩

end Minimality.H29
