module

public import Minimality.Type29CapSplitTies

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology

namespace Minimality.H29

/-- The split rows at the start of an arc. A depth comparison may tie
at the start if its slope into the arc gives the required sign. -/
def CapSplitStart {k : ℕ} (X : ZMod k → ℝ³) (u v : ℝ³) (a c : ZMod k) (σ : ℝ) : Prop :=
  ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i+1) → j ≠ c →
    let D := X j-X c
    let P := X (i+1)-X i
    let E := X (a+1)-X a
    0 < σ*(⟪D,u⟫*Split.det3 P E u) ∨
      (⟪D,u⟫ = 0 ∧ 0 < σ*(⟪D,v⟫*Split.det3 P E u))

theorem CapSplitStart.eventually {k : ℕ} [NeZero k]
    {X : ZMod k → ℝ³} {u v : ℝ³} {a c : ZMod k} {σ : ℝ}
    (h : CapSplitStart X u v a c σ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.SplitRows X (u+t • (v-u)) a c σ := by
  unfold Split.SplitRows
  rw [Filter.eventually_all]
  refine fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hi : i = a
  · exact Filter.Eventually.of_forall (fun _ hia => (hia hi).elim)
  by_cases hj : j = i ∨ j = i+1
  · by_cases hjc : j = c
    · exact Filter.Eventually.of_forall (fun _ _ _ hne => (hne hjc).elim)
    · let D := X j-X c
      let P := X (i+1)-X i
      let E := X (a+1)-X a
      rcases h i j hi hj hjc with hs | ⟨hz,hs⟩
      · have H := Split.HEL.ev_pos_of_cont
          (g := fun t : ℝ => σ*(⟪D,u+t • (v-u)⟫*Split.det3 P E (u+t • (v-u))))
          (by unfold Split.det3; fun_prop) (by simpa [D,P,E] using hs)
        exact H.mono (fun _ hp _ _ _ => hp)
      · change ⟪D,u⟫ = 0 at hz
        have H := Split.HEL.ev_pos_of_cont
          (g := fun t : ℝ => σ*(⟪D,v⟫*Split.det3 P E (u+t • (v-u))))
          (by unfold Split.det3; fun_prop) (by simpa [D,P,E] using hs)
        filter_upwards [self_mem_nhdsWithin, H] with t ht hp
        intro _ _ _
        change 0 < σ*(⟪D,u+t • (v-u)⟫*Split.det3 P E (u+t • (v-u)))
        rw [inner_add_right,real_inner_smul_right,inner_sub_right,hz,sub_zero,zero_add]
        convert mul_pos ht hp using 1
        ring
  · exact Filter.Eventually.of_forall (fun _ _ he => (hj he).elim)

/-- A strict silhouette and a one-sided split at the starting view
suffice to obtain a cap free view along the arc. -/
theorem capSandwichClosedFree29_of_splitStart {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) (a c : ZMod k) (σ : ℝ)
    (h : let u := x 3-f
      let v := x j-f
      let X := fun i => capBase29 x (lab i)
      let E := X (a+1)-X a
      let C := X c-X a
      let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
      Split.StrictRimN (capBase29 x) u lab ∧ Split.HiddenInTriangles (capBase29 x) u lab ∧
      CapSplitStart X u v a c σ ∧
      (⟪E,u⟫ ≠ 0 ∨ ⟪E,v⟫ ≠ 0) ∧ (⟪G,u⟫ ≠ 0 ∨ ⟪G,v⟫ ≠ 0)) :
    CapSandwichClosedFree29 x := by
  let u := x 3-f
  let v := x j-f
  let d := v-u
  obtain ⟨hr,hh,hs,hE,hG⟩ := h
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      Split.HEL.ev_pos_of_cont (g := fun t : ℝ => 1-t) (by fun_prop) (by simp)] with t h0 h1
    exact ⟨h0,sub_pos.mp h1⟩
  obtain ⟨t,ht,hr',hh',hs'⟩ :=
    (hI.and ((Split.strictRim_ev hr d).and ((Split.Level.hidden_ev hh d).and hs.eventually))).exists
  have hw : capArcView u v t = u+t • d := by
    simp only [capArcView,d,sub_smul,smul_sub,one_smul]
    abel
  apply capSandwichClosedFree29_of_arcSplitRows_on_tie hf
    (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1.le,ht.2.le⟩) j hj hk lab a c σ hinj
  exact ⟨hw ▸ hr',hw ▸ hh',hw ▸ hs',hE,hG⟩

def capRim0341 : ZMod 4 → Fin 6 := ![0,3,4,1]

/-- The two observed pivot choices for edge 10 on rim 0341. -/
def Cap0341Normal (x : Fin 7 → ℝ³) (f : ℝ³) : Prop :=
  let u := x 3-f
  let v := x 4-f
  let X := fun i => capBase29 x (capRim0341 i)
  let E := x 0-x 1
  Split.StrictRimN (capBase29 x) u capRim0341 ∧
    Split.HiddenInTriangles (capBase29 x) u capRim0341 ∧
    (⟪E,u⟫ ≠ 0 ∨ ⟪E,v⟫ ≠ 0) ∧
    ∃ c : ZMod 4, (c = 1 ∨ c = 2) ∧ CapSplitStart X u v 3 c (-1) ∧
      let C := X c-x 1
      let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
      ⟪G,u⟫ ≠ 0 ∨ ⟪G,v⟫ ≠ 0

theorem capSandwichClosedFree29_of_0341_normal {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) (h : Cap0341Normal x f) : CapSandwichClosedFree29 x := by
  obtain ⟨hr,hh,hE,c,_,hs,hG⟩ := h
  exact capSandwichClosedFree29_of_splitStart hf 4 (Or.inl rfl) (by decide)
    capRim0341 (by decide) 3 c (-1) ⟨hr,hh,hs,hE,hG⟩

theorem CapSandwichHole29.no_0341_normal {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f : ℝ³} (hf : Cap29Foot x f) :
    ¬ Cap0341Normal x f :=
  fun hn => h.2 (capSandwichClosedFree29_of_0341_normal hf hn)

end Minimality.H29
