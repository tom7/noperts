module

public import Minimality.Type29CapSplitTies

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology

namespace Minimality.H29

def capRim1532 : ZMod 4 → Fin 6 := ![1,5,3,2]

/-- At the split on edge 53 with pivot 1, the adjacent edge
determinants follow from strict convexity of the ring. -/
theorem capSplitRows1532 {x : Fin 7 → ℝ³} {w : ℝ³}
    (hr : Split.StrictRimN (capBase29 x) w capRim1532)
    (h5 : ⟪x 5-x 1,w⟫ < 0) (h3 : 0 < ⟪x 3-x 1,w⟫)
    (h2 : 0 < ⟪x 2-x 1,w⟫) (ho : Split.det3 (x 1-x 2) (x 3-x 5) w < 0) :
    Split.SplitRows (fun i => capBase29 x (capRim1532 i)) w 1 0 (-1) := by
  have hd0 : 0 < Split.det3 (x 5-x 1) (x 3-x 5) w := by
    rw [show Split.det3 (x 5-x 1) (x 3-x 5) w =
        Split.det3 (x 5-x 1) (x 3-x 1) w by simp only [Split.det3,PiLp.sub_apply]; ring]
    exact hr 3 0 (by decide) (by decide)
  have hd2 : Split.det3 (x 2-x 3) (x 3-x 5) w < 0 := by
    rw [show Split.det3 (x 2-x 3) (x 3-x 5) w =
        -Split.det3 (x 3-x 5) (x 2-x 5) w by simp only [Split.det3,PiLp.sub_apply]; ring]
    exact neg_neg_of_pos (hr 2 1 (by decide) (by decide))
  intro i j hi hj hjc
  have hcases : ∀ i j : ZMod 4, i ≠ 1 → (j = i ∨ j = i+1) → j ≠ 0 →
      (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) := by
    decide
  rcases hcases i j hi hj hjc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos h5 hd0)
  · exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg h3 hd2)
  · exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg h2 hd2)
  · exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg h2 ho)

/-- The 1532 guard at the foot normal. The slope of depth 5 relative
to 1 is evaluated on the ray toward vertex 4. -/
def Cap1532Normal (x : Fin 7 → ℝ³) (f : ℝ³) : Prop :=
  let u := x 3-f
  Split.StrictRimN (capBase29 x) u capRim1532 ∧
    Split.HiddenInTriangles (capBase29 x) u capRim1532 ∧
    ⟪x 5-x 1,x 4-f⟫ < 0 ∧ 0 < ⟪x 2-x 1,u⟫ ∧
    Split.det3 (x 1-x 2) (x 3-x 5) u < 0

/-- Open the 15 depth tie by moving from the foot normal toward vertex 4.
The split edge and level gap cannot vanish identically along this arc. -/
theorem capSandwichClosedFree29_of_1532_normal {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) (h : Cap1532Normal x f) : CapSandwichClosedFree29 x := by
  let u := x 3-f
  let v := x 4-f
  let d := v-u
  obtain ⟨hr,hh,h5,h2,hop⟩ := h
  have hz : ⟪x 5-x 1,u⟫ = 0 := (real_inner_comm _ _).trans hf.2.2
  have h3 : 0 < ⟪x 3-x 1,u⟫ := by
    have hu : u ≠ 0 := by
      intro he
      change 0 < ⟪x 2-x 1,u⟫ at h2
      simp [he] at h2
    obtain ⟨a,b,hab⟩ := hf.1
    have hrel : x 3-x 1 = u+a • (x 4-x 1)+b • (x 5-x 1) := by
      dsimp only [u]
      rw [hab]
      abel
    rw [hrel,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      (real_inner_comm _ _).trans hf.2.1,hz,mul_zero,mul_zero,add_zero,add_zero]
    exact real_inner_self_pos.mpr hu
  let E := x 3-x 5
  let C := x 1-x 5
  let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
  have hE : ⟪E,u⟫ ≠ 0 := by
    change ⟪x 3-x 5,u⟫ ≠ 0
    rw [show x 3-x 5 = (x 3-x 1)-(x 5-x 1) by abel,inner_sub_left,hz,sub_zero]
    exact h3.ne'
  have hG : ⟪G,u⟫ ≠ 0 ∨ ⟪G,v⟫ ≠ 0 := by
    by_cases hg : ⟪G,u⟫ = 0
    · right
      have hCu : ⟪C,u⟫ = 0 := by
        change ⟪x 1-x 5,u⟫ = 0
        rw [show x 1-x 5 = -(x 5-x 1) by abel,inner_neg_left,hz,neg_zero]
      have hCE : ⟪C,E⟫ = 0 := by
        simp only [G,inner_sub_left,real_inner_smul_left,hCu,mul_zero,zero_sub,neg_eq_zero] at hg
        exact (mul_eq_zero.mp hg).resolve_right hE
      have hCv : 0 < ⟪C,v⟫ := by
        change 0 < ⟪x 1-x 5,v⟫
        rw [show x 1-x 5 = -(x 5-x 1) by abel,inner_neg_left]
        exact neg_pos.mpr h5
      have hEE : 0 < ⟪E,E⟫ :=
        real_inner_self_pos.mpr (fun h0 => hE (by simp [h0]))
      simp only [G,inner_sub_left,real_inner_smul_left,hCE,zero_mul,sub_zero]
      exact (mul_pos hEE hCv).ne'
    · exact Or.inl hg
  have hRE := Split.strictRim_ev hr d
  have hHE := Split.Level.hidden_ev hh d
  have hl (n : ℝ³) (hn : 0 < ⟪n,u⟫) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪n,u+t • d⟫ :=
    Split.HEL.ev_pos_of_cont (g := fun t : ℝ => ⟪n,u+t • d⟫) (by fun_prop) (by simpa using hn)
  have hOE : ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.det3 (x 1-x 2) (x 3-x 5) (u+t • d) < 0 := by
    have H := Split.HEL.ev_pos_of_cont
      (g := fun t : ℝ => -Split.det3 (x 1-x 2) (x 3-x 5) (u+t • d))
      (by unfold Split.det3; fun_prop) (by simpa using hop)
    simpa only [neg_pos] using H
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      Split.HEL.ev_pos_of_cont (g := fun t : ℝ => 1-t) (by fun_prop) (by simp)] with t h0 h1
    exact ⟨h0,sub_pos.mp h1⟩
  obtain ⟨t,ht,hr',hh',h3',h2',hop'⟩ :=
    (hI.and (hRE.and (hHE.and ((hl (x 3-x 1) h3).and ((hl (x 2-x 1) h2).and hOE))))).exists
  have hw : capArcView u v t = u+t • d := by
    simp only [capArcView,d,sub_smul,smul_sub,one_smul]
    abel
  have h5' : ⟪x 5-x 1,u+t • d⟫ < 0 := by
    simpa only [inner_add_right,real_inner_smul_right,d,v,inner_sub_right,hz,sub_zero,zero_add]
      using mul_neg_of_pos_of_neg ht.1 h5
  have hi : Function.Injective capRim1532 := by decide
  apply capSandwichClosedFree29_of_arcSplitRows_on_tie hf
    (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1.le,ht.2.le⟩) 4 (Or.inl rfl)
    (by decide) capRim1532 1 0 (-1) hi
  exact ⟨hw ▸ hr',hw ▸ hh',hw ▸ capSplitRows1532 hr' h5' h3' h2' hop',Or.inl hE,hG⟩

theorem CapSandwichHole29.no_1532_normal {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f : ℝ³} (hf : Cap29Foot x f) :
    ¬ Cap1532Normal x f :=
  fun hn => h.2 (capSandwichClosedFree29_of_1532_normal hf hn)

end Minimality.H29
