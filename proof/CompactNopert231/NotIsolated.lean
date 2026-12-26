module

public import CompactNopert231.Final
public import Pipeline.Similar

@[expose] public section

/-!
# Nopert #231 is not an isolated nopert

Multiply seed 0 by `1 + t`: the distances between its images grow, those between the images of seed 1 stay. So the solid is not similar to the old one, but as long as the seeds are near the table, it is a
nopert.
-/

namespace CompactNopert231

open Nopert231 Filter Real
open scoped Topology

/-- A point that isn't on the axis moves when it is turned. -/
theorem turn_one_ne {p : ℝ³} (h : p 0 ≠ 0) : turn 0 p ≠ turn 1 p := by
  intro e
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  simp [turn] at e0 e1
  have hs := sin72_pos
  have hc := Real.sin_sq_add_cos_sq (2 * π / 5)
  have : p 0 * ((1 - cos (2 * π / 5)) ^ 2 + sin (2 * π / 5) ^ 2) = 0 := by
    linear_combination (1 - cos (2 * π / 5)) * e0 - sin (2 * π / 5) * e1
  exact h ((mul_eq_zero.mp this).resolve_right (by positivity))

/-- **None of the solids near #231 is an isolated nopert**: within every `ε` of it, vertex by vertex, there are noperts that are not similar to it. -/
theorem not_isolated_near {s : Fin 4 → ℝ³} (hs : ∀ j i, |s j i - seedVertex j i| < 1 / 10 ^ 13) {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : Fin 5 × Fin 4 → ℝ³, IsNopert (Finset.univ.image v') ∧ (∀ i, dist (v' i) (turn i.1 (s i.2)) < ε) ∧
      ¬ Noperts.Similar (Finset.univ.image v') (verts s) := by
  have x0 : s 0 0 ≠ 0 := fun h => by
    have := abs_lt.mp (hs 0 0)
    rw [h] at this
    simp only [seedVertex, Matrix.cons_val] at this
    push_cast at this
    linarith [this.1]
  have x1 : s 1 0 ≠ 0 := fun h => by
    have := abs_lt.mp (hs 1 0)
    rw [h] at this
    simp only [seedVertex, Matrix.cons_val] at this
    push_cast at this
    linarith [this.2]
  let u : Fin 5 × Fin 4 → ℝ³ := fun i => if i.2 = 0 then turn i.1 (s i.2) else 0
  refine Noperts.exists_nopert_not_similar_near (fun i : Fin 5 × Fin 4 => turn i.1 (s i.2)) u (0, 0) (1, 0) (0, 1) (1, 1) (turn_one_ne x1) (by simp [u]) (by simpa [u] using turn_one_ne x0)
    (isNopert fun j i => (hs j i).le).1 ?_ hε
  -- the seeds with the factor
  let s' : ℝ → Fin 4 → ℝ³ := fun t j => s j + t • if j = 0 then s j else 0
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j i, |s' t j i - seedVertex j i| < 1 / 10 ^ 13 := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => nhdsWithin_le_nhds ?_
    have hc : Continuous fun t : ℝ => |s' t j i - seedVertex j i| := by
      simp only [s', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fun_prop
    exact (hc.tendsto 0).eventually_lt_const (by simpa [s'] using hs j i)
  filter_upwards [h] with t ht
  have e : verts (s' t) = Finset.univ.image fun i : Fin 5 × Fin 4 => turn i.1 (s i.2) + t • u i := by
    refine Finset.image_congr fun i _ => ?_
    simp only [s', u]
    split
    · ext m; fin_cases m <;> simp [turn] <;> ring
    · simp
  exact e ▸ (isNopert fun j i => (ht j i).le).2

/-- **Nopert #231 is not an isolated nopert.** Within every `ε` of #231 (vertex by vertex) there are noperts that are not similar to it. -/
theorem not_isolated {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : Fin 5 × Fin 4 → ℝ³, IsNopert (Finset.univ.image v') ∧ (∀ i, dist (v' i) (turn i.1 (seed i.2)) < ε) ∧
      ¬ Noperts.Similar (Finset.univ.image v') nopert231 :=
  not_isolated_near (fun j i => (seed_close j i).trans_lt (by norm_num)) hε

end CompactNopert231

end

/-- info: 'CompactNopert231.not_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.not_isolated
