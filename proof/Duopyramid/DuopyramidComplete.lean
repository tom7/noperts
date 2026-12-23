module

public import Duopyramid.DuopyramidNumeric
public import Duopyramid.DuopyramidStaticCover
public import Duopyramid.DuopyramidRigid

/-! Exhaustive numerical certificate for the two triples of three
nonempty row masks with a total of nine bits. -/
@[expose] public section
namespace TriangularDuopyramid.Packed

def Accounted (s : ℕ) :=
  ∀ x, Static.Inside s x → Static.Rigid s x →
    (Enum.det s ≠ 0 ∧ Holds (atPoint (box s) x)) ∨
    ∃ p : Linear, 0 < p.a ∧ x = Static.normalize p ∧ Static.annihilates s p ∧
      Static.classified s p

private theorem ordered {a b i : ℕ} (small : i < 2)
    (ha : Enum.Rows i a) (hb : Enum.Rows (3-i) b) :
    ∃ t u, Enum.Reach a b t u ∧ Accounted (Enum.encode t u) := by
  obtain ⟨t,u,reach,ht,hu,minT,minU⟩ := Enum.canonical ha hb
  refine ⟨t,u,reach,?_⟩
  have head : t ∈ Enum.heads i := List.mem_filter.mpr ⟨ht.mem,beq_iff_eq.mpr minT⟩
  have ok : ((Enum.stabilizer t).all fun g => decide (u ≤ Enum.act g u)) = true :=
    List.all_eq_true.mpr fun g hg => decide_eq_true (minU g hg)
  intro x ix rigid
  by_cases h : Enum.det (Enum.encode t u) = 0
  · right
    apply Static.static_point ix rigid
    apply Static.allStatic
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,?_⟩
    refine List.mem_flatMap.mpr ⟨t,head,?_⟩
    refine List.mem_filterMap.mpr ⟨u,hu.mem,?_⟩
    simp [ok,h]
  · left
    have good : Good (Enum.encode t u) := by
      apply covered
      refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,?_⟩
      refine List.mem_flatMap.mpr ⟨t,head,?_⟩
      refine List.mem_filterMap.mpr ⟨u,hu.mem,?_⟩
      simp [ok,h]
    rcases x with ⟨a,b,c,d⟩
    obtain ⟨rfl,h1,h2,h3,h4,h5,h6,h7,h8⟩ := ix
    exact ⟨h,good b c d h1 h2 h3 h4 h5 h6 h7 h8⟩

/-- No determinant or enumeration hypotheses. The geometric proof must
still interpret the score inequality and the three stationary types. -/
theorem all_supports {a b i j : ℕ} (ha : Enum.Rows i a) (hb : Enum.Rows j b)
    (total : i+j = 3) :
    ∃ t u, Enum.Reach a b t u ∧ Accounted (Enum.encode t u) := by
  by_cases small : i < 2
  · exact ordered small ha (by rw [show 3-i = j by omega]; exact hb)
  obtain ⟨t,u,r,h⟩ := ordered (show j < 2 by omega) hb
    (by rw [show 3-j = i by omega]; exact ha)
  exact ⟨t,u,(Enum.Reach.start.swap).trans r,h⟩

open Nuclear EdgeOn

/-- Use the real inequality from a covered cone without having to
identify the leaf. The remaining identities express the change from
contrast coordinates to the screen scores. -/
theorem Holds.dual {s : State} (hs : Holds s) (strict : bsq s.axis < hsq s.axis)
    {U : Columns} (hu : Probe U) (x y z : Scores)
    (geometry : ∀ v : Witness, 0 < v.norm →
      ∃ (h : Scores) (c : ℝ), 0 < c ∧ energy h = (v.norm : ℝ) ∧
        (energies s v.z).n = 6*c ∧ (energies s v.z).transverse = c*energy y ∧
        (energies s v.z).ordinary = c*(energy x + energy z) ∧
        (energies s v.z).along = c*(EdgeOn.dot x h ^ 2 + EdgeOn.dot z h ^ 2)) :
    EdgeOn.dot (U 0) x + 2*EdgeOn.dot (U 1) y + EdgeOn.dot (U 2) z ≤ 24 := by
  obtain ⟨v,hp,hr,order,hl,le⟩ := hs strict
  obtain ⟨h,c,hc,hn,den,ey,exz,proj⟩ := geometry v (by exact_mod_cast hl)
  rw [den,ey,exz,proj,← hn] at le
  apply Rank.cleared hu x y z h (hn.symm ▸ hl) hp (lt_of_lt_of_le hr order) hr order
  apply le_of_mul_le_mul_left _ hc
  linarith only [le]

/-- The stationary Gram check controls every real unit transverse
direction, with the scale and the two implicit √3 factors restored. -/
theorem Static.energy_bound {s : ℕ} {p : Linear} (h : Static.energyTest s p)
    (u v : ℝ) (unit : u^2 + v^2 = 1) :
    let g := fun j k => (Static.gram s p j k : ℝ)
    g 0 0 + 3*g 1 1 + g 2 2 + 3*g 3 3 +
      (u^2*g 0 0 + 2*u*v*Real.sqrt 3*g 0 1 + 3*v^2*g 1 1)
      ≤ 144*(p.a:ℝ)^2 := by
  let g := fun j k => (Static.gram s p j k : ℝ)
  let gap := 144*(p.a:ℝ)^2 - (g 0 0 + 3*g 1 1 + g 2 2 + 3*g 3 3)
  let a := gap - g 0 0
  let b := gap - 3*g 1 1
  let c := Real.sqrt 3*g 0 1
  have ha : 0 ≤ a := by unfold a gap g; exact_mod_cast h.1
  have hb : 0 ≤ b := by unfold b gap g; exact_mod_cast h.2.1
  have hc : c^2 ≤ a*b := by
    unfold c
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    unfold a b gap g
    exact_mod_cast h.2.2
  have psd : 2*u*v*c ≤ a*u^2 + b*v^2 := by
    by_contra! bad
    have pos : 0 ≤ a*u^2 + b*v^2 := by positivity
    linarith only [pow_lt_pow_left₀ bad pos (by decide : (2:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ 4*u^2*v^2 by positivity),
      sq_nonneg (a*u^2-b*v^2)]
  have e := congrArg (fun z => gap*z) unit
  dsimp only [a,b,c,gap,g] at psd e
  dsimp only
  linarith only [psd,e]

end TriangularDuopyramid.Packed
