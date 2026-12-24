module

public import Simplicial.Family
public import MainTheorem
public import MinimalityExtra.SeptopertMirror
public import Minimality.Classify
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Noperts near the Septopert are in its family

`ofInt (sample 4)` are the vertices of the Septopert, labelled as in type 34.

`MinimalityExtra.septopertIsLocallyUnique` gives, near the Septopert, a passage or a copy of the solid that all six
permutations of the coordinates map to itself. Here the labels of such a copy are recovered: The isometry that
realizes a permutation preserves all distances between the points, so near the Septopert it permutes the labels as
an isometry of the Septopert does. Hence the copy is a member of the family.
-/

namespace Simplicial

/-- **Near the Septopert**: there is `ε > 0` such that every choice of seven points within `ε` of
the vertices of the Septopert is Rupert or similar to a member of the Septopert family. -/
def NearSeptopert : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 7 → ℝ³, (∀ i, ‖x i - ofInt (sample 4) i‖ < ε) →
    ¬ IsRupert (Finset.univ.image x) → InFamily (Finset.univ.image x)

namespace Near

/-- The vertices of the Septopert, as integers. -/
def S : Fin 7 → Fin 3 → ℤ :=
  ![![-7, 7, 7], ![7, -7, 7], ![7, 7, -7], ![3, -4, -4], ![-4, 3, -4], ![-4, -4, 3], ![7, 7, 7]]

/-- Their squared distances. -/
def D (i j : Fin 7) : ℤ := ∑ k, (S i k - S j k) ^ 2

theorem D_pos : ∀ i j, D i j = 0 → i = j := by decide

theorem D_first : ∀ p q, D p q = 392 → p.val < 3 := by decide

theorem D_second : ∀ p q, D p q = 98 → 3 ≤ p.val ∧ p.val < 6 := by decide

theorem D_apex : ∀ p q, D p q = 196 → p.val < 3 → q = 6 := by decide

theorem D_mate : ∀ p q, D p q = 342 → p.val < 3 → q.val = p.val + 3 := by decide

/-- The labels of the two triples. -/
def lo (i : Fin 3) : Fin 7 := ⟨i.val, by omega⟩

/-- The labels of the second triple. -/
def hi (i : Fin 3) : Fin 7 := ⟨i.val + 3, by omega⟩

theorem D_lo : ∀ i j, i ≠ j → D (lo i) (lo j) = 392 := by decide

theorem D_hi : ∀ i j, i ≠ j → D (hi i) (hi j) = 98 := by decide

theorem D_lo_apex : ∀ i, D (lo i) 6 = 196 := by decide

theorem D_lo_hi : ∀ i, D (lo i) (hi i) = 342 := by decide

/-- A map of the labels that preserves the distances permutes the first triple, does the same to the second one
and fixes the apex. -/
theorem labels (σ : Fin 7 → Fin 7) (h : ∀ i j, D (σ i) (σ j) = D i j) :
    ∃ α : Equiv.Perm (Fin 3), (∀ i, σ (lo i) = lo (α i)) ∧ (∀ i, σ (hi i) = hi (α i)) ∧ σ 6 = 6 := by
  have hlt : ∀ i, (σ (lo i)).val < 3 := fun i => by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := (by decide : ∀ i : Fin 3, ∃ j, i ≠ j) i
    exact D_first _ (σ (lo j)) ((h _ _).trans (D_lo i j hj))
  let f : Fin 3 → Fin 3 := fun i => ⟨(σ (lo i)).val, hlt i⟩
  have hf : ∀ i, σ (lo i) = lo (f i) := fun i => Fin.ext rfl
  have finj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := h (lo i) (lo j)
    rw [hf i, hf j, hij, D_lo i j hne] at h1
    have h0 : ∀ p, D p p = 0 := by decide
    rw [h0] at h1
    exact absurd h1 (by decide)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), hf, fun i => ?_, ?_⟩
  · have h1 := D_mate _ (σ (hi i)) ((h _ _).trans (D_lo_hi i)) (hlt i)
    exact Fin.ext h1
  · exact D_apex _ (σ 6) ((h _ _).trans (D_lo_apex 0)) (hlt 0)

set_option synthInstance.maxSize 512 in
/-- Two involutions of three letters that differ from each other and from the identity are conjugate to the
transpositions `01` and `12` by one permutation. -/
theorem conj_swaps : ∀ a b : Equiv.Perm (Fin 3), a * a = 1 → a ≠ 1 → b * b = 1 → b ≠ 1 → a ≠ b →
    ∃ τ : Equiv.Perm (Fin 3), τ * Equiv.swap 0 1 = a * τ ∧ τ * Equiv.swap 1 2 = b * τ := by
  decide

/-- The coordinates of a point permuted by `π`. -/
noncomputable def perm (π : Equiv.Perm (Fin 3)) (p : ℝ³) : ℝ³ := WithLp.toLp 2 (fun k => p (π k))

theorem norm_perm_sub (π : Equiv.Perm (Fin 3)) (p q : ℝ³) : ‖perm π p - perm π q‖ = ‖p - q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp π (fun k => ‖(p - q) k‖ ^ 2)

/-- The determinant of four of the points is positive near the Septopert. -/
theorem eventually_det4 : ∀ᶠ x : Fin 7 → ℝ³ in nhds (ofInt (sample 4)),
    0 < Minimality.det4 (x 0) (x 6) (x 1) (x 2) := by
  have hc : Continuous fun x : Fin 7 → ℝ³ => Minimality.det4 (x 0) (x 6) (x 1) (x 2) := by
    simp only [Minimality.Classify.det4_eq]
    fun_prop
  have h0 := orientedFaces_sample 4 (0, 6, 1) (by decide) 2 (by decide) (by decide) (by decide)
  exact hc.continuousAt.eventually (lt_mem_nhds h0)

theorem sample_apply (i : Fin 7) (k : Fin 3) : ofInt (sample 4) i k = (S i k : ℝ) := by
  fin_cases i <;> fin_cases k <;> simp [ofInt, sample, S]

theorem norm_sample (i j : Fin 7) : ‖ofInt (sample 4) i - ofInt (sample 4) j‖ ^ 2 = (D i j : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [D, sample_apply, sq_abs]

/-- Near the Septopert, two distances are different if they are different in the Septopert. -/
theorem eventually_dist : ∀ᶠ x : Fin 7 → ℝ³ in nhds (ofInt (sample 4)),
    ∀ i j k l, D i j ≠ D k l → ‖x i - x j‖ ≠ ‖x k - x l‖ := by
  simp only [Filter.eventually_all]
  intro i j k l h
  have hc : ∀ a b : Fin 7, Continuous fun x : Fin 7 → ℝ³ => ‖x a - x b‖ := fun a b => by fun_prop
  have h0 : ‖ofInt (sample 4) i - ofInt (sample 4) j‖ ≠ ‖ofInt (sample 4) k - ofInt (sample 4) l‖ := by
    intro e
    apply h
    have := congrArg (· ^ 2) e
    simp only [norm_sample] at this
    exact_mod_cast this
  exact ((hc i j).continuousAt.ne_iff_eventually_ne (hc k l).continuousAt).mp h0

/-- A copy of a solid near the Septopert that the permutations of the coordinates map to itself is a member of
the family. -/
theorem inFamily_of_symmetric {x : Fin 7 → ℝ³}
    (hdist : ∀ i j k l, D i j ≠ D k l → ‖x i - x j‖ ≠ ‖x k - x l‖)
    (hdet : 0 < Minimality.det4 (x 0) (x 6) (x 1) (x 2)) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³)
    (hg : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (x i) (π k) = g (x j) k) :
    InFamily (Finset.univ.image x) := by
  set y : Fin 7 → ℝ³ := fun i => g (x i) with hy
  have hgn : ∀ i j, ‖y i - y j‖ = ‖x i - x j‖ := fun i j => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact g.dist_map _ _
  have yinj : Function.Injective y := by
    intro i j hij
    apply D_pos
    by_contra h
    have h0 : D i i = 0 := by simp [D]
    refine hdist i j i i (by rw [h0]; exact h) ?_
    rw [← hgn i j, ← hgn i i, hij]
  -- each permutation of the coordinates permutes the labels
  have act : ∀ π : Equiv.Perm (Fin 3), ∃ α : Equiv.Perm (Fin 3),
      (∀ i, perm π (y (lo i)) = y (lo (α i))) ∧ (∀ i, perm π (y (hi i)) = y (hi (α i))) ∧
        perm π (y 6) = y 6 := by
    intro π
    choose σ hσ using hg π
    have hσ' : ∀ i, perm π (y i) = y (σ i) := fun i => by
      ext k; exact hσ i k
    have hD : ∀ i j, D (σ i) (σ j) = D i j := fun i j => by
      by_contra h
      refine hdist _ _ _ _ h ?_
      rw [← hgn, ← hgn, ← hσ', ← hσ', norm_perm_sub]
    obtain ⟨α, h1, h2, h3⟩ := labels σ hD
    exact ⟨α, fun i => by rw [hσ', h1], fun i => by rw [hσ', h2], by rw [hσ', h3]⟩
  -- a permutation that moves no label of the first triple would put four points into a plane
  have hcop : ∀ (π : Equiv.Perm (Fin 3)) (a b : Fin 3), a ≠ b → π a = b →
      ¬ ∀ i, perm π (y i) = y i := by
    intro π a b hab hπ hfix
    have hc : ∀ i, y i b = y i a := fun i => by
      have := congrArg (fun p : ℝ³ => p a) (hfix i)
      simpa [perm, hπ] using this
    have key : ∃ n : ℝ³, n ≠ 0 ∧ ∀ i, inner ℝ n (y i) = (0 : ℝ) := by
      refine ⟨EuclideanSpace.single a 1 - EuclideanSpace.single b 1, fun h => ?_, fun i => ?_⟩
      · have := congrArg (fun p : ℝ³ => p a) h
        simp [hab] at this
      · simp [inner_sub_left, EuclideanSpace.inner_single_left, hc i]
    obtain ⟨n, hn, hplane⟩ := key
    -- pull the normal back
    set L := g.linearIsometryEquiv with hL
    have hdiff : ∀ i, inner ℝ (L.symm n) (x i - x 0) = (0 : ℝ) := fun i => by
      have e : L (x i - x 0) = y i - y 0 := by
        have := g.map_vsub (x i) (x 0)
        simpa using this
      rw [← L.inner_map_map, L.apply_symm_apply, e, inner_sub_right, hplane, hplane, sub_self]
    have hm : L.symm n ≠ 0 := by simpa using hn
    have hdet3 : Minimality.det4 (x 0) (x 6) (x 1) (x 2) = 0 := by
      set m := L.symm n with hm'
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r k => (x (![6, 1, 2] r) - x 0) k
      have hM : M.det = 0 := by
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => m k, fun h => hm ?_, ?_⟩
        · ext k; exact congrFun h k
        · funext r
          have := hdiff (![6, 1, 2] r)
          rw [PiLp.inner_apply] at this
          simpa [M, Matrix.mulVec, dotProduct] using this
      rw [Minimality.Classify.det4_eq]
      rw [Matrix.det_fin_three] at hM
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, PiLp.sub_apply] at hM
      linear_combination hM
    exact hdet.ne' hdet3
  -- the two transpositions act on the labels as transpositions
  obtain ⟨a, a1, a2, a3⟩ := act (Equiv.swap 0 1)
  obtain ⟨b, b1, b2, b3⟩ := act (Equiv.swap 1 2)
  have invol : ∀ (c : Equiv.Perm (Fin 3)) (u v : Fin 3), u ≠ v →
      (∀ i, perm (Equiv.swap u v) (y (lo i)) = y (lo (c i))) →
      (∀ i, perm (Equiv.swap u v) (y (hi i)) = y (hi (c i))) →
      perm (Equiv.swap u v) (y 6) = y 6 → c * c = 1 ∧ c ≠ 1 := by
    intro c u v huv h1 h2 h3
    have pp : ∀ p, perm (Equiv.swap u v) (perm (Equiv.swap u v) p) = p := fun p => by
      ext k; simp [perm]
    refine ⟨Equiv.ext fun i => ?_, fun hc => ?_⟩
    · have := pp (y (lo i))
      rw [h1, h1] at this
      exact Fin.ext (congrArg Fin.val (yinj this) :)
    · refine hcop (Equiv.swap u v) u v huv (Equiv.swap_apply_left u v) fun i => ?_
      have : (∃ j, i = lo j) ∨ (∃ j, i = hi j) ∨ i = 6 :=
        (by decide : ∀ i : Fin 7, (∃ j, i = lo j) ∨ (∃ j, i = hi j) ∨ i = 6) i
      rcases this with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
      · rw [h1, hc]; rfl
      · rw [h2, hc]; rfl
      · exact h3
  obtain ⟨aa, a0⟩ := invol a 0 1 (by decide) a1 a2 a3
  obtain ⟨bb, b0⟩ := invol b 1 2 (by decide) b1 b2 b3
  have hab : a ≠ b := by
    intro hab
    refine hcop ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 2 0 (by decide) (by decide) fun i => ?_
    have comp : ∀ p, perm ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) p =
        perm (Equiv.swap 1 2) (perm (Equiv.swap 0 1) p) := fun p => rfl
    have pp : ∀ p, perm (Equiv.swap (1 : Fin 3) 2) (perm (Equiv.swap 1 2) p) = p := fun p => by
      ext k; simp [perm]
    have same : perm (Equiv.swap 0 1) (y i) = perm (Equiv.swap 1 2) (y i) := by
      have : (∃ j, i = lo j) ∨ (∃ j, i = hi j) ∨ i = 6 :=
        (by decide : ∀ i : Fin 7, (∃ j, i = lo j) ∨ (∃ j, i = hi j) ∨ i = 6) i
      rcases this with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
      · rw [a1, b1, hab]
      · rw [a2, b2, hab]
      · rw [a3, b3]
    rw [comp, same, pp]
  -- relabel
  obtain ⟨τ, t1, t2⟩ := conj_swaps a b aa a0 bb b0 hab
  have t1' : ∀ i, a (τ i) = τ (Equiv.swap 0 1 i) := fun i => (Equiv.congr_fun t1 i).symm
  have t2' : ∀ i, b (τ i) = τ (Equiv.swap 1 2 i) := fun i => (Equiv.congr_fun t2 i).symm
  have shape : ∀ z : Fin 3 → ℝ³, (∀ i, perm (Equiv.swap 0 1) (z i) = z (Equiv.swap 0 1 i)) →
      (∀ i, perm (Equiv.swap 1 2) (z i) = z (Equiv.swap 1 2 i)) →
      z 0 = !₂[z 0 0, z 0 1, z 0 1] ∧ z 1 = !₂[z 0 1, z 0 0, z 0 1] ∧
        z 2 = !₂[z 0 1, z 0 1, z 0 0] := by
    intro z h1 h2
    have e0 : z 0 2 = z 0 1 := by
      have := congrArg (fun p : ℝ³ => p 1) (h2 0)
      simpa [perm, Equiv.swap_apply_of_ne_of_ne] using this
    have e1 : z 1 = perm (Equiv.swap 0 1) (z 0) := by
      rw [h1, Equiv.swap_apply_left]
    have e2 : z 2 = perm (Equiv.swap 1 2) (z 1) := by
      rw [h2, Equiv.swap_apply_left]
    refine ⟨?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp [e0]
    · rw [e1]; ext k; fin_cases k <;> simp [perm, Equiv.swap_apply_of_ne_of_ne, e0]
    · rw [e2, e1]; ext k; fin_cases k <;> simp [perm, Equiv.swap_apply_of_ne_of_ne, e0]
  obtain ⟨p0, p1, p2⟩ := shape (fun i => y (lo (τ i))) (fun i => by rw [a1, t1'])
    (fun i => by rw [b1, t2'])
  obtain ⟨q0, q1, q2⟩ := shape (fun i => y (hi (τ i))) (fun i => by rw [a2, t1'])
    (fun i => by rw [b2, t2'])
  have h6 : y 6 = !₂[y 6 0, y 6 0, y 6 0] := by
    have e1 : y 6 1 = y 6 0 := by
      have := congrArg (fun p : ℝ³ => p 0) a3
      simpa [perm] using this
    have e2 : y 6 2 = y 6 0 := by
      have := congrArg (fun p : ℝ³ => p 1) b3
      simpa [perm, e1] using this
    ext k; fin_cases k <;> simp [e1, e2]
  let z : Fin 7 → ℝ³ := ![y (lo (τ 0)), y (lo (τ 1)), y (lo (τ 2)), y (hi (τ 0)), y (hi (τ 1)),
    y (hi (τ 2)), y 6]
  let t : Fin 5 → ℝ := ![y (lo (τ 0)) 0, y (lo (τ 0)) 1, y (hi (τ 0)) 0, y (hi (τ 0)) 1, y 6 0]
  have hz : z = c3vPoint t := by
    funext i
    fin_cases i
    exacts [p0, p1, p2, q0, q1, q2, h6]
  have himg : Finset.univ.image z = Finset.univ.image y := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      fin_cases i <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      have mem : ∀ j : Fin 7, z j ∈ Finset.univ.image z := fun j =>
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have l : ∀ j, y (lo (τ j)) = z (lo j) := fun j => by fin_cases j <;> rfl
      have u : ∀ j, y (hi (τ j)) = z (hi j) := fun j => by fin_cases j <;> rfl
      have : (∃ j, i = lo j) ∨ (∃ j, i = hi j) ∨ i = 6 :=
        (by decide : ∀ i : Fin 7, (∃ j, i = lo j) ∨ (∃ j, i = hi j) ∨ i = 6) i
      rcases this with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
      · rw [← τ.apply_symm_apply j, l]; exact mem _
      · rw [← τ.apply_symm_apply j, u]; exact mem _
      · exact mem 6
  refine ⟨t, g.symm, ?_⟩
  rw [c3vVerts, ← hz, himg, Finset.image_image]
  exact Finset.image_congr fun i _ => (g.symm_apply_apply (x i)).symm

end Near

/-- `NearSeptopert` holds. No value of `ε` is given. -/
theorem nearSeptopert : NearSeptopert := by
  obtain ⟨ε₁, h1, hsym⟩ := MinimalityExtra.septopertIsLocallyUnique
  obtain ⟨ε₂, h2, hball⟩ := Metric.eventually_nhds_iff.mp (Near.eventually_dist.and Near.eventually_det4)
  refine ⟨min ε₁ ε₂, lt_min h1 h2, fun x hx hR => ?_⟩
  have hx2 := hball (y := x) ((dist_pi_lt_iff h2).mpr fun i => by
    rw [dist_eq_norm]; exact (hx i).trans_le (min_le_right _ _))
  have e : ofInt (sample 4) = ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4],
      !₂[-4, 3, -4], !₂[-4, -4, 3], !₂[7, 7, 7]] := by
    funext i; ext k; fin_cases i <;> fin_cases k <;> simp [ofInt, sample]
  rcases hsym x (fun i => e ▸ (hx i).trans_le (min_le_left _ _)) with h | ⟨g, hg⟩
  · exact absurd h hR
  · exact Near.inFamily_of_symmetric hx2.1 hx2.2 g hg

end Simplicial

end
