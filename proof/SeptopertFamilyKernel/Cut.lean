module

public import MathlibSubset
public import SeptopertFamilyKernel.Cone

/-!
# A cut of a cone in the kernel checker
-/

@[expose] public section

namespace NearSept.Kernel
open DoubleDescription NearSept.Cube

attribute [local instance] Classical.propDecidable

set_option exponentiation.threshold 3000

/-! ## The value of a form -/

/-- The digit `i` of a number in the base `2 ^ 16`. -/
def fd (D i : ℕ) : ℕ := (D >>> (16 * i)) % 65536

/-- The form with the number `D`. -/
def fm (D : ℕ) : V6 := ⟨(fd D 0 : ℤ) - 32768, (fd D 1 : ℤ) - 32768, (fd D 2 : ℤ) - 32768, (fd D 3 : ℤ) - 32768, (fd D 4 : ℤ) - 32768, (fd D 5 : ℤ) - 32768⟩

def fA (D : ℕ) : ℕ := 32768 + 2 ^ 192 * (fd D 5 + 2 ^ 192 * (fd D 4 + 2 ^ 192 * (fd D 3 + 2 ^ 192 * (fd D 2 + 2 ^ 192 * (fd D 1 + 2 ^ 192 * fd D 0)))))
def fY (D : ℕ) : ℕ := (fd D 0 + fd D 1 + fd D 2 + fd D 3 + fd D 4 + fd D 5 + 32768) * 1152921504606846976

theorem form_eq (D : ℕ) (k : ℕ → ℕ → ℕ → Bool) : ∃ G, form D k = k (fA D) (fY D) G := by
  have e : form D k = k ((((((((D.mod 65536).shiftLeft 1152).add ((fd D 1).shiftLeft 960)).add ((fd D 2).shiftLeft 768)).add
      ((fd D 3).shiftLeft 576)).add ((fd D 4).shiftLeft 384)).add ((fd D 5).shiftLeft 192)).add 32768)
      (((((((D.mod 65536).add (fd D 1)).add (fd D 2)).add (fd D 3)).add (fd D 4)).add (fd D 5) |>.add 32768).mul 1152921504606846976)
      (D.shiftRight 96) := by
    unfold form
    simp only [fN_eq]
    rfl
  have h0 : D.mod 65536 = fd D 0 := by rw [fd, Nat.mul_zero, Nat.shiftRight_zero]; rfl
  have sh : ∀ a b : ℕ, a.shiftLeft b = a * 2 ^ b := Nat.shiftLeft_eq
  have ad : ∀ a b : ℕ, a.add b = a + b := fun _ _ => rfl
  have mu : ∀ a b : ℕ, a.mul b = a * b := fun _ _ => rfl
  refine ⟨D.shiftRight 96, ?_⟩
  rw [e, h0]
  simp only [sh, ad, mu, fA, fY]
  congr 1
  ring

theorem nest_lt {a b n : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ n) : a + 2 ^ 192 * b < 2 ^ (192 + n) := by
  rw [pow_add]
  calc _ < 2 ^ 192 * (b + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem conv (B p0 p1 p2 p3 p4 p5 p6 a b c d e f g : ℕ) :
    (p0 + B * (p1 + B * (p2 + B * (p3 + B * (p4 + B * (p5 + B * p6)))))) * (g + B * (f + B * (e + B * (d + B * (c + B * (b + B * a)))))) =
    B ^ 6 * (B * ((p1 * a + p2 * b + p3 * c + p4 * d + p5 * e + p6 * f) + B * ((p2 * a + p3 * b + p4 * c + p5 * d + p6 * e) +
      B * ((p3 * a + p4 * b + p5 * c + p6 * d) + B * ((p4 * a + p5 * b + p6 * c) + B * ((p5 * a + p6 * b) + B * (p6 * a)))))) +
      (p0 * a + p1 * b + p2 * c + p3 * d + p4 * e + p5 * f + p6 * g)) +
    (p0 * g + B * ((p0 * f + p1 * g) + B * ((p0 * e + p1 * f + p2 * g) + B * ((p0 * d + p1 * e + p2 * f + p3 * g) +
      B * ((p0 * c + p1 * d + p2 * e + p3 * f + p4 * g) + B * (p0 * b + p1 * c + p2 * d + p3 * e + p4 * f + p5 * g)))))) := by ring

theorem vl_eq {K : List V6} {r : Ra} (h : GR K r) (D : ℕ) : vl (fA D) (fY D) r = (fm D).dot (rv r) := by
  have hp := expand h.lt
  have hf : ∀ i, fd D i < 2 ^ 16 := fun i => Nat.mod_lt _ (by norm_num)
  have m : ∀ i < 7, ∀ j, dg r.p i * fd D j < 2 ^ 78 := fun i hi j => by
    have := Nat.mul_lt_mul'' (h.dig i hi) (hf j)
    rwa [← pow_add] at this
  have m' : ∀ i < 7, dg r.p i * 32768 < 2 ^ 78 := fun i hi => by have := h.dig i hi; omega
  have hs := h.sum
  unfold vl
  have key : (r.p * fA D) >>> 1152 % 2 ^ 192 = dg r.p 0 * fd D 0 + dg r.p 1 * fd D 1 + dg r.p 2 * fd D 2 + dg r.p 3 * fd D 3 +
      dg r.p 4 * fd D 4 + dg r.p 5 * fd D 5 + dg r.p 6 * 32768 := by
    have m0 := m 0 (by omega); have m1 := m 1 (by omega); have m2 := m 2 (by omega); have m3 := m 3 (by omega)
    have m4 := m 4 (by omega); have m5 := m 5 (by omega)
    have n0 := m' 0 (by omega); have n1 := m' 1 (by omega); have n2 := m' 2 (by omega); have n3 := m' 3 (by omega)
    have n4 := m' 4 (by omega); have n5 := m' 5 (by omega); have n6 := m' 6 (by omega)
    have e : (2 : ℕ) ^ 1152 = (2 ^ 192) ^ 6 := by rw [← pow_mul]
    have hp' := congrArg (· * fA D) hp
    rw [hp', fA, conv, Nat.shiftRight_eq_div_pow, e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    · have := m0 0; have := m1 1; have := m2 2; have := m3 3; have := m4 4; have := m5 5
      omega
    · have e2 : ((2 : ℕ) ^ 192) ^ 6 = 2 ^ (192 + (192 + (192 + (192 + (192 + 192))))) :=
        (pow_mul 2 192 6).symm.trans (congrArg (fun n : ℕ => 2 ^ n) (by norm_num))
      rw [e2]
      clear hp e hp'
      refine nest_lt ?_ (nest_lt ?_ (nest_lt ?_ (nest_lt ?_ (nest_lt ?_ ?_))))
      · exact n0.trans (by norm_num)
      · have := m0 5; omega
      · have := m0 4; have := m1 5; omega
      · have := m0 3; have := m1 4; have := m2 5; omega
      · have := m0 2; have := m1 3; have := m2 4; have := m3 5; omega
      · have := m0 1; have := m1 2; have := m2 3; have := m3 4; have := m4 5; omega
  rw [key]
  simp only [fm, rv, V6.dot, crd, fY] at hs ⊢
  push_cast
  linear_combination 32768 * hs

/-! ## One side of the cut -/

/-- `r` is the ray between `p` and `q`, on the hyperplane `a = 0`. -/
def NewR (a : V6) (p q r : Ra) : Prop := ∃ g : ℕ, 0 < g ∧
  (∀ k < 6, (g : ℤ) * crd r k = -(a.dot (rv q)) * crd p k + a.dot (rv p) * crd q k) ∧ r.p < 2 ^ 1344 ∧ (∀ i < 7, dg r.p i < 2 ^ 62) ∧
    crd r 0 + crd r 1 + crd r 2 + crd r 3 + crd r 4 + crd r 5 + crd r 6 = 0 ∧
    |crd r 0| + |crd r 1| + |crd r 2| + |crd r 3| + |crd r 4| + |crd r 5| ≤ r.s ∧ r.n = (p.n ||| q.n) * 2

theorem NewR.vec {a : V6} {p q r : Ra} (h : NewR a p q r) : ∃ c : ℝ, 0 < c ∧ (rv r).vec = c • mix a.form (rv p).vec (rv q).vec := by
  obtain ⟨g, h0, h, -⟩ := h
  have h0' : (0 : ℝ) < g := by exact_mod_cast h0
  refine ⟨(g : ℝ)⁻¹, by positivity, ?_⟩
  rw [eq_inv_smul_iff₀ h0'.ne']
  have E : ∀ k < 6, (g : ℝ) * crd r k = -(a.dot (rv q) : ℝ) * crd p k + a.dot (rv p) * crd q k := fun k hk => by exact_mod_cast h k hk
  funext i
  simp only [mix, V6.form_vec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  generalize a.dot (rv p) = α at E ⊢
  generalize a.dot (rv q) = β at E ⊢
  fin_cases i <;> simp [V6.vec, rv]
  · linarith [E 0 (by omega)]
  · linarith [E 1 (by omega)]
  · linarith [E 2 (by omega)]
  · linarith [E 3 (by omega)]
  · linarith [E 4 (by omega)]
  · linarith [E 5 (by omega)]

/-- The ray `r` with the digit for a new row. -/
def old (a : V6) (r : Ra) : Ra := ⟨r.p, r.s, r.n * 2 + if a.dot (rv r) = 0 then 0 else 1⟩

theorem nz_cons (a : V6) (K : List V6) (v : V6) : nz (a :: K) v = nz K v * 2 + if a.dot v = 0 then 0 else 1 := by
  rw [nz, digits, Nat.bit_val, ← nz]
  by_cases h : a.dot v = 0 <;> simp [h, mul_comm]

theorem side_good {K : List V6} {R R' : List Ra} (hG : GoodK K R) {a : V6}
    (hirr : ∀ r ∈ R, ∀ s ∈ R, Below (forms K) (rv r).vec (rv s).vec → Below (forms K) (rv s).vec (rv r).vec)
    (h1 : ∀ r ∈ R', (∃ s ∈ R, 0 ≤ a.dot (rv s) ∧ r = old a s) ∨ ∃ p ∈ R, ∃ q ∈ R, 0 < a.dot (rv p) ∧ a.dot (rv q) < 0 ∧ NewR a p q r)
    (h2 : ∀ s ∈ R, 0 ≤ a.dot (rv s) → old a s ∈ R')
    (h3 : ∀ p ∈ R, ∀ q ∈ R, 0 < a.dot (rv p) → a.dot (rv q) < 0 →
      (∀ k ∈ R, Below (forms K) (rv p).vec (rv k).vec ∨ Below (forms K) (rv q).vec (rv k).vec ∨ ¬(k.n ||| (p.n ||| q.n) = p.n ||| q.n)) →
      ∃ r ∈ R', NewR a p q r) : GoodK (a :: K) R' := by
  have hsat : ∀ r ∈ R, Sat (forms K) (rv r).vec := fun r hr => hG.gen.sat _ ⟨r, hr, rfl⟩
  have pos : ∀ r : Ra, 0 < a.form (rv r).vec ↔ 0 < a.dot (rv r) := fun r => by rw [V6.form_vec]; norm_cast
  have neg : ∀ r : Ra, a.form (rv r).vec < 0 ↔ a.dot (rv r) < 0 := fun r => by rw [V6.form_vec]; norm_cast
  constructor
  · rw [forms_cons]
    refine hG.gen.clip ?_ ?_ ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ h
      exact hirr r hr s hs h
    · rintro _ ⟨r, hr, rfl⟩
      rw [sat_insert]
      rcases h1 r hr with ⟨s, hs, h0, rfl⟩ | ⟨p, hp, q, hq, h4, h5, h⟩
      · exact ⟨by rw [V6.form_vec]; exact_mod_cast h0, hsat s hs⟩
      · obtain ⟨c, hc, e⟩ := h.vec
        rw [e]
        refine ⟨by rw [map_smul, mix_zero, smul_zero], fun h hh => ?_⟩
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg hc.le (mix_sat (hsat p hp) (hsat q hq) ((pos p).mpr h4) ((neg q).mpr h5) h hh)
    · rintro _ ⟨r, hr, rfl⟩ h0
      rw [V6.form_vec] at h0
      exact ⟨_, h2 r hr (by exact_mod_cast h0), rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h4 h5 hadj
      suffices H : _ by
        obtain ⟨r, hr, h⟩ := h3 p hp q hq ((pos p).mp h4) ((neg q).mp h5) H
        obtain ⟨c, hc, e⟩ := h.vec
        exact ⟨c, hc, r, hr, e⟩
      intro k hk
      · by_cases h6 : k.n ||| (p.n ||| q.n) = p.n ||| q.n
        · refine (hadj _ ⟨k, hk, rfl⟩ fun f hf e e' => ?_).imp (·.1) (.inl ·.1)
          obtain ⟨h, hh, rfl⟩ := mem_forms.mp hf
          rw [(hG.good k hk).n, (hG.good p hp).n, (hG.good q hq).n, nz, nz, nz, digits_lor, digits_sub] at h6
          rw [V6.form_vec] at e e' ⊢
          have := h6 h hh
          norm_cast at e e' ⊢
          simp only [e, e', ne_eq, not_true_eq_false, decide_false, Bool.or_self, decide_eq_true_eq] at this
          by_contra H; exact absurd (this H) (by decide)
        · exact .inr (.inr h6)
  · intro r hr
    rcases h1 r hr with ⟨s, hs, h0, rfl⟩ | ⟨p, hp, q, hq, h4, h5, h⟩
    · have g := hG.good s hs
      exact ⟨g.lt, g.dig, g.sum, g.s, by rw [nz_cons, old, g.n]; rfl⟩
    · obtain ⟨c, hc, e⟩ := h.vec
      obtain ⟨-, -, -, k1, k2, k3, k4, k5⟩ := h
      refine ⟨k1, k2, k3, k4, ?_⟩
      have h0 : a.dot (rv r) = 0 := by
        have : a.form (rv r).vec = 0 := by rw [e, map_smul, mix_zero, smul_zero]
        rw [V6.form_vec] at this
        exact_mod_cast this
      rw [k5, nz_cons, h0, (hG.good p hp).n, (hG.good q hq).n, nz, nz, nz, digits_lor, ite_eq_left rfl, add_zero]
      congr 1
      refine digits_inj.mpr fun h hh => ?_
      have t := mix_tight (hsat p hp) (hsat q hq) ((pos p).mpr h4) ((neg q).mpr h5) (mem_forms.mpr ⟨h, hh, rfl⟩)
      have t' : h.dot (rv r) = 0 ↔ h.dot (rv p) = 0 ∧ h.dot (rv q) = 0 := by
        have t2 : h.form (rv r).vec = 0 ↔ h.form (mix a.form (rv p).vec (rv q).vec) = 0 := by
          rw [e, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc.ne']
        rw [t, V6.form_vec, V6.form_vec, V6.form_vec] at t2
        exact_mod_cast t2
      by_cases e1 : h.dot (rv p) = 0 <;> by_cases e2 : h.dot (rv q) = 0 <;> simp [t', e1, e2]

theorem dot_neg (a v : V6) : a.neg.dot v = -a.dot v := by simp only [V6.dot, V6.neg]; ring

theorem place_inj {d k l : ℕ} (h : (d + 1) * k + d = (d + 1) * l + d) : k = l :=
  Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (Nat.add_right_cancel h)

/-! ## The cut -/


/-- **A cut.** The lists of rays for the two parts generate the two cones. -/
theorem cut_spec {K : List V6} {R : List Ra} (hG : GoodK K R) {D : ℕ} {s t : List Ra → Bool} (h : cut D K.length R s t = true) :
    (∃ R', s R' = true ∧ GoodK ((fm D).neg :: K) R') ∧ ∃ R', t R' = true ∧ GoodK (fm D :: K) R' := by
  unfold cut at h
  obtain ⟨G, hf⟩ := form_eq D _
  rw [hf] at h
  obtain ⟨P, N, Z, h, hP, hN, hZ⟩ := scan_spec R _ _ _ _ _ _ h
  simp only [List.not_mem_nil, false_or, zero_add, pow_zero, one_mul, fN_eq, spread_eq, Bool.and_eq_true] at h hP hN hZ
  have hn : ∀ r ∈ R, r.n < 2 ^ K.length := fun r hr => (hG.good r hr).n ▸ nz_lt _ _
  have hv : ∀ r ∈ R, vl (fA D) (fY D) r = (fm D).dot (rv r) := fun r hr => vl_eq (hG.good r hr) D
  have hsub : ∀ r ∈ R, ∀ s ∈ R, s.n ||| r.n = r.n ↔ Below (forms K) (rv r).vec (rv s).vec := fun r hr s hs => by
    rw [(hG.good r hr).n, (hG.good s hs).n, nz_sub]
  generalize K.length = d at h hP hN hZ hn
  have hAt : ∀ i, At 0 d R i → i.r ∈ R ∧ ∃ k, ∃ hk : k < R.length, i.r = R[k] ∧ i.e = (d + 1) * k + d := by
    rintro i ⟨k, hk, e, e'⟩
    exact ⟨e ▸ List.getElem_mem hk, k, hk, e, by rw [e', zero_add]⟩
  have elt : ∀ i, At 0 d R i → i.e < (d + 1) * R.length := fun i hi => by
    obtain ⟨-, k, hk, -, e⟩ := hAt i hi
    have := Nat.mul_le_mul_left (d + 1) (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this
    omega
  have hL : ∀ x ∈ N ++ (P ++ Z), At 0 d R x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact ((hN x).mp hx).1
    · exact ((hP x).mp hx).1
    · exact ((hZ x).mp hx).1
  have hpos : ∀ k (hk : k < R.length), 0 < (fm D).dot (rv R[k]) → ∃ i ∈ P, i.r = R[k] ∧ i.e = (d + 1) * k + d := fun k hk h0 => by
    rw [← hv _ (List.getElem_mem hk)] at h0
    exact ⟨⟨R[k], (vl (fA D) (fY D) R[k]).toNat, (d + 1) * k + d⟩, (hP _).mpr ⟨⟨k, hk, rfl, by rw [zero_add]⟩, by simpa using h0,
      by simp only; omega⟩, rfl, rfl⟩
  have hneg : ∀ k (hk : k < R.length), (fm D).dot (rv R[k]) < 0 → ∃ i ∈ N, i.r = R[k] ∧ i.e = (d + 1) * k + d := fun k hk h0 => by
    rw [← hv _ (List.getElem_mem hk)] at h0
    exact ⟨⟨R[k], (-vl (fA D) (fY D) R[k]).toNat, (d + 1) * k + d⟩, (hN _).mpr ⟨⟨k, hk, rfl, by rw [zero_add]⟩, by simp only; omega,
      by simp only; omega⟩, rfl, rfl⟩
  have hzero : ∀ k (hk : k < R.length), (fm D).dot (rv R[k]) = 0 → ∃ i ∈ Z, i.r = R[k] ∧ i.e = (d + 1) * k + d := fun k hk h0 => by
    rw [← hv _ (List.getElem_mem hk)] at h0
    exact ⟨⟨R[k], 0, (d + 1) * k + d⟩, (hZ _).mpr ⟨⟨k, hk, rfl, by rw [zero_add]⟩, rfl, h0⟩, rfl, rfl⟩
  have vP : ∀ i ∈ P, i.r ∈ R ∧ (fm D).dot (rv i.r) = i.x ∧ 0 < i.x := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := (hP i).mp hi
    exact ⟨(hAt i h1).1, by rw [← hv _ (hAt i h1).1, h3], h2⟩
  have vN : ∀ i ∈ N, i.r ∈ R ∧ (fm D).dot (rv i.r) = -i.x ∧ 0 < i.x := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := (hN i).mp hi
    exact ⟨(hAt i h1).1, by rw [← hv _ (hAt i h1).1, h3], h2⟩
  have vZ : ∀ i ∈ Z, i.r ∈ R ∧ (fm D).dot (rv i.r) = 0 := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := (hZ i).mp hi
    exact ⟨(hAt i h1).1, by rw [← hv _ (hAt i h1).1, h3]⟩
  obtain ⟨h1, h2⟩ := h
  change irr _ ⟨pk ((d + 1) * R.length + 1) (fun i => i.r.n) N + 2 ^ (((d + 1) * R.length + 1) * N.length) * pk ((d + 1) * R.length + 1) (fun i => i.r.n) P +
      2 ^ (((d + 1) * R.length + 1) * N.length + ((d + 1) * R.length + 1) * P.length) * pk ((d + 1) * R.length + 1) (fun i => i.r.n) Z,
    pk ((d + 1) * R.length + 1) (fun i => 2 ^ i.e) N + 2 ^ (((d + 1) * R.length + 1) * N.length) * pk ((d + 1) * R.length + 1) (fun i => 2 ^ i.e) P +
      2 ^ (((d + 1) * R.length + 1) * N.length + ((d + 1) * R.length + 1) * P.length) * pk ((d + 1) * R.length + 1) (fun i => 2 ^ i.e) Z,
    pk ((d + 1) * R.length + 1) (fun _ => 1) N + 2 ^ (((d + 1) * R.length + 1) * N.length) * pk ((d + 1) * R.length + 1) (fun _ => 1) P +
      2 ^ (((d + 1) * R.length + 1) * N.length + ((d + 1) * R.length + 1) * P.length) * pk ((d + 1) * R.length + 1) (fun _ => 1) Z⟩ = true at h1
  have app : ∀ f : An → ℕ, pk ((d + 1) * R.length + 1) f N + 2 ^ (((d + 1) * R.length + 1) * N.length) * pk ((d + 1) * R.length + 1) f P +
      2 ^ (((d + 1) * R.length + 1) * N.length + ((d + 1) * R.length + 1) * P.length) * pk ((d + 1) * R.length + 1) f Z =
      pk ((d + 1) * R.length + 1) f (N ++ (P ++ Z)) := fun f => by rw [pk_append, pk_append, pow_add]; ring
  rw [app, app, app] at h1
  have h1 := Nat.eq_of_beq_eq_true h1
  have hT : 2 ^ ((d + 1) * R.length) < 2 ^ ((d + 1) * R.length + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p2 : ∀ x, At 0 d R x → 2 ^ x.e < 2 ^ ((d + 1) * R.length) := fun x hx => Nat.pow_lt_pow_right (by norm_num) (elt x hx)
  rw [find_eq (v := fun i => i.r.n) hn (fun x hx => hn _ (hAt x (hL x hx)).1)] at h1
  have h3 := pk_inj (fun x _ => fnd_lt.trans hT) (fun x hx => (p2 x (hL x hx)).trans hT) h1
  -- the rays in the smallest face of a ray
  have h4 : ∀ x ∈ N ++ (P ++ Z), ∀ k (hk : k < R.length), R[k].n ||| x.r.n = x.r.n ↔ (d + 1) * k + d = x.e := fun x hx k hk => by
    rw [← fnd_bit hk, h3 x hx, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  have all : ∀ k (hk : k < R.length), ∃ i ∈ N ++ (P ++ Z), i.r = R[k] ∧ i.e = (d + 1) * k + d := fun k hk => by
    simp only [List.mem_append]
    rcases lt_trichotomy ((fm D).dot (rv R[k])) 0 with h0 | h0 | h0
    · obtain ⟨i, hi, h⟩ := hneg k hk h0; exact ⟨i, .inl hi, h⟩
    · obtain ⟨i, hi, h⟩ := hzero k hk h0; exact ⟨i, .inr (.inr hi), h⟩
    · obtain ⟨i, hi, h⟩ := hpos k hk h0; exact ⟨i, .inr (.inl hi), h⟩
  have hirr : ∀ r ∈ R, ∀ s ∈ R, Below (forms K) (rv r).vec (rv s).vec → Below (forms K) (rv s).vec (rv r).vec := by
    intro r hr s hs hb
    rw [← hsub r hr s hs] at hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨i, hi, e, e'⟩ := all k hk
    rw [← e, h4 i hi l hl, e'] at hb
    cases place_inj hb
    exact fun _ _ h => h
  -- the new rays
  let w : An → An → ℕ := fun i x => (2 ^ ((d + 1) * R.length) - (fnd d R (x.r.n ||| i.r.n) ^^^ (2 ^ i.e + 2 ^ x.e))) &&& 2 ^ ((d + 1) * R.length)
  have ne : ∀ i ∈ P, ∀ x ∈ N, i.e ≠ x.e := fun i hi x hx e => by
    obtain ⟨-, k, hk, e1, e2⟩ := hAt i ((hP i).mp hi).1
    obtain ⟨-, l, hl, e3, e4⟩ := hAt x ((hN x).mp hx).1
    rw [e2, e4] at e
    cases place_inj e
    have h5 := (vP i hi).2; have h6 := (vN x hx).2
    rw [e1] at h5; rw [e3] at h6
    omega
  have sum_lt : ∀ i ∈ P, ∀ x ∈ N, 2 ^ i.e + 2 ^ x.e < 2 ^ ((d + 1) * R.length) := fun i hi x hx => by
    rw [two_pow_or (ne i hi x hx)]
    exact Nat.or_lt_two_pow (p2 i ((hP i).mp hi).1) (p2 x ((hN x).mp hx).1)
  obtain ⟨A, h5, -, h6, h7⟩ := news_spec (w := w) P [] G (fun i hi => by
    change (pk ((d + 1) * R.length + 1) (fun _ => 1) N <<< ((d + 1) * R.length) - (Ds.find _ (pk ((d + 1) * R.length + 1) (fun _ => 1) N) (pk ((d + 1) * R.length + 1) (fun i => i.r.n) N |||
      i.r.n * pk ((d + 1) * R.length + 1) (fun _ => 1) N) ^^^ (pk ((d + 1) * R.length + 1) (fun _ => 1) N <<< i.e +
      pk ((d + 1) * R.length + 1) (fun i => 2 ^ i.e) N))) &&& pk ((d + 1) * R.length + 1) (fun _ => 1) N <<< ((d + 1) * R.length) = _
    have hd : 2 ^ d ≤ 2 ^ ((d + 1) * R.length) := Nat.pow_le_pow_right (by norm_num) (by have := elt i ((hP i).mp hi).1; have := (hAt i ((hP i).mp hi).1).2; obtain ⟨k, hk, -, e⟩ := this; have : 0 ≤ (d + 1) * k := Nat.zero_le _; omega)
    have hni := hn _ (vP i hi).1
    have hnx : ∀ x ∈ N, x.r.n < 2 ^ d := fun x hx => hn _ (vN x hx).1
    have hf : ∀ x ∈ N, fnd d R (x.r.n ||| i.r.n) ^^^ (2 ^ i.e + 2 ^ x.e) < 2 ^ ((d + 1) * R.length) := fun x hx => Nat.xor_lt_two_pow fnd_lt (sum_lt i hi x hx)
    rw [pk_mul i.r.n, pk_lor (fun x hx => by have := hnx x hx; omega) (fun x hx => by omega)]
    simp only [mul_one]
    rw [find_eq hn (fun x hx => Nat.or_lt_two_pow (hnx x hx) hni), Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ i.e), mul_comm _ (2 ^ ((d + 1) * R.length)),
      pk_mul, pk_mul, pk_add]
    simp only [mul_one]
    rw [pk_xor (fun x hx => fnd_lt.trans hT) (fun x hx => (sum_lt i hi x hx).trans hT), pk_sub (fun x hx => (hf x hx).le),
      pk_land (fun x hx => by omega) (fun _ _ => hT)])
    (fun i hi x hx => Nat.and_lt_two_pow _ hT) h2
  simp only [List.not_mem_nil, false_or] at h6
  simp only [Bool.and_eq_true] at h5
  have hw : ∀ i ∈ P, ∀ x ∈ N, (∀ k ∈ R, Below (forms K) (rv i.r).vec (rv k).vec ∨ Below (forms K) (rv x.r).vec (rv k).vec ∨
      ¬(k.n ||| (i.r.n ||| x.r.n) = i.r.n ||| x.r.n)) → w i x ≠ 0 := fun i hi x hx H => by
    have mi : i ∈ N ++ (P ++ Z) := by simp [hi]
    have mx : x ∈ N ++ (P ++ Z) := by simp [hx]
    have e : fnd d R (x.r.n ||| i.r.n) = 2 ^ i.e + 2 ^ x.e := by
      refine fnd_two (ne i hi x hx) (fun k hk => ?_) ?_ ?_
      · rw [← h4 i mi k hk, ← h4 x mx k hk]
        constructor
        · intro h8
          rcases H _ (List.getElem_mem hk) with h9 | h9 | h9
          · exact .inl ((hsub _ (vP i hi).1 _ (List.getElem_mem hk)).mpr h9)
          · exact .inr ((hsub _ (vN x hx).1 _ (List.getElem_mem hk)).mpr h9)
          · exact absurd (by rwa [Nat.or_comm i.r.n]) h9
        · rintro (h8 | h8)
          · rw [Nat.or_comm x.r.n, ← Nat.or_assoc, h8]
          · rw [← Nat.or_assoc, h8]
      · obtain ⟨-, k, hk, -, e⟩ := hAt i (hL i mi); exact ⟨k, hk, e.symm⟩
      · obtain ⟨-, k, hk, -, e⟩ := hAt x (hL x mx); exact ⟨k, hk, e.symm⟩
    simp only [w, e, Nat.xor_self, Nat.sub_zero, Nat.and_self]
    exact (Nat.two_pow_pos _).ne'
  have new : ∀ i ∈ P, ∀ x ∈ N, ∀ r, IsNew i x r → NewR (fm D) i.r x.r r ∧ NewR (fm D).neg x.r i.r r := fun i hi x hx r hr => by
    obtain ⟨g, k0, k1, k2, k3, k4, k5, k6⟩ := hr.spec (hG.good _ (vP i hi).1) (hG.good _ (vN x hx).1)
    refine ⟨⟨g, k0, fun k hk => ?_, k2, k3, k4, k5, k6⟩, ⟨g, k0, fun k hk => ?_, k2, k3, k4, k5, by rw [k6, Nat.or_comm]⟩⟩
    · rw [k1 k hk, (vP i hi).2.1, (vN x hx).2.1]; ring
    · rw [k1 k hk, dot_neg, dot_neg, (vP i hi).2.1, (vN x hx).2.1]; ring
  constructor
  · obtain ⟨A₁, k1, k2⟩ := push_spec _ _ h5.1
    obtain ⟨A₂, k3, k4⟩ := push_spec _ _ k1
    refine ⟨A₂, k3, side_good hG hirr (fun r hr => ?_) (fun s hs h0 => ?_) (fun p hp q hq hp0 hq0 H => ?_)⟩
    · rw [k4, k2] at hr
      rcases hr with (hr | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, x, hx, hr⟩ := h6 r hr
        exact .inr ⟨x.r, (vN x hx).1, i.r, (vP i hi).1, by rw [dot_neg]; have := (vN x hx).2; omega, by rw [dot_neg]; have := (vP i hi).2; omega,
          (new i hi x hx r hr).2⟩
      · obtain ⟨m1, m2, m3⟩ := vN i hi
        exact .inl ⟨i.r, m1, by rw [dot_neg]; omega, by rw [old, dot_neg, ite_eq_right (by omega)]⟩
      · obtain ⟨m1, m2⟩ := vZ i hi
        exact .inl ⟨i.r, m1, by rw [dot_neg]; omega, by rw [old, dot_neg, ite_eq_left (by omega)]⟩
    · rw [dot_neg] at h0
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [k4, k2, old, dot_neg]
      rcases eq_or_lt_of_le h0 with h0 | h0
      · obtain ⟨i, hi, e, -⟩ := hzero k hk (by omega)
        exact .inr ⟨i, hi, by rw [e, ite_eq_left (by omega)]⟩
      · obtain ⟨i, hi, e, -⟩ := hneg k hk (by omega)
        exact .inl (.inr ⟨i, hi, by rw [e, ite_eq_right (by omega)]⟩)
    · rw [dot_neg] at hp0 hq0
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨x, hx, e, -⟩ := hneg k hk (by omega)
      obtain ⟨i, hi, e', -⟩ := hpos l hl (by omega)
      rw [← e, ← e'] at H ⊢
      obtain ⟨r, hr, h8⟩ := h7 i hi x hx (hw i hi x hx fun k hk => by have := H k hk; rw [Nat.or_comm i.r.n]; tauto)
      exact ⟨r, by rw [k4, k2]; exact .inl (.inl hr), (new i hi x hx r h8).2⟩
  · obtain ⟨A₁, k1, k2⟩ := push_spec _ _ h5.2
    obtain ⟨A₂, k3, k4⟩ := push_spec _ _ k1
    refine ⟨A₂, k3, side_good hG hirr (fun r hr => ?_) (fun s hs h0 => ?_) (fun p hp q hq hp0 hq0 H => ?_)⟩
    · rw [k4, k2] at hr
      rcases hr with (hr | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, x, hx, hr⟩ := h6 r hr
        exact .inr ⟨i.r, (vP i hi).1, x.r, (vN x hx).1, by have := (vP i hi).2; omega, by have := (vN x hx).2; omega, (new i hi x hx r hr).1⟩
      · obtain ⟨m1, m2, m3⟩ := vP i hi
        exact .inl ⟨i.r, m1, by omega, by rw [old, ite_eq_right (by omega)]⟩
      · obtain ⟨m1, m2⟩ := vZ i hi
        exact .inl ⟨i.r, m1, by omega, by rw [old, ite_eq_left (by omega)]⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [k4, k2, old]
      rcases eq_or_lt_of_le h0 with h0 | h0
      · obtain ⟨i, hi, e, -⟩ := hzero k hk (by omega)
        exact .inr ⟨i, hi, by rw [e, ite_eq_left (by omega)]⟩
      · obtain ⟨i, hi, e, -⟩ := hpos k hk (by omega)
        exact .inl (.inr ⟨i, hi, by rw [e, ite_eq_right (by omega)]⟩)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨i, hi, e, -⟩ := hpos k hk (by omega)
      obtain ⟨x, hx, e', -⟩ := hneg l hl (by omega)
      rw [← e, ← e'] at H ⊢
      obtain ⟨r, hr, h8⟩ := h7 i hi x hx (hw i hi x hx H)
      exact ⟨r, by rw [k4, k2]; exact .inl (.inl hr), (new i hi x hx r h8).1⟩

end NearSept.Kernel
