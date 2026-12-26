module

public import MathlibSubset
public import SeptopertFamilyWithin.Rows
public import SeptopertFamilyWithin.Cone

/-!
# The test of a leaf

If a rule passes, its rows have the meaning `Means`: they are the numbers of the polynomials `rowP`, for all sides of the outline.  If the test of a ray passes,
the velocities to the inside of all sides are at least `κ` times the length of the ray, for all solids of the box (`leaf_spec`).
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube MvPolynomial

/-! ## The sides -/

/-- The factors of the displacement. -/
def Sides.dis (S : Sides) : Fin 6 → Df := ![S.a, S.b, S.c, S.d, S.e, S.f]

theorem pushDis_spec {n : D3} {S : Sides} {k : Df → Df → Df → Df → Df → Df → Bool} : ∀ {c : ℕ}, pushDis n S c k = true →
    ∃ a b c' d e f, k a b c' d e f = true ∧ ∀ q, zz (![a, b, c', d, e, f] q) = zz (S.dis q) + 2 ^ S.t * dt (z3 n) (mv q c)
  | 0, h | 3, h | 6, h | _ + 7, h => ⟨_, _, _, _, _, _, h, fun q => by fin_cases q <;> simp [Sides.dis, mv, dt]⟩
  | 1, h | 2, h | 4, h | 5, h => by
    simp only [pushDis, fD_eq] at h
    exact ⟨_, _, _, _, _, _, h, fun q => by fin_cases q <;> simp [Sides.dis, mv, dt, z3, zz_add, zz_at, zz_neg]⟩

/-- The bound for the terms of higher order at a side; `v` is the length of the side in the picture, and `S` are the speeds. -/
def kap (W : D3) (M : Mem) (x y z : ℕ) (S : List ℕ) (s : Tr) : ℕ :=
  ((x.mul (rootUp (W.cross (D3.sub (vx (vertsL M) s.b).c (vx (vertsL M) s.a).c)).sq)).add (y.mul (nth 0 S s.c))).add z

/-- The numbers for a list of sides. -/
structure SidesOf (M : Mem) (w : Fin 3 → ℤ) (N : ℤ) (κ : Tr → ℕ) (L : List Tr) (R : Sides) : Prop where
  t : R.t = 11264 * L.length
  dis : ∀ q, zz (R.dis q) = pack (disP M w N q) L
  rot : z3 R.r = fun i => pack (fun s => rotP M w s i) L
  tra : z3 R.n = fun i => pack (fun s => traP M w s i) L
  κ : (R.κ : ℤ) = pack (fun s => C (κ s : ℤ) * (one * (one * one))) L

theorem kap_step (K k o t : ℕ) : ((K.add ((k.mul (o.mul (o.mul o))).shiftLeft t) : ℕ) : ℤ) = K + 2 ^ t * (k * (o * (o * o))) := by
  simp only [Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq']; rw [Nat.shiftLeft_eq]; push_cast; ring

theorem sides_spec {M : Mem} {w : Fin 3 → ℤ} {W : D3} (hW : z3 W = w) {o : ℕ} (ho : (o : ℤ) = num one) {N x y z : ℕ} {S : List ℕ} : ∀ {L : List Tr} {k : Sides → Bool}, (∀ s ∈ L, s.Ok) →
    sides W (vertsL M) ⟨N.mul (o.mul o), 0⟩ ⟨Nat.mul (2 ^ 27) o, 0⟩ (o.mul (o.mul o)) x y z S L k = true →
    ∃ R, k R = true ∧ (∀ s ∈ L, kap W M x y z S s ≤ 2 ^ 80) ∧ SidesOf M w N (kap W M x y z S) L R
  | [], k, _, h => ⟨_, h, fun _ h => absurd h List.not_mem_nil, rfl, fun q => by fin_cases q <;> rfl, by funext i; fin_cases i <;> rfl,
      by funext i; fin_cases i <;> rfl, rfl⟩
  | s :: L, k, hL, h => by
    obtain ⟨hs, h2⟩ := List.forall_mem_cons.mp hL
    obtain ⟨R, h, hκ, H⟩ := sides_spec hW ho h2 h
    simp only [fN_eq, fD3_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    obtain ⟨a, b, c, d, e, f, h, hd⟩ := pushDis_spec h
    have hn := z3_nrm (M := M) hW hs
    have hc := (vx_verts M (fin7 s.c)).2
    rw [fin7_val hs.1] at hc
    refine ⟨_, h, List.forall_mem_cons.mpr ⟨Nat.le_of_ble_eq_true h1, hκ⟩, ?_, fun q => ?_, ?_, ?_, ?_⟩
    · change R.t + 11264 = _
      rw [H.t, List.length_cons]; ring
    · refine (hd q).trans ?_
      rw [pack, H.dis, H.t, z3_smul, hn, disP, map_dt]
      congr 3
      · funext i
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, map_mul, num_C, ← ho, zz_nat]
        push_cast [Nat.mul_eq]; ring
      · funext i; exact (num_C _).symm
    · rw [z3_add, z3_at, z3_cross, hn, hc, H.rot, H.t]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pack, rotP]
      rw [← map_crs]
    · rw [z3_add, z3_at, z3_smul, hn, H.tra, H.t]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pack, traP, map_mul, num_C]
      rw [← ho, zz_nat]
      push_cast [Nat.mul_eq]; ring
    · refine (kap_step _ _ _ _).trans ?_
      rw [pack, map_mul, map_mul, map_mul, num_C, ← ho, ← H.κ, H.t]; rfl

/-! ## The rows -/

/-- The six numbers for the coordinates of the displacement. -/
def Rows.co (R : Rows) : Fin 6 → ℕ := ![R.a, R.b, R.c, R.d, R.e, R.f]

/-- What the rows of a rule stand for. -/
structure Means (M : Mem) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Mo) (κ : Tr → ℕ) (L : List Tr) (R : Rows) : Prop where
  h : R.h = marks L.length
  κ : (R.κ : ℤ) = pack (fun s => C (κ s : ℤ) * (one * (one * one))) L
  co : ∀ q, (R.co q : ℤ) = R.g + pack (rowP M w N m q) L
  t : R.t = (R.a + R.b + R.c + R.d + R.e + R.f + R.g) * 2 ^ 60

theorem pack_dt {α : Type} (u : Fin 3 → Pol) (v : α → Fin 3 → Pol) (L : List α) :
    dt (fun i => num (u i)) (fun i => pack (fun s => v s i) L) = pack (fun s => dt u (v s)) L := by
  simp only [dt, pack_add, pack_mul]

theorem pack_rowP (M : Mem) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Mo) (q : Fin 6) (L : List Tr) : pack (rowP M w N m q) L = pack (disP M w N q) L +
    dt (fun i => num (om m q i)) (fun i => pack (fun s => rotP M w s i) L) + dt (fun i => num (ta m q i)) (fun i => pack (fun s => traP M w s i) L) := by
  rw [pack_dt, pack_dt, ← pack_add, ← pack_add]; rfl

theorem row_spec {g : ℕ} {S : Sides} {d : Df} {m : Mo} {k : ℕ → Bool} (h : row bas g S d m k = true) :
    ∃ r : ℕ, k r = true ∧ (r : ℤ) = g + (zz d + dt (fun i => num (![m.x.pol, m.y.pol, m.z.pol] i)) (z3 S.r) + dt (fun i => num (![m.u.pol, m.v.pol, m.w.pol] i)) (z3 S.n)) := by
  simp only [row, fD3_eq, fD_eq, fN_eq, Bool.and_eq_true] at h
  refine ⟨_, h.2, ?_⟩
  have h1 := Nat.le_of_ble_eq_true h.1
  have e : ∀ a b c : Af, z3 ⟨a.pack bas, b.pack bas, c.pack bas⟩ = fun i => num (![a.pol, b.pol, c.pol] i) := fun a b c => by
    funext i; fin_cases i <;> simp [z3, zz_pack]
  rw [← e, ← e, ← zz_dot, ← zz_dot, ← zz_add, ← zz_add, zz]
  simp only [Nat.sub_eq, Nat.add_eq] at h1 ⊢
  push_cast [h1]; ring

theorem rows_spec {M : Mem} {w : Fin 3 → ℤ} {N : ℤ} {κ : Tr → ℕ} {L : List Tr} {S : Sides} (H : SidesOf M w N κ L S) {k : Rows → Bool} {m : Fin 6 → Mo}
    (h : rows bas (marks L.length) S [m 0, m 1, m 2, m 3, m 4, m 5] k = true) : ∃ R, k R = true ∧ Means M w N m κ L R := by
  simp only [rows, fN_eq] at h
  obtain ⟨a, h, ha⟩ := row_spec h
  obtain ⟨b, h, hb⟩ := row_spec h
  obtain ⟨c, h, hc⟩ := row_spec h
  obtain ⟨d, h, hd⟩ := row_spec h
  obtain ⟨e, h, he⟩ := row_spec h
  obtain ⟨f, h, hf⟩ := row_spec h
  refine ⟨_, h, rfl, H.κ, fun q => ?_, rfl⟩
  rw [pack_rowP, ← H.rot, ← H.tra, ← H.dis]
  fin_cases q
  exacts [ha, hb, hc, hd, he, hf]

/-! ## The rays -/

section
variable {M : Mem} {w : Fin 3 → ℤ} {N : ℤ} {m : Fin 6 → Mo} {κ : Tr → ℕ} {L : List Tr} (hM : SmallM M) (hw : ∀ i, |w i| ≤ 2 ^ 14) (hN : |N| ≤ 2 ^ 42)
  (hm : ∀ q, (m q).Small) (hκ : ∀ s ∈ L, κ s ≤ 2 ^ 80) {R : Rows} (H : Means M w N m κ L R)
include hM hw hN hm hκ H

/-- **The test of the rays.** -/
theorem leaf_spec {K : List V6} : ∀ {l : List Ra}, (∀ r ∈ l, GR K r) → leaf R l = true → ∀ r ∈ l, ∀ s ∈ L, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) →
    (κ s : ℝ) * r.s ≤ ∑ q : Fin 6, (crd r q : ℝ) * val t (rowP M w N m q s)
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | r :: l, hG, h => by
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.mp hG
    simp only [leaf, fN_eq, Bool.and_eq_true] at h
    obtain ⟨a0, ⟨a1, a2⟩, a3⟩ := h
    refine List.forall_mem_cons.mpr ⟨fun s hs t ht => ?_, leaf_spec g2 a3⟩
    have c0 : (r.s : ℤ) ≤ 2 ^ 68 := by exact_mod_cast Nat.le_of_ble_eq_true a0
    have c1 : ∑ q : Fin 6, |crd r q| ≤ r.s := (Fin.sum_univ_six _).trans_le g1.s
    have bd : ∀ s ∈ L, Bd 3 (2 ^ 175 - 1) (∑ q : Fin 6, C (crd r q) * rowP M w N m q s + C (-(r.s : ℤ)) * (C (κ s : ℤ) * (one * (one * one)))) := fun s hs => by
      have b1 := Bd.sum (s := Finset.univ) fun (q : Fin 6) _ => (bd_rowP hM hw hN hm q s).smul (crd r q)
      have b2 := ((bd_one.mul (bd_one.mul bd_one)).smul (κ s : ℤ)).smul (-(r.s : ℤ))
      refine (b1.add b2).mono ?_
      have k1 : (κ s : ℤ) ≤ 2 ^ 80 := by exact_mod_cast hκ s hs
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul c0 (mul_le_mul_of_nonneg_right k1 (show (0 : ℤ) ≤ 8 * (8 * 8) by norm_num)) (by positivity) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right (c1.trans c0) (show (0 : ℤ) ≤ 2 ^ 106 by norm_num)
      rw [← Finset.sum_mul]
      norm_num at this h1 ⊢
      linarith
    have key := pack_nonneg (by norm_num) (by norm_num) bd (V := _) ?_ (H.h ▸ Nat.eq_of_beq_eq_true a2) ht s hs
    · simp only [map_add, map_sum, map_mul, val_C, val_one] at key
      push_cast at key
      linarith
    · have hd : ∀ i, (dg r.p i : ℤ) = crd r i + 2 ^ 60 := fun i => by simp [crd]
      have a4 := Nat.le_of_ble_eq_true a1
      have es := g1.sum
      have e0 := H.co 0; have e1 := H.co 1; have e2 := H.co 2; have e3 := H.co 3; have e4 := H.co 4; have e5 := H.co 5
      simp only [Rows.co] at e0 e1 e2 e3 e4 e5
      simp at e0 e1 e2 e3 e4 e5
      have ps : ∀ s, ∑ q : Fin 6, C (crd r q) * rowP M w N m q s = C (crd r 0) * rowP M w N m 0 s + C (crd r 1) * rowP M w N m 1 s +
        C (crd r 2) * rowP M w N m 2 s + C (crd r 3) * rowP M w N m 3 s + C (crd r 4) * rowP M w N m 4 s + C (crd r 5) * rowP M w N m 5 s := fun s => Fin.sum_univ_six _
      simp only [ps, pack_add, pack_mul, num_C, ← H.κ]
      rw [H.t] at a4 ⊢
      simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at a4 ⊢
      rw [Nat.cast_sub a4]
      push_cast [hd, e0, e1, e2, e3, e4, e5]
      linear_combination (R.g : ℤ) * es
end

end NearSept.Within
