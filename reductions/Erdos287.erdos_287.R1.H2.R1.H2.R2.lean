import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1

/-!
Rational unit-fraction reconstruction, top-half prime-power exclusion, arbitrary-cofactor
prime-pole elimination, Mersenne and Fermat center composite rigidity, forced neighbor halo
expansion, and finite split at e = 100 (denominators below 2^102) for Erdos287.erdos_287.R1.H2.R1.H2 (reduction R2).
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R2

open Finset

private theorem not_dvd_lcm_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (B : Finset ℕ)
    (hb : ∀ d ∈ B, ¬ p ^ a ∣ d) : ¬ p ^ a ∣ B.lcm id := by
  induction B using Finset.induction_on with
  | empty =>
      simpa using (show ¬ p ^ a ∣ 1 by
        intro h
        have hle := Nat.le_of_dvd Nat.one_pos h
        exact (not_lt_of_ge hle) (one_lt_pow' hp.one_lt ha.ne'))
  | @insert d B _ ih =>
      have hx := hb d (mem_insert_self d B)
      have hy := ih (fun i hi => hb i (mem_insert_of_mem hi))
      let y := B.lcm id
      have dx : d ≠ 0 := fun h => hx (by simp [h])
      have dy : y ≠ 0 := fun h => hy (show p ^ a ∣ y by simp [h])
      rw [Finset.lcm_insert, id_eq]
      change ¬ p ^ a ∣ Nat.lcm d y
      change ¬ p ^ a ∣ y at hy
      rw [hp.pow_dvd_iff_le_factorization dx] at hx
      rw [hp.pow_dvd_iff_le_factorization dy] at hy
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero dx dy), Nat.factorization_lcm dx dy]
      change ¬ a ≤ max (d.factorization p) (y.factorization p)
      omega

private theorem lcm_pos_of_pos (B : Finset ℕ) (hpos : ∀ d ∈ B, 0 < d) : 0 < B.lcm id := by
  induction B using Finset.induction_on with
  | empty => decide
  | @insert d B _ ih =>
      rw [Finset.lcm_insert, id_eq]
      exact Nat.lcm_pos (hpos d (mem_insert_self d B))
        (ih (fun i hi => hpos i (mem_insert_of_mem hi)))

private theorem dvd_others_rat {T : Finset ℕ} (hpos : ∀ d ∈ T, 0 < d)
    (hsum : ∑ d ∈ T, (1 : ℚ) / (d : ℚ) = 1) {x : ℕ} (hx : x ∈ T) :
    x ∣ (T.erase x).lcm id := by
  let B := T.erase x
  let L := B.lcm id
  have hsplit : (1 : ℚ) / (x : ℚ) + (∑ d ∈ B, (1 : ℚ) / (d : ℚ)) = 1 :=
    (Finset.add_sum_erase T (fun d : ℕ => (1 : ℚ) / (d : ℚ)) hx).trans hsum
  have hclear : L + x * (∑ d ∈ B, L / d) = x * L := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    have h := congrArg (fun z : ℚ => (x : ℚ) * (L : ℚ) * z) hsplit
    rw [mul_add, mul_one, mul_assoc, mul_comm (L : ℚ), ← mul_assoc,
      mul_one_div, div_self (by exact_mod_cast (hpos x hx).ne'), one_mul] at h
    rw [← h, add_right_inj, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := dvd_lcm hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (hpos d (mem_of_mem_erase hd)).ne')]
    ring
  have ht : x ∣ L + x * (∑ d ∈ B, L / d) := hclear ▸ dvd_mul_right x L
  exact (Nat.dvd_add_left (dvd_mul_right x _)).mp ht

private theorem top_half_prime_pow_not_mem {T : Finset ℕ} {q p a : ℕ}
    (hbounds : ∀ t ∈ T, 2 ≤ t ∧ t < 4 * q)
    (hsum : ∑ t ∈ T, (1 : ℚ) / (t : ℚ) = 1)
    (hp : p.Prime) (ha : 1 ≤ a) (hlo : 2 * q ≤ p ^ a) :
    p ^ a ∉ T := by
  intro hx
  have hpos : ∀ t ∈ T, 0 < t := fun t ht => by
    have := (hbounds t ht).1
    omega
  have hdvd := dvd_others_rat hpos hsum hx
  refine not_dvd_lcm_pow hp (by omega) (T.erase (p ^ a)) ?_ hdvd
  intro d hd
  have hdT : d ∈ T := mem_of_mem_erase hd
  have hne : d ≠ p ^ a := ne_of_mem_erase hd
  obtain ⟨hd2, hd4⟩ := hbounds d hdT
  rintro ⟨j, rfl⟩
  by_cases hj2 : 2 ≤ j
  · have hmul := Nat.mul_le_mul_left (p ^ a) hj2
    omega
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp at hd2
    · simp at hne

private theorem prime_pole_exclusion {T : Finset ℕ} {M p m : ℕ}
    (hbounds : ∀ t ∈ T, 1 ≤ t ∧ t ≤ M)
    (hsum : ∑ t ∈ T, (1 : ℚ) / (t : ℚ) = 1)
    (hp : p.Prime) (hm : M / p ≤ m)
    (hpole : (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p) :
    ∀ t ∈ T, ¬ p ∣ t := by
  intro t₀ ht₀ hpt₀
  obtain ⟨ht₀1, ht₀M⟩ := hbounds t₀ ht₀
  have hp_le_M : p ≤ M := (Nat.le_of_dvd (by omega) hpt₀).trans ht₀M
  have hm1 : 1 ≤ m := by
    have h1div : 1 ≤ M / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hp_le_M)
    omega
  let J := Finset.Icc 1 m
  let D := J.lcm id
  let Tp := T.filter (fun t => p ∣ t)
  let Tn := T.filter (fun t => ¬ p ∣ t)
  let L := Tn.lcm id
  have hD_pos : 0 < D := lcm_pos_of_pos J (fun j hj => (Finset.mem_Icc.mp hj).1)
  have hL_pos : 0 < L := lcm_pos_of_pos Tn (fun u hu => (hbounds u (Finset.mem_filter.mp hu).1).1)
  have hnpL : ¬ p ∣ L := by
    have h1 := not_dvd_lcm_pow hp Nat.one_pos Tn (fun u hu => by
      simpa using (Finset.mem_filter.mp hu).2)
    simpa using h1
  have hunion : Tp ∪ Tn = T := by
    ext x
    simp only [Tp, Tn, mem_union, mem_filter]
    by_cases hpx : p ∣ x <;> simp [hpx]
  have hdisj : Disjoint Tp Tn := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
  have hTp_mem_J : ∀ t ∈ Tp, t / p ∈ J := by
    intro t ht
    have htf := Finset.mem_filter.mp ht
    obtain ⟨ht1, htM⟩ := hbounds t htf.1
    have hmul := Nat.mul_div_cancel' htf.2
    have hlo : 1 ≤ t / p := by
      rcases Nat.eq_zero_or_pos (t / p) with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · exact hpos
    have hhi : t / p ≤ m := (Nat.div_le_div_right htM).trans hm
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have hclear : L * (∑ t ∈ Tp, D / (t / p)) + p * (∑ u ∈ Tn, (D * L) / u) = p * (D * L) := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    have hsplit : (∑ t ∈ Tp, (1 : ℚ) / (t : ℚ)) + (∑ u ∈ Tn, (1 : ℚ) / (u : ℚ)) = 1 := by
      rw [← Finset.sum_union hdisj, hunion]
      exact hsum
    have hmul := congrArg (fun z : ℚ => ((p : ℚ) * ((D : ℚ) * (L : ℚ))) * z) hsplit
    rw [mul_add, mul_one] at hmul
    rw [← hmul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      have htf := Finset.mem_filter.mp ht
      have ht_pos : 0 < t := (hbounds t htf.1).1
      have hj_dvd_D : t / p ∣ D := dvd_lcm (hTp_mem_J t ht)
      have htp_pos : 0 < t / p := (Finset.mem_Icc.mp (hTp_mem_J t ht)).1
      rw [Nat.cast_div hj_dvd_D (by exact_mod_cast htp_pos.ne')]
      have ht_eq : (t : ℚ) = (p : ℚ) * ((t / p : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' htf.2).symm
      have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      have htp_ne : ((t / p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast htp_pos.ne'
      rw [ht_eq]
      field_simp [hp_ne, htp_ne]
    · refine sum_congr rfl fun u hu => ?_
      have huf := Finset.mem_filter.mp hu
      have hu_pos : 0 < u := (hbounds u huf.1).1
      have hu_dvd_DL : u ∣ D * L := dvd_mul_of_dvd_right (dvd_lcm hu) D
      rw [Nat.cast_div hu_dvd_DL (by exact_mod_cast hu_pos.ne')]
      have hu_ne : (u : ℚ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      field_simp [hu_ne]
      push_cast
      ring
  have hp_dvd_mul : p ∣ L * (∑ t ∈ Tp, D / (t / p)) := by
    have h1 : p ∣ L * (∑ t ∈ Tp, D / (t / p)) + p * (∑ u ∈ Tn, (D * L) / u) :=
      hclear ▸ dvd_mul_right p (D * L)
    exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h1
  have hp_dvd_S : p ∣ ∑ t ∈ Tp, D / (t / p) :=
    (hp.dvd_mul.mp hp_dvd_mul).resolve_left hnpL
  let S := ∑ t ∈ Tp, D / (t / p)
  have ht₀_Tp : t₀ ∈ Tp := Finset.mem_filter.mpr ⟨ht₀, hpt₀⟩
  have hS_pos : 0 < S := by
    have hj₀_dvd : t₀ / p ∣ D := dvd_lcm (hTp_mem_J t₀ ht₀_Tp)
    have hj₀_le : t₀ / p ≤ D := Nat.le_of_dvd hD_pos hj₀_dvd
    have hj₀_pos : 0 < t₀ / p := (Finset.mem_Icc.mp (hTp_mem_J t₀ ht₀_Tp)).1
    have hterm_pos : 0 < D / (t₀ / p) := Nat.div_pos hj₀_le hj₀_pos
    have hterm_le : D / (t₀ / p) ≤ S :=
      Finset.single_le_sum (f := fun t => D / (t / p)) (fun _ _ => Nat.zero_le _) ht₀_Tp
    omega
  have hS_lt : S < p := by
    have hinj : ∀ a ∈ Tp, ∀ b ∈ Tp, a / p = b / p → a = b := by
      intro a ha b hb heq
      have hpa := (Finset.mem_filter.mp ha).2
      have hpb := (Finset.mem_filter.mp hb).2
      calc
        a = p * (a / p) := (Nat.mul_div_cancel' hpa).symm
        _ = p * (b / p) := by rw [heq]
        _ = b := Nat.mul_div_cancel' hpb
    have himg_sub : Tp.image (fun t => t / p) ⊆ J := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
      exact hTp_mem_J t ht
    have hS_eq : S = ∑ j ∈ Tp.image (fun t => t / p), D / j :=
      (Finset.sum_image hinj).symm
    have hS_le : S ≤ ∑ j ∈ J, D / j := by
      rw [hS_eq]
      exact Finset.sum_le_sum_of_subset himg_sub
    exact lt_of_le_of_lt hS_le hpole
  exact (not_lt_of_ge (Nat.le_of_dvd hS_pos hp_dvd_S)) hS_lt

private theorem halo_expansion {T O : Finset ℕ} {q : ℕ}
    (hq1 : 1 ≤ q) (hqT : q ∈ T) (h3qT : 3 * q ∈ T)
    (hcov : ∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x + 1 ∈ T)
    (hO_ne : O.Nonempty) (hO : ∀ y ∈ O, q < y ∧ y < 3 * q ∧ y ∉ T) :
    O.card + 1 ≤ ((Finset.Icc q (3 * q)).filter (fun x => x + 1 ∈ O ∨ x - 1 ∈ O)).card ∧
    ((Finset.Icc q (3 * q)).filter (fun x => x + 1 ∈ O ∨ x - 1 ∈ O)) ⊆ T := by
  let Halo := (Finset.Icc q (3 * q)).filter (fun x => x + 1 ∈ O ∨ x - 1 ∈ O)
  have hsub : Halo ⊆ T := by
    intro x hx
    have hxf := Finset.mem_filter.mp hx
    have hxb := Finset.mem_Icc.mp hxf.1
    rcases hxf.2 with hplus | hminus
    · obtain ⟨_, hylt, hyT⟩ := hO (x + 1) hplus
      exact (hcov q hqT (3 * q) h3qT x hxb.1 (by omega)).resolve_right hyT
    · obtain ⟨hygt, _, hyT⟩ := hO (x - 1) hminus
      have h1 := hcov q hqT (3 * q) h3qT (x - 1) (by omega) (by omega)
      rw [show x - 1 + 1 = x by omega] at h1
      exact h1.resolve_left hyT
  let y₀ := O.min' hO_ne
  have hy₀ : y₀ ∈ O := Finset.min'_mem O hO_ne
  obtain ⟨hy₀_lo, hy₀_hi, _⟩ := hO y₀ hy₀
  let R_sh := O.image (fun y => y + 1)
  have hR_sub : R_sh ⊆ Halo := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hylo, hyhi, _⟩ := hO y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ?_⟩
    simpa using hy
  have hy₀_pred_mem : y₀ - 1 ∈ Halo := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ?_⟩
    rw [show y₀ - 1 + 1 = y₀ by omega]
    exact hy₀
  have hy₀_pred_not : y₀ - 1 ∉ R_sh := by
    intro hmem
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hmem
    have hmin_le : y₀ ≤ y := Finset.min'_le O y hy
    omega
  have hins_sub : insert (y₀ - 1) R_sh ⊆ Halo :=
    Finset.insert_subset_iff.mpr ⟨hy₀_pred_mem, hR_sub⟩
  have hR_card : R_sh.card = O.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ h => by omega)
  have hins_card : (insert (y₀ - 1) R_sh).card = O.card + 1 := by
    rw [← hR_card]
    simp [hy₀_pred_not]
  exact ⟨hins_card ▸ Finset.card_le_card hins_sub, hsub⟩

/-- Finite verification up to e = 100 (all occupied dyadic denominator sets below 2^102). -/
def H1 : Prop :=
  ∀ e : ℕ, 1 ≤ e → e ≤ 100 → let q := 2 ^ e
    ∀ T : Finset ℕ,
      q ∈ T → 3 * q ∈ T → 2 * q - 1 ∈ T → 2 * q + 1 ∈ T → 2 * q ∉ T →
      ¬ (2 * q - 1).Prime → ¬ (2 * q + 1).Prime →
      (∀ t ∈ T, 2 ≤ t ∧ t < 4 * q ∧ (q ∣ t → t = q ∨ t = 3 * q)) →
      (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x + 1 ∈ T) →
      (∀ p a : ℕ, p.Prime → 1 ≤ a → 2 * q ≤ p ^ a → p ^ a ∉ T) →
      (∀ p m : ℕ, p.Prime → (4 * q - 1) / p ≤ m →
        (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p → ∀ t ∈ T, ¬ p ∣ t) →
      ∑ t ∈ T, (1 : ℚ) / (t : ℚ) ≠ 1

/-- Enriched occupied-dyadic asymptotic regime above e = 100 with prime-power exclusion,
arbitrary-cofactor prime-pole elimination, composite Mersenne/Fermat centers, and halo expansion. -/
def H2 : Prop :=
  ∀ e : ℕ, 100 < e → let q := 2 ^ e
    ∀ T : Finset ℕ,
      q ∈ T → 3 * q ∈ T → 2 * q - 1 ∈ T → 2 * q + 1 ∈ T → 2 * q ∉ T →
      ¬ (2 * q - 1).Prime → ¬ (2 * q + 1).Prime →
      (∀ t ∈ T, 2 ≤ t ∧ t < 4 * q ∧ (q ∣ t → t = q ∨ t = 3 * q)) →
      (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x + 1 ∈ T) →
      (∀ p a : ℕ, p.Prime → 1 ≤ a → 2 * q ≤ p ^ a → p ^ a ∉ T) →
      (∀ p m : ℕ, p.Prime → (4 * q - 1) / p ≤ m →
        (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p → ∀ t ∈ T, ¬ p ∣ t) →
      (∀ O : Finset ℕ, O.Nonempty → (∀ y ∈ O, q < y ∧ y < 3 * q ∧ y ∉ T) →
        O.card + 1 ≤ ((Finset.Icc q (3 * q)).filter (fun x => x + 1 ∈ O ∨ x - 1 ∈ O)).card ∧
        ((Finset.Icc q (3 * q)).filter (fun x => x + 1 ∈ O ∨ x - 1 ∈ O)) ⊆ T) →
      ∑ t ∈ T, (1 : ℚ) / (t : ℚ) ≠ 1

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos287_erdos_287_R1_H2_R1.H2
  intro e he q R hR h2qm h2qp T hcov hsumR
  have hq_eq : 2 ^ e = q := rfl
  have hq2 : 2 ≤ q := by
    dsimp [q]
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hq_not_3q : q ≠ 3 * q := by omega
  have hq_not_R : q ∉ R := fun h => (hR q h).2.2 (dvd_refl q)
  have h3q_not_R : 3 * q ∉ R := fun h => (hR (3 * q) h).2.2 (dvd_mul_left q 3)
  have hq_not_ins : q ∉ insert (3 * q) R := by
    simp only [mem_insert, not_or]
    exact ⟨hq_not_3q, hq_not_R⟩
  have hsumT_real : ∑ t ∈ T, 1 / (t : ℝ) = 1 := by
    dsimp [T]
    rw [sum_insert hq_not_ins, sum_insert h3q_not_R]
    change 1 / (q : ℝ) + (1 / ((3 * q : ℕ) : ℝ) + ∑ d ∈ R, 1 / (d : ℝ)) = 1
    rw [hsumR]
    push_cast
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    field_simp [hqr]
    ring
  have hsumQ : ∑ t ∈ T, (1 : ℚ) / (t : ℚ) = 1 := by
    have hcast : ((∑ t ∈ T, (1 : ℚ) / (t : ℚ) : ℚ) : ℝ) = (1 : ℝ) := by
      push_cast
      simpa using hsumT_real
    exact_mod_cast hcast
  have hqT : q ∈ T := mem_insert_self q _
  have h3qT : 3 * q ∈ T := mem_insert_of_mem (mem_insert_self (3 * q) R)
  have h2qmT : 2 * q - 1 ∈ T := mem_insert_of_mem (mem_insert_of_mem h2qm)
  have h2qpT : 2 * q + 1 ∈ T := mem_insert_of_mem (mem_insert_of_mem h2qp)
  have h2q_not : 2 * q ∉ T := by
    dsimp [T]
    simp only [mem_insert, not_or]
    refine ⟨by omega, by omega, ?_⟩
    intro hmem
    exact (hR (2 * q) hmem).2.2 (dvd_mul_left q 2)
  have hT_bounds : ∀ t ∈ T, 2 ≤ t ∧ t < 4 * q ∧ (q ∣ t → t = q ∨ t = 3 * q) := by
    intro t ht
    dsimp [T] at ht
    rcases mem_insert.mp ht with rfl | ht'
    · exact ⟨hq2, by omega, fun _ => Or.inl rfl⟩
    · rcases mem_insert.mp ht' with rfl | htR
      · exact ⟨by omega, by omega, fun _ => Or.inr rfl⟩
      · obtain ⟨h1, h2, h3⟩ := hR t htR
        exact ⟨h1, h2, fun hd => False.elim (h3 hd)⟩
  have hT_lo_hi : ∀ t ∈ T, 1 ≤ t ∧ t ≤ 4 * q - 1 := by
    intro t ht
    obtain ⟨h1, h2, _⟩ := hT_bounds t ht
    exact ⟨by omega, by omega⟩
  have hno_pow : ∀ p a : ℕ, p.Prime → 1 ≤ a → 2 * q ≤ p ^ a → p ^ a ∉ T :=
    fun p a hp ha hlo =>
      top_half_prime_pow_not_mem (fun t ht => ⟨(hT_bounds t ht).1, (hT_bounds t ht).2.1⟩)
        hsumQ hp ha hlo
  have hpole : ∀ p m : ℕ, p.Prime → (4 * q - 1) / p ≤ m →
      (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p → ∀ t ∈ T, ¬ p ∣ t :=
    fun p m hp hm hlt => prime_pole_exclusion hT_lo_hi hsumQ hp hm hlt
  have hnot_fermat : ¬ (2 * q + 1).Prime := by
    intro hp
    have hmem : (2 * q + 1) ^ 1 ∈ T := by simpa using h2qpT
    exact hno_pow (2 * q + 1) 1 hp le_rfl (by rw [pow_one]; omega) hmem
  by_cases he1 : e = 1
  · subst he1
    have hq_val : q = 2 := by decide
    rw [hq_val] at hnot_fermat
    exact hnot_fermat (by decide : Nat.Prime 5)
  have he2 : 2 ≤ e := by omega
  have hq4 : 4 ≤ q := by
    dsimp [q]
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
  have hnot_mersenne : ¬ (2 * q - 1).Prime := by
    intro hp
    have hdiv_le : (4 * q - 1) / (2 * q - 1) ≤ 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega
    have hsum2 : (∑ j ∈ Finset.Icc 1 2, (Finset.Icc 1 2).lcm id / j) = 3 := by decide
    have hlt_p : (∑ j ∈ Finset.Icc 1 2, (Finset.Icc 1 2).lcm id / j) < 2 * q - 1 := by
      rw [hsum2]
      omega
    exact hpole (2 * q - 1) 2 hp hdiv_le hlt_p (2 * q - 1) h2qmT (dvd_refl _)
  by_cases hle100 : e ≤ 100
  · exact h1 e (by omega) hle100 T hqT h3qT h2qmT h2qpT h2q_not
      hnot_mersenne hnot_fermat hT_bounds hcov hno_pow hpole hsumQ
  · exact h2 e (by omega) T hqT h3qT h2qmT h2qpT h2q_not
      hnot_mersenne hnot_fermat hT_bounds hcov hno_pow hpole
      (fun O hOne hO => halo_expansion (by omega) hqT h3qT hcov hOne hO) hsumQ

end OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R2
