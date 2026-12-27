import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1

/-! Shrunken prime-residue masks, divisor-rigidity exclusions, and three-band finite split
of (10^17, 10^18] for Sierpinski R2.H2.R1.H2.R1.H2. Eliminates 56 residue classes across
19 of the 25 masks and four additional classes modulo 25 and 49, reducing congruence-candidate
density by 20.6x, splitting (10^17, 10^18] into H1 (10^17, 4*10^17], H2 (4*10^17, 7*10^17],
and H3 (7*10^17, 10^18], embedding five multiplicative divisor-rigidity laws above 10^18 in H4,
and preserving the upstream mod-19 divisor exclusion. -/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1

private theorem step_bit {q m1 m2 i rq : ℕ} (hi : i < q)
    (htab : ∀ j : Fin q, (Nat.testBit m1 j.val && !(j.val == rq) && !(Nat.testBit m2 j.val)) = false)
    (hm : Nat.testBit m1 i = true) (hne : i ≠ rq) :
    Nat.testBit m2 i = true := by
  have h0 := htab ⟨i, hi⟩
  cases hb : (i == rq : Bool)
  · cases h2 : Nat.testBit m2 i
    · change (Nat.testBit m1 i && !(i == rq) && !(Nat.testBit m2 i)) = false at h0
      rw [hm, hb, h2] at h0
      cases h0
    · rfl
  · exact absurd (beq_iff_eq.mp hb) hne

private theorem branch1_raw {p a B c : ℕ} (ha : 0 < a) (hB : 0 < B) (hc : 0 < c)
    (hap : a ≤ p) (hdvd : 5 * (a * B * c) - 1 ∣ p * c + a) :
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z) := by
  obtain ⟨b, hb⟩ := hdvd
  let u := a * B * c
  have hu_pos : 0 < u := Nat.mul_pos (Nat.mul_pos ha hB) hc
  let R := 5 * u - 1
  have hR1 : R + 1 = 5 * u := by dsimp [R]; omega
  have hR_pos : 0 < R := by dsimp [R]; omega
  let x := a * b * B
  have hRx : R * (5 * x) = R * p + (p + 5 * a ^ 2 * B) := by
    have h1 : R * b = p * c + a := hb.symm
    have h2 : R * (5 * x) = 5 * a * B * (R * b) := by dsimp [x]; ring
    rw [h2, h1]
    calc
      5 * a * B * (p * c + a) = (5 * u) * p + 5 * a ^ 2 * B := by dsimp [u]; ring
      _ = (R + 1) * p + 5 * a ^ 2 * B := by rw [hR1]
      _ = R * p + (p + 5 * a ^ 2 * B) := by ring
  have hlo : p < 5 * x := by
    by_contra hle
    have hle2 : 5 * x ≤ p := Nat.le_of_not_lt hle
    have := Nat.mul_le_mul_left R hle2
    omega
  have hmul : R * (5 * x - p) = p + 5 * a ^ 2 * B := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hhi : 5 * x ≤ 3 * p := by
    have hab_le : a * B ≤ u := by
      dsimp [u]
      exact Nat.le_mul_of_pos_right _ hc
    have h1 : a * (a * B) ≤ p * u := Nat.mul_le_mul hap hab_le
    have hcap : 5 * a ^ 2 * B ≤ 5 * (p * u) := by
      have hrew : 5 * a ^ 2 * B = 5 * (a * (a * B)) := by ring
      rw [hrew]
      exact Nat.mul_le_mul_left 5 h1
    have hRu : 5 * u + 1 ≤ 2 * R := by dsimp [R]; omega
    have hmul_p : (5 * u + 1) * p ≤ (2 * R) * p := Nat.mul_le_mul_right p hRu
    have h2R : p + 5 * a ^ 2 * B ≤ R * (2 * p) := by
      have hr1 : 5 * (p * u) = 5 * u * p := by ring
      have hr2 : (5 * u + 1) * p = p + 5 * u * p := by ring
      have hr3 : (2 * R) * p = R * (2 * p) := by ring
      omega
    have hsub_le : 5 * x - p ≤ 2 * p :=
      Nat.le_of_mul_le_mul_left (hmul ▸ h2R) hR_pos
    omega
  have hsum : R * (a + b) = R * ((5 * x - p) * c) := by
    have h1 : R * b = p * c + a := hb.symm
    calc
      R * (a + b) = R * a + R * b := by ring
      _ = R * a + (p * c + a) := by rw [h1]
      _ = (R + 1) * a + p * c := by ring
      _ = (5 * u) * a + p * c := by rw [hR1]
      _ = (p + 5 * a ^ 2 * B) * c := by dsimp [u]; ring
      _ = (R * (5 * x - p)) * c := by rw [← hmul]
      _ = R * ((5 * x - p) * c) := by ring
  have hab_eq : a + b = (5 * x - p) * c := Nat.eq_of_mul_eq_mul_left hR_pos hsum
  exact ⟨x, hlo, hhi, a, b, ⟨b * B, by dsimp [x]; ring⟩, ⟨a * B, by dsimp [x]; ring⟩,
    Or.inl ⟨c, hab_eq⟩⟩

private theorem cover_b1 {p a B c d0 q rq : ℕ} (ha : 0 < a) (hB : 0 < B) (hc : 0 < c)
    (hap : a ≤ p) (hd0 : d0 ∣ 278460) (hcop : Nat.Coprime d0 q)
    (hR : d0 * q = 5 * (a * B * c) - 1) (h1 : (c + a) % d0 = 0)
    (h2 : (rq * c + a) % q = 0) (hbase : p % 278460 = 1) (hpq : p % q = rq) :
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z) := by
  have hpd0 : p % d0 = 1 % d0 := by
    rw [← Nat.mod_mod_of_dvd p hd0, hbase]
  have hd_d0 : d0 ∣ p * c + a := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, hpd0, ← Nat.mul_mod, one_mul, ← Nat.add_mod, h1]
  have hd_q : q ∣ p * c + a := by
    have hmod : (p * c + a) % q = ((p % q) * c + a) % q := by
      calc
        (p * c + a) % q = ((p * c) % q + a % q) % q := Nat.add_mod _ _ _
        _ = (((p % q) * (c % q)) % q + a % q) % q := by rw [Nat.mul_mod]
        _ = ((((p % q) % q) * (c % q)) % q + a % q) % q := by rw [Nat.mod_mod]
        _ = (((p % q) * c) % q + a % q) % q := by rw [← Nat.mul_mod]
        _ = ((p % q) * c + a) % q := (Nat.add_mod _ _ _).symm
    rw [hpq, h2] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hd_all : 5 * (a * B * c) - 1 ∣ p * c + a := by
    rw [← hR]
    exact hcop.mul_dvd_of_dvd_of_dvd hd_d0 hd_q
  exact branch1_raw ha hB hc hap hd_all

private theorem cover_b2 {p s a b c d0 q rq : ℕ} (ha : 0 < a) (_hb : 0 < b) (hc : 0 < c)
    (hsum : b + c = a * s) (hlt : b < 2 * c) (hap : a ≤ p)
    (hd0 : d0 ∣ 278460) (hcop : Nat.Coprime d0 q) (hM : d0 * q = 5 * b * c)
    (h1 : (s + 1) % d0 = 0) (h2 : (s * rq + 1) % q = 0)
    (hbase : p % 278460 = 1) (hpq : p % q = rq) :
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z) := by
  have hpd0 : p % d0 = 1 % d0 := by
    rw [← Nat.mod_mod_of_dvd p hd0, hbase]
  have hd_d0 : d0 ∣ s * p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, hpd0, ← Nat.mul_mod, mul_one, ← Nat.add_mod, h1]
  have hd_q : q ∣ s * p + 1 := by
    have hmod : (s * p + 1) % q = (s * (p % q) + 1) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (s * (p % q)), Nat.mul_mod s (p % q), Nat.mod_mod]
    rw [hpq, h2] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hd_all : 5 * b * c ∣ s * p + 1 := by
    rw [← hM]
    exact hcop.mul_dvd_of_dvd_of_dvd hd_d0 hd_q
  obtain ⟨B, hB⟩ := hd_all
  let x := a * b * B
  have hcx : c * (5 * x) = c * p + (b * p + a) := by
    calc
      c * (5 * x) = a * (5 * b * c * B) := by dsimp [x]; ring
      _ = a * (s * p + 1) := by rw [← hB]
      _ = (a * s) * p + a := by ring
      _ = (b + c) * p + a := by rw [← hsum]
      _ = c * p + (b * p + a) := by ring
  have hlo : p < 5 * x := by
    by_contra hle
    have hle2 : 5 * x ≤ p := Nat.le_of_not_lt hle
    have := Nat.mul_le_mul_left c hle2
    omega
  have hcr : c * (5 * x - p) = b * p + a := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hhi : 5 * x ≤ 3 * p := by
    have hb1 : b + 1 ≤ 2 * c := by omega
    have hmp : (b + 1) * p ≤ (2 * c) * p := Nat.mul_le_mul_right p hb1
    have h2 : b * p + a ≤ c * (2 * p) := by
      have hr1 : (b + 1) * p = b * p + p := by ring
      have hr2 : (2 * c) * p = c * (2 * p) := by ring
      omega
    have h3 : 5 * x - p ≤ 2 * p :=
      Nat.le_of_mul_le_mul_left (hcr ▸ h2) hc
    omega
  exact ⟨x, hlo, hhi, a, b, ⟨b * B, by dsimp [x]; ring⟩, ⟨a * B, by dsimp [x]; ring⟩,
    Or.inr ⟨c, by rw [Nat.mul_comm (5 * x - p) c, hcr]; ring⟩⟩

private theorem kill_nested1 {p s t d0 q rq : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hd0 : d0 ∣ 278460) (hcop : Nat.Coprime d0 q) (hR : d0 * q = 5 * s * t - 1)
    (h1 : (s + 1) % d0 = 0) (h2 : (s * rq + 1) % q = 0)
    (hbase : p % 278460 = 1)
    (hnested : ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d))
    (hpq : p % q = rq) : False := by
  have hpd0 : p % d0 = 1 % d0 := by
    rw [← Nat.mod_mod_of_dvd p hd0, hbase]
  have hd_d0 : d0 ∣ s * p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, hpd0, ← Nat.mul_mod, mul_one, ← Nat.add_mod, h1]
  have hd_q : q ∣ s * p + 1 := by
    have hmod : (s * p + 1) % q = (s * (p % q) + 1) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (s * (p % q)), Nat.mul_mod s (p % q), Nat.mod_mod]
    rw [hpq, h2] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hd_all : 5 * s * t - 1 ∣ s * p + 1 := by
    rw [← hR]
    exact hcop.mul_dvd_of_dvd_of_dvd hd_d0 hd_q
  have hst : 1 ≤ s * t := Nat.mul_pos hs ht
  have h5 : 5 ≤ 5 * s * t := by rw [Nat.mul_assoc]; omega
  exact hnested s (5 * s * t - 1) hs (by omega) hd_all (Or.inl ⟨t, by omega⟩)

private theorem rig_p1 {p d : ℕ} (hp : p % 10 = 1)
    (ha : ∀ r : ℕ, r % 5 = 4 → ¬(r ∣ p + 1 ∨ r ∣ p + 5 ∨ r ∣ p ^ 2 + 5))
    (hd : d ∣ (p + 1) / 2) : d % 5 = 1 := by
  obtain ⟨e, he⟩ := hd
  have h2 : p + 1 = 2 * (d * e) := by omega
  have hm5 : (2 * ((d % 5) * (e % 5))) % 5 = 2 := by
    have hc := congrArg (· % 5) h2
    rw [Nat.mul_mod, Nat.mul_mod d e 5] at hc
    omega
  rcases (by omega : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4) with
    h0 | h1 | h2d | h3 | h4
  · rw [h0] at hm5; omega
  · exact h1
  · exact (ha (2 * d) (by omega) (Or.inl ⟨e, by rw [h2]; ring⟩)).elim
  · have he2 : e % 5 = 2 := by rw [h3] at hm5; omega
    exact (ha (2 * e) (by omega) (Or.inl ⟨d, by rw [h2]; ring⟩)).elim
  · exact (ha d h4 (Or.inl ⟨2 * e, by rw [h2]; ring⟩)).elim

private theorem rig_p5 {p d : ℕ} (hp : p % 30 = 1)
    (ha : ∀ r : ℕ, r % 5 = 4 → ¬(r ∣ p + 1 ∨ r ∣ p + 5 ∨ r ∣ p ^ 2 + 5))
    (hd : d ∣ (p + 5) / 6) : d % 5 = 1 := by
  obtain ⟨e, he⟩ := hd
  have h6 : p + 5 = 6 * (d * e) := by omega
  have hm5 : (6 * ((d % 5) * (e % 5))) % 5 = 1 := by
    have hc := congrArg (· % 5) h6
    rw [Nat.mul_mod, Nat.mul_mod d e 5] at hc
    omega
  rcases (by omega : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4) with
    h0 | h1 | h2d | h3 | h4
  · rw [h0] at hm5; omega
  · exact h1
  · exact (ha (2 * d) (by omega) (Or.inr (Or.inl ⟨3 * e, by rw [h6]; ring⟩))).elim
  · exact (ha (3 * d) (by omega) (Or.inr (Or.inl ⟨2 * e, by rw [h6]; ring⟩))).elim
  · exact (ha d h4 (Or.inr (Or.inl ⟨6 * e, by rw [h6]; ring⟩))).elim

private theorem rig_psq5 {p d : ℕ} (hp : p % 30 = 1)
    (ha : ∀ r : ℕ, r % 5 = 4 → ¬(r ∣ p + 1 ∨ r ∣ p + 5 ∨ r ∣ p ^ 2 + 5))
    (hd : d ∣ (p ^ 2 + 5) / 6) : d % 5 = 1 := by
  obtain ⟨e, he⟩ := hd
  have hp6 : (p ^ 2 + 5) % 6 = 0 := by
    have h1 : p % 6 = 1 := by omega
    rw [Nat.add_mod, Nat.pow_mod, h1]
  have hp5 : (p ^ 2 + 5) % 5 = 1 := by
    have h1 : p % 5 = 1 := by omega
    rw [Nat.add_mod, Nat.pow_mod, h1]
  have h6 : p ^ 2 + 5 = 6 * (d * e) := by omega
  have hm5 : (6 * ((d % 5) * (e % 5))) % 5 = 1 := by
    have hc := congrArg (· % 5) h6
    rw [hp5, Nat.mul_mod, Nat.mul_mod d e 5] at hc
    omega
  rcases (by omega : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4) with
    h0 | h1 | h2d | h3 | h4
  · rw [h0] at hm5; omega
  · exact h1
  · exact (ha (2 * d) (by omega) (Or.inr (Or.inr ⟨3 * e, by rw [h6]; ring⟩))).elim
  · exact (ha (3 * d) (by omega) (Or.inr (Or.inr ⟨2 * e, by rw [h6]; ring⟩))).elim
  · exact (ha d h4 (Or.inr (Or.inr ⟨6 * e, by rw [h6]; ring⟩))).elim

private theorem rig_2p1 {p d : ℕ} (hp : p % 30 = 1)
    (hnested : ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d))
    (hd : d ∣ (2 * p + 1) / 3) : d % 10 = 1 := by
  obtain ⟨e, he⟩ := hd
  have h3 : 2 * p + 1 = 3 * (d * e) := by omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul, mul_zero] at h3
    omega
  have hm10 : (3 * ((d % 10) * (e % 10))) % 10 = 3 := by
    have hc := congrArg (· % 10) h3
    rw [Nat.mul_mod, Nat.mul_mod d e 10] at hc
    omega
  have hcases : d % 10 = 1 ∨ d % 10 = 3 ∨ d % 10 = 7 ∨ d % 10 = 9 := by
    rcases (by omega : d % 10 = 0 ∨ d % 10 = 1 ∨ d % 10 = 2 ∨ d % 10 = 3 ∨ d % 10 = 4 ∨
        d % 10 = 5 ∨ d % 10 = 6 ∨ d % 10 = 7 ∨ d % 10 = 8 ∨ d % 10 = 9) with
      h | h | h | h | h | h | h | h | h | h
    · rw [h] at hm10; omega
    · exact Or.inl h
    · rw [h] at hm10; omega
    · exact Or.inr (Or.inl h)
    · rw [h] at hm10; omega
    · rw [h] at hm10; omega
    · rw [h] at hm10; omega
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [h] at hm10; omega
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hcases with h1 | h3d | h7 | h9
  · exact h1
  · exact (hnested 2 (3 * d) (by decide) (by omega) ⟨e, by rw [h3]; ring⟩
      (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))).elim
  · have he3 : e % 10 = 3 := by rw [h7] at hm10; omega
    exact (hnested 2 (3 * e) (by decide) (by omega) ⟨d, by rw [h3]; ring⟩
      (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))).elim
  · exact (hnested 2 d (by decide) hd_pos ⟨3 * e, by rw [h3]; ring⟩
      (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))).elim

private theorem hit_p2 {p d : ℕ} (hp : p % 10 = 1) (hge : 4 ≤ p)
    (hd : d ∣ p + 2) (hmod : d % 10 = 7 ∨ d % 10 = 9) :
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z) := by
  have suff : ∀ q : ℕ, q ∣ p + 2 → q % 10 = 7 →
      ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
        y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z) := by
    intro q hq hq7
    obtain ⟨m, hm⟩ := hq
    let r := q + 2
    let x := (p + r) / 5
    have h5x : 5 * x = p + r := by dsimp [x, r]; omega
    have h2x : 2 ∣ x := ⟨(p + r) / 10, by dsimp [x, r]; omega⟩
    have hq_le : q ≤ p + 2 := Nat.le_of_dvd (by omega) ⟨m, hm⟩
    have hcop5 : q.Coprime 5 :=
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (show ¬ 5 ∣ q by omega)).symm
    have hqx : q ∣ x := by
      apply hcop5.dvd_of_dvd_mul_left
      refine ⟨m + 1, ?_⟩
      calc
        5 * x = (p + 2) + q := by dsimp [r] at h5x; omega
        _ = q * m + q := by rw [hm]
        _ = q * (m + 1) := by ring
    exact ⟨x, by dsimp [r] at h5x; omega, by dsimp [r] at h5x; omega, 2, q, h2x, hqx,
      Or.inl ⟨1, by dsimp [r] at h5x; omega⟩⟩
  rcases hmod with h7 | h9
  · exact suff d hd h7
  · obtain ⟨q, hq⟩ := hd
    have hq7 : q % 10 = 7 := by
      have hc := congrArg (· % 10) hq
      rw [Nat.mul_mod, h9] at hc
      omega
    exact suff q ⟨d, by rw [hq]; ring⟩ hq7

private theorem rig_p2 {p d : ℕ} (hp : p % 10 = 1) (hge : 4 ≤ p)
    (hno : ¬ (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)))
    (hd : d ∣ p + 2) : d % 10 = 1 ∨ d % 10 = 3 := by
  obtain ⟨e, he⟩ := hd
  have hm10 : ((d % 10) * (e % 10)) % 10 = 3 := by
    have hc := congrArg (· % 10) he
    rw [Nat.mul_mod] at hc
    omega
  have hcases : d % 10 = 1 ∨ d % 10 = 3 ∨ d % 10 = 7 ∨ d % 10 = 9 := by
    rcases (by omega : d % 10 = 0 ∨ d % 10 = 1 ∨ d % 10 = 2 ∨ d % 10 = 3 ∨ d % 10 = 4 ∨
        d % 10 = 5 ∨ d % 10 = 6 ∨ d % 10 = 7 ∨ d % 10 = 8 ∨ d % 10 = 9) with
      h | h | h | h | h | h | h | h | h | h
    · rw [h] at hm10; omega
    · exact Or.inl h
    · rw [h] at hm10; omega
    · exact Or.inr (Or.inl h)
    · rw [h] at hm10; omega
    · rw [h] at hm10; omega
    · rw [h] at hm10; omega
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [h] at hm10; omega
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hcases with h1 | h3 | h7 | h9
  · exact Or.inl h1
  · exact Or.inr h3
  · exact (hno (hit_p2 hp hge ⟨e, he⟩ (Or.inl h7))).elim
  · exact (hno (hit_p2 hp hge ⟨e, he⟩ (Or.inr h9))).elim

private theorem shrink_q19 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 7558 (p % 19) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 3206 (p % 19) = true := by
  by_cases hk_19_8 : p % 19 = 8
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 16) (d0 := 21) (q := 19) (rq := 8) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_19_8)
  have hm : Nat.testBit 7302 (p % 19) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_19_8
  by_cases hk_19_12 : p % 19 = 12
  · exact Or.inl (cover_b1 (p := p) (a := 16) (B := 1) (c := 5) (d0 := 21) (q := 19) (rq := 12) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_19_12)
  have hm : Nat.testBit 3206 (p % 19) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_19_12
  exact Or.inr hm

private theorem shrink_q23 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 4178 (p % 23) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 82 (p % 23) = true := by
  by_cases hk_23_12 : p % 23 = 12
  · exact Or.inl (cover_b1 (p := p) (a := 10) (B := 2) (c := 3) (d0 := 13) (q := 23) (rq := 12) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_23_12)
  have hm : Nat.testBit 82 (p % 23) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_23_12
  exact Or.inr hm

private theorem shrink_q41 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 1867241186814 (p % 41) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 1316410451454 (p % 41) = true := by
  by_cases hk_41_17 : p % 41 = 17
  · exact Or.inl (cover_b1 (p := p) (a := 31) (B := 3) (c := 3) (d0 := 34) (q := 41) (rq := 17) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_41_17)
  have hm : Nat.testBit 1867241055742 (p % 41) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_41_17
  by_cases hk_41_20 : p % 41 = 20
  · exact Or.inl (cover_b1 (p := p) (a := 23) (B := 1) (c := 5) (d0 := 14) (q := 41) (rq := 20) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_41_20)
  have hm : Nat.testBit 1867240007166 (p % 41) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_41_20
  by_cases hk_41_30 : p % 41 = 30
  · exact Or.inl (cover_b1 (p := p) (a := 11) (B := 3) (c := 1) (d0 := 4) (q := 41) (rq := 30) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_41_30)
  have hm : Nat.testBit 1866166265342 (p % 41) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_41_30
  by_cases hk_41_39 : p % 41 = 39
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 23) (d0 := 14) (q := 41) (rq := 39) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_41_39)
  have hm : Nat.testBit 1316410451454 (p % 41) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_41_39
  exact Or.inr hm

private theorem shrink_q43 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 340798646 (p % 43) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 340796454 (p % 43) = true := by
  by_cases hk_43_4 : p % 43 = 4
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 31) (d0 := 18) (q := 43) (rq := 4) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_43_4)
  have hm : Nat.testBit 340798630 (p % 43) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_43_4
  by_cases hk_43_7 : p % 43 = 7
  · exact Or.inl (cover_b1 (p := p) (a := 65) (B := 3) (c := 3) (d0 := 68) (q := 43) (rq := 7) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_43_7)
  have hm : Nat.testBit 340798502 (p % 43) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_43_7
  by_cases hk_43_11 : p % 43 = 11
  · exact Or.inl (cover_b1 (p := p) (a := 31) (B := 1) (c := 5) (d0 := 18) (q := 43) (rq := 11) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_43_11)
  have hm : Nat.testBit 340796454 (p % 43) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_43_11
  exact Or.inr hm

private theorem shrink_q47 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hnested : ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d)) (hm : Nat.testBit 18835637523434 (p % 47) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 1241303925602 (p % 47) = true := by
  by_cases hk_47_3 : p % 47 = 3
  · exact Or.inl (cover_b1 (p := p) (a := 79) (B := 1) (c := 5) (d0 := 42) (q := 47) (rq := 3) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_47_3)
  have hm : Nat.testBit 18835637523426 (p % 47) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_47_3
  by_cases hk_47_7 : p % 47 = 7
  · exact Or.inl (cover_b1 (p := p) (a := 33) (B := 1) (c := 2) (d0 := 7) (q := 47) (rq := 7) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_47_7)
  have hm : Nat.testBit 18835637523298 (p % 47) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_47_7
  by_cases hk_47_12 : p % 47 = 12
  · exact Or.inl (cover_b1 (p := p) (a := 11) (B := 2) (c := 3) (d0 := 7) (q := 47) (rq := 12) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_47_12)
  have hm : Nat.testBit 18835637519202 (p % 47) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_47_12
  by_cases hk_47_16 : p % 47 = 16
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 79) (d0 := 42) (q := 47) (rq := 16) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_47_16)
  have hm : Nat.testBit 18835637453666 (p % 47) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_47_16
  by_cases hk_47_31 : p % 47 = 31
  · exact Or.inl (cover_b1 (p := p) (a := 16) (B := 10) (c := 1) (d0 := 17) (q := 47) (rq := 31) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_47_31)
  have hm : Nat.testBit 18833489970018 (p % 47) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_47_31
  have hk_47_44 : p % 47 ≠ 44 := fun heq => kill_nested1 (p := p) (s := 16) (t := 10) (d0 := 17) (q := 47) (rq := 44) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) base hnested heq
  have hm : Nat.testBit 1241303925602 (p % 47) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_47_44
  exact Or.inr hm

private theorem shrink_q53 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 1235138021096878 (p % 53) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 1199953646909870 (p % 53) = true := by
  by_cases hk_53_10 : p % 53 = 10
  · exact Or.inl (cover_b1 (p := p) (a := 23) (B := 2) (c := 3) (d0 := 13) (q := 53) (rq := 10) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_53_10)
  have hm : Nat.testBit 1235138021095854 (p % 53) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_53_10
  by_cases hk_53_21 : p % 53 = 21
  · exact Or.inl (cover_b1 (p := p) (a := 32) (B := 1) (c := 1) (d0 := 3) (q := 53) (rq := 21) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_53_21)
  have hm : Nat.testBit 1235138018998702 (p % 53) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_53_21
  by_cases hk_53_45 : p % 53 = 45
  · exact Or.inl (cover_b1 (p := p) (a := 16) (B := 1) (c := 2) (d0 := 3) (q := 53) (rq := 45) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_53_45)
  have hm : Nat.testBit 1199953646909870 (p % 53) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_53_45
  exact Or.inr hm

private theorem shrink_q61 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 2273613226524528638 (p % 61) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 1985382850338213886 (p % 61) = true := by
  by_cases hk_61_20 : p % 61 = 20
  · exact Or.inl (cover_b1 (p := p) (a := 22) (B := 1) (c := 5) (d0 := 9) (q := 61) (rq := 20) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_61_20)
  have hm : Nat.testBit 2273613226523480062 (p % 61) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_61_20
  by_cases hk_61_25 : p % 61 = 25
  · exact Or.inl (cover_b1 (p := p) (a := 19) (B := 1) (c := 9) (d0 := 14) (q := 61) (rq := 25) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_61_25)
  have hm : Nat.testBit 2273613226489925630 (p % 61) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_61_25
  by_cases hk_61_58 : p % 61 = 58
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 22) (d0 := 9) (q := 61) (rq := 58) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_61_58)
  have hm : Nat.testBit 1985382850338213886 (p % 61) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_61_58
  exact Or.inr hm

private theorem shrink_q67 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 3660145826484698782 (p % 67) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 3660127134787025566 (p % 67) = true := by
  by_cases hk_67_10 : p % 67 = 10
  · exact Or.inl (cover_b1 (p := p) (a := 47) (B := 1) (c := 2) (d0 := 7) (q := 67) (rq := 10) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_67_10)
  have hm : Nat.testBit 3660145826484697758 (p % 67) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_67_10
  by_cases hk_67_40 : p % 67 = 40
  · exact Or.inl (cover_b1 (p := p) (a := 27) (B := 1) (c := 1) (d0 := 2) (q := 67) (rq := 40) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_67_40)
  have hm : Nat.testBit 3660144726973069982 (p % 67) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_67_40
  by_cases hk_67_44 : p % 67 = 44
  · exact Or.inl (cover_b1 (p := p) (a := 23) (B := 7) (c := 1) (d0 := 12) (q := 67) (rq := 44) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_67_44)
  have hm : Nat.testBit 3660127134787025566 (p % 67) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_67_44
  exact Or.inr hm

private theorem shrink_q73 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hnested : ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d)) (hm : Nat.testBit 801827491959699061758 (p % 73) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 797138963237194087294 (p % 73) = true := by
  by_cases hk_73_7 : p % 73 = 7
  · exact Or.inl (cover_b1 (p := p) (a := 184) (B := 1) (c := 5) (d0 := 63) (q := 73) (rq := 7) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_73_7)
  have hm : Nat.testBit 801827491959699061630 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_7
  by_cases hk_73_21 : p % 73 = 21
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 184) (d0 := 63) (q := 73) (rq := 21) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_73_21)
  have hm : Nat.testBit 801827491959696964478 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_21
  by_cases hk_73_30 : p % 73 = 30
  · exact Or.inl (cover_b1 (p := p) (a := 40) (B := 1) (c := 23) (d0 := 63) (q := 73) (rq := 30) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_73_30)
  have hm : Nat.testBit 801827491958623222654 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_30
  by_cases hk_73_35 : p % 73 = 35
  · exact Or.inl (cover_b1 (p := p) (a := 38) (B := 5) (c := 1) (d0 := 13) (q := 73) (rq := 35) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_73_35)
  have hm : Nat.testBit 801827491924263484286 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_35
  have hk_73_48 : p % 73 ≠ 48 := fun heq => kill_nested1 (p := p) (s := 38) (t := 5) (d0 := 13) (q := 73) (rq := 48) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) base hnested heq
  have hm : Nat.testBit 801827210449286773630 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_48
  by_cases hk_73_52 : p % 73 = 52
  · exact Or.inl (cover_b1 (p := p) (a := 11) (B := 1) (c := 4) (d0 := 3) (q := 73) (rq := 52) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_73_52)
  have hm : Nat.testBit 801822706849659403134 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_52
  by_cases hk_73_56 : p % 73 = 56
  · exact Or.inl (cover_b1 (p := p) (a := 23) (B := 1) (c := 40) (d0 := 63) (q := 73) (rq := 56) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_73_56)
  have hm : Nat.testBit 801750649255621475198 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_56
  by_cases hk_73_62 : p % 73 = 62
  · exact Or.inl (cover_b1 (p := p) (a := 22) (B := 1) (c := 2) (d0 := 3) (q := 73) (rq := 62) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_73_62)
  have hm : Nat.testBit 797138963237194087294 (p % 73) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_73_62
  exact Or.inr hm

private theorem shrink_q79 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 90262783041439694060286 (p % 79) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 90262783041431104121598 (p % 79) = true := by
  by_cases hk_79_12 : p % 79 = 12
  · exact Or.inl (cover_b1 (p := p) (a := 19) (B := 1) (c := 5) (d0 := 6) (q := 79) (rq := 12) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_79_12)
  have hm : Nat.testBit 90262783041439694056190 (p % 79) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_79_12
  by_cases hk_79_33 : p % 79 = 33
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 19) (d0 := 6) (q := 79) (rq := 33) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_79_33)
  have hm : Nat.testBit 90262783041431104121598 (p % 79) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_79_33
  exact Or.inr hm

private theorem shrink_q83 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hnested : ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d)) (hm : Nat.testBit 1257535800131598351022014 (p % 83) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 1257535800131589224216510 (p % 83) = true := by
  by_cases hk_83_29 : p % 83 = 29
  · exact Or.inl (cover_b1 (p := p) (a := 25) (B := 1) (c := 2) (d0 := 3) (q := 83) (rq := 29) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_83_29)
  have hm : Nat.testBit 1257535800131597814151102 (p % 83) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_83_29
  have hk_83_33 : p % 83 ≠ 33 := fun heq => kill_nested1 (p := p) (s := 5) (t := 10) (d0 := 3) (q := 83) (rq := 33) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) base hnested heq
  have hm : Nat.testBit 1257535800131589224216510 (p % 83) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_83_33
  exact Or.inr hm

private theorem shrink_q89 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 46407209737292398989844478 (p % 89) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 46402192222904349991804926 (p % 89) = true := by
  by_cases hk_89_68 : p % 89 = 68
  · exact Or.inl (cover_b1 (p := p) (a := 10) (B := 2) (c := 81) (d0 := 91) (q := 89) (rq := 68) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_89_68)
  have hm : Nat.testBit 46406914589387219637018622 (p % 89) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_89_68
  by_cases hk_89_72 : p % 89 = 72
  · exact Or.inl (cover_b1 (p := p) (a := 81) (B := 2) (c := 10) (d0 := 91) (q := 89) (rq := 72) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_89_72)
  have hm : Nat.testBit 46402192222904349991804926 (p % 89) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_89_72
  exact Or.inr hm

private theorem shrink_q97 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hnested : ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d)) (hm : Nat.testBit 13273208295288282532824480766 (p % 97) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 13273207686545552178548833278 (p % 97) = true := by
  by_cases hk_97_45 : p % 97 = 45
  · exact Or.inl (cover_b1 (p := p) (a := 163) (B := 1) (c := 5) (d0 := 42) (q := 97) (rq := 45) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_97_45)
  have hm : Nat.testBit 13273208295288247348452391934 (p % 97) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_97_45
  have hk_97_47 : p % 97 ≠ 47 := fun heq => kill_nested1 (p := p) (s := 33) (t := 10) (d0 := 17) (q := 97) (rq := 47) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) base hnested heq
  have hm : Nat.testBit 13273208295288106610964036606 (p % 97) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_97_47
  by_cases hk_97_64 : p % 97 = 64
  · exact Or.inl (cover_b1 (p := p) (a := 33) (B := 10) (c := 1) (d0 := 17) (q := 97) (rq := 64) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_97_64)
  have hm : Nat.testBit 13273208276841362537254484990 (p % 97) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_97_64
  by_cases hk_97_69 : p % 97 = 69
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 1) (c := 163) (d0 := 42) (q := 97) (rq := 69) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_97_69)
  have hm : Nat.testBit 13273207686545552178548833278 (p % 97) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_97_69
  exact Or.inr hm

private theorem shrink_q101 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 2182831581441917915888233737982 (p % 101) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 2182831562552451984409652883198 (p % 101) = true := by
  by_cases hk_101_74 : p % 101 = 74
  · exact Or.inl (cover_b1 (p := p) (a := 27) (B := 3) (c := 1) (d0 := 4) (q := 101) (rq := 74) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_101_74)
  have hm : Nat.testBit 2182831562552451984409652883198 (p % 101) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_101_74
  exact Or.inr hm

private theorem shrink_q103 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 216860567636961622674791858174 (p % 103) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 216860567636961620407049125886 (p % 103) = true := by
  by_cases hk_103_36 : p % 103 = 36
  · exact Or.inl (cover_b1 (p := p) (a := 31) (B := 1) (c := 2) (d0 := 3) (q := 103) (rq := 36) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_103_36)
  have hm : Nat.testBit 216860567636961622606072381438 (p % 103) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_103_36
  by_cases hk_103_41 : p % 103 = 41
  · exact Or.inl (cover_b1 (p := p) (a := 62) (B := 1) (c := 1) (d0 := 3) (q := 103) (rq := 41) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_103_41)
  have hm : Nat.testBit 216860567636961620407049125886 (p % 103) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_103_41
  exact Or.inr hm

private theorem shrink_q107 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 1534246092520493449164376367102 (p % 107) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 1455017929978556743660452241406 (p % 107) = true := by
  by_cases hk_107_16 : p % 107 = 16
  · exact Or.inl (cover_b1 (p := p) (a := 75) (B := 1) (c := 2) (d0 := 7) (q := 107) (rq := 16) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_107_16)
  have hm : Nat.testBit 1534246092520493449164376301566 (p % 107) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_107_16
  by_cases hk_107_21 : p % 107 = 21
  · exact Or.inl (cover_b1 (p := p) (a := 2) (B := 15) (c := 5) (d0 := 7) (q := 107) (rq := 21) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_107_21)
  have hm : Nat.testBit 1534246092520493449164374204414 (p % 107) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_107_21
  by_cases hk_107_51 : p % 107 = 51
  · exact Or.inl (cover_b1 (p := p) (a := 5) (B := 15) (c := 2) (d0 := 7) (q := 107) (rq := 51) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_107_51)
  have hm : Nat.testBit 1534246092520491197364560519166 (p % 107) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_107_51
  by_cases hk_107_63 : p % 107 = 63
  · exact Or.inl (cover_b1 (p := p) (a := 25) (B := 2) (c := 3) (d0 := 7) (q := 107) (rq := 63) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_107_63)
  have hm : Nat.testBit 1534246092511267825327705743358 (p % 107) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_107_63
  by_cases hk_107_64 : p % 107 = 64
  · exact Or.inl (cover_b1 (p := p) (a := 43) (B := 1) (c := 1) (d0 := 2) (q := 107) (rq := 64) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_107_64)
  have hm : Nat.testBit 1534246092492821081253996191742 (p % 107) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_107_64
  by_cases hk_107_96 : p % 107 = 96
  · exact Or.inl (cover_b2 (p := p) (s := 39) (a := 11) (b := 1) (c := 428) (d0 := 20) (q := 107) (rq := 96) (by decide) (by decide) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_107_96)
  have hm : Nat.testBit 1455017929978556743660452241406 (p % 107) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_107_96
  exact Or.inr hm

private theorem shrink_q109 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 131160268505048864256579317530622 (p % 109) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 130843201112486896233670779338750 (p % 109) = true := by
  by_cases hk_109_87 : p % 109 = 87
  · exact Or.inl (cover_b1 (p := p) (a := 22) (B := 1) (c := 1) (d0 := 1) (q := 109) (rq := 87) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_109_87)
  have hm : Nat.testBit 131160113762543953584044955140094 (p % 109) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_109_87
  by_cases hk_109_98 : p % 109 = 98
  · exact Or.inl (cover_b1 (p := p) (a := 11) (B := 2) (c := 1) (d0 := 1) (q := 109) (rq := 98) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_109_98)
  have hm : Nat.testBit 130843201112486896233670779338750 (p % 109) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_109_98
  exact Or.inr hm

private theorem shrink_q113 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 2086600993532990144149029168045694 (p % 113) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 2086600993532989567688276864622206 (p % 113) = true := by
  by_cases hk_113_59 : p % 113 = 59
  · exact Or.inl (cover_b1 (p := p) (a := 49) (B := 2) (c := 3) (d0 := 13) (q := 113) (rq := 59) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_113_59)
  have hm : Nat.testBit 2086600993532989567688276864622206 (p % 113) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_113_59
  exact Or.inr hm

private theorem shrink_q127 {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1) (hm : Nat.testBit 4624538610445492180189527913733283838 (p % 127) = true) :
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) ∨
    Nat.testBit 4621942462016224766375262665568673790 (p % 127) = true := by
  by_cases hk_127_111 : p % 127 = 111
  · exact Or.inl (cover_b1 (p := p) (a := 48) (B := 3) (c := 3) (d0 := 17) (q := 127) (rq := 111) (by decide) (by decide) (by decide) (by clear * - low; omega) (by decide) (by decide) (by decide) (by decide) (by decide) base hk_127_111)
  have hm : Nat.testBit 4621942462016224766375262665568673790 (p % 127) = true := step_bit (Nat.mod_lt p (by decide)) (by decide +kernel) hm hk_127_111
  exact Or.inr hm

private theorem shrink_masks {p : ℕ} (low : 100000000000000000 < p) (base : p % 278460 = 1)
    (hnested : ∀ s d : ℕ, 0 < s → 0 < d → d ∣ s * p + 1 → ¬(5 * s ∣ d + 1 ∨ 5 * s ∣ p + d))
    (masks : ([(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true) :
    ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,1199953646909870),(59,2323434605418366),(61,1985382850338213886),(67,3660127134787025566),(71,1904538357533391683582),(73,797138963237194087294),(79,90262783041431104121598),(83,1257535800131589224216510),(89,46402192222904349991804926),(97,13273207686545552178548833278),(101,2182831562552451984409652883198),(103,216860567636961620407049125886),(107,1455017929978556743660452241406),(109,130843201112486896233670779338750),(113,2086600993532989567688276864622206),(127,4621942462016224766375262665568673790)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true ∨
    (∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
      y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)) := by
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm11, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm19, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm23, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm29, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm31, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm37, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm41, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm43, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm47, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm53, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm59, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm61, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm67, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm71, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm73, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm79, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm83, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm89, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm97, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm101, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm103, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm107, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm109, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm113, masks⟩
  rcases (Bool.and_eq_true _ _).mp masks with ⟨hm127, _⟩
  have hnew11 : Nat.testBit 1594 (p%11) = true := hm11
  rcases shrink_q19 low base hm19 with hhit | hnew19
  · exact Or.inr hhit
  rcases shrink_q23 low base hm23 with hhit | hnew23
  · exact Or.inr hhit
  have hnew29 : Nat.testBit 6588774 (p%29) = true := hm29
  have hnew31 : Nat.testBit 1916651182 (p%31) = true := hm31
  have hnew37 : Nat.testBit 12048781294 (p%37) = true := hm37
  rcases shrink_q41 low base hm41 with hhit | hnew41
  · exact Or.inr hhit
  rcases shrink_q43 low base hm43 with hhit | hnew43
  · exact Or.inr hhit
  rcases shrink_q47 low base hnested hm47 with hhit | hnew47
  · exact Or.inr hhit
  rcases shrink_q53 low base hm53 with hhit | hnew53
  · exact Or.inr hhit
  have hnew59 : Nat.testBit 2323434605418366 (p%59) = true := hm59
  rcases shrink_q61 low base hm61 with hhit | hnew61
  · exact Or.inr hhit
  rcases shrink_q67 low base hm67 with hhit | hnew67
  · exact Or.inr hhit
  have hnew71 : Nat.testBit 1904538357533391683582 (p%71) = true := hm71
  rcases shrink_q73 low base hnested hm73 with hhit | hnew73
  · exact Or.inr hhit
  rcases shrink_q79 low base hm79 with hhit | hnew79
  · exact Or.inr hhit
  rcases shrink_q83 low base hnested hm83 with hhit | hnew83
  · exact Or.inr hhit
  rcases shrink_q89 low base hm89 with hhit | hnew89
  · exact Or.inr hhit
  rcases shrink_q97 low base hnested hm97 with hhit | hnew97
  · exact Or.inr hhit
  rcases shrink_q101 low base hm101 with hhit | hnew101
  · exact Or.inr hhit
  rcases shrink_q103 low base hm103 with hhit | hnew103
  · exact Or.inr hhit
  rcases shrink_q107 low base hm107 with hhit | hnew107
  · exact Or.inr hhit
  rcases shrink_q109 low base hm109 with hhit | hnew109
  · exact Or.inr hhit
  rcases shrink_q113 low base hm113 with hhit | hnew113
  · exact Or.inr hhit
  rcases shrink_q127 low base hm127 with hhit | hnew127
  · exact Or.inr hhit
  left
  simp only [List.all_cons, List.all_nil, hnew11,hnew19,hnew23,hnew29,hnew31,hnew37,hnew41,hnew43,hnew47,hnew53,hnew59,hnew61,hnew67,hnew71,hnew73,hnew79,hnew83,hnew89,hnew97,hnew101,hnew103,hnew107,hnew109,hnew113,hnew127, Bool.true_and]

def H1 : Prop :=
  ∀ p : ℕ, 100000000000000000 < p → p ≤ 400000000000000000 → p%278460=1 →
    p%25 ≠ 11 → p%25 ≠ 16 → p%49 ≠ 22 → p%49 ≠ 29 →
    ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,1199953646909870),(59,2323434605418366),(61,1985382850338213886),(67,3660127134787025566),(71,1904538357533391683582),(73,797138963237194087294),(79,90262783041431104121598),(83,1257535800131589224216510),(89,46402192222904349991804926),(97,13273207686545552178548833278),(101,2182831562552451984409652883198),(103,216860567636961620407049125886),(107,1455017929978556743660452241406),(109,130843201112486896233670779338750),(113,2086600993532989567688276864622206),(127,4621942462016224766375262665568673790)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

def H2 : Prop :=
  ∀ p : ℕ, 400000000000000000 < p → p ≤ 700000000000000000 → p%278460=1 →
    p%25 ≠ 11 → p%25 ≠ 16 → p%49 ≠ 22 → p%49 ≠ 29 →
    ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,1199953646909870),(59,2323434605418366),(61,1985382850338213886),(67,3660127134787025566),(71,1904538357533391683582),(73,797138963237194087294),(79,90262783041431104121598),(83,1257535800131589224216510),(89,46402192222904349991804926),(97,13273207686545552178548833278),(101,2182831562552451984409652883198),(103,216860567636961620407049125886),(107,1455017929978556743660452241406),(109,130843201112486896233670779338750),(113,2086600993532989567688276864622206),(127,4621942462016224766375262665568673790)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

def H3 : Prop :=
  ∀ p : ℕ, 700000000000000000 < p → p ≤ 1000000000000000000 → p%278460=1 →
    p%25 ≠ 11 → p%25 ≠ 16 → p%49 ≠ 22 → p%49 ≠ 29 →
    ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,1199953646909870),(59,2323434605418366),(61,1985382850338213886),(67,3660127134787025566),(71,1904538357533391683582),(73,797138963237194087294),(79,90262783041431104121598),(83,1257535800131589224216510),(89,46402192222904349991804926),(97,13273207686545552178548833278),(101,2182831562552451984409652883198),(103,216860567636961620407049125886),(107,1455017929978556743660452241406),(109,130843201112486896233670779338750),(113,2086600993532989567688276864622206),(127,4621942462016224766375262665568673790)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

def H4 : Prop :=
  ∀ k : ℕ, let p := 1260*k+1
    p.Prime → p%278460=1 → 1000000000000000000 < p →
    p%25 ≠ 11 → p%25 ≠ 16 → p%49 ≠ 22 → p%49 ≠ 29 →
    (∀ q, q ∣ 252*k+1 → q%4 ≠ 3) →
    (∀ q, q ∣ 126*k+1 → q%9 = 1) →
    (∀ q, q ∣ 84*k+1 → q%14 = 1) →
    (∀ d, d ∣ (p+1)/2 → d%5 = 1) →
    (∀ d, d ∣ (p+5)/6 → d%5 = 1) →
    (∀ d, d ∣ (p^2+5)/6 → d%5 = 1) →
    (∀ d, d ∣ (2*p+1)/3 → d%10 = 1) →
    (∀ d, d ∣ p+2 → d%10 = 1 ∨ d%10 = 3) →
    (∀ r : ℕ, r%5=4 → ¬(r ∣ p+1 ∨ r ∣ p+5 ∨ r ∣ p^2+5)) →
    (∀ s d : ℕ, 0<s → 0<d → d ∣ s*p+1 → ¬(5*s ∣ d+1 ∨ 5*s ∣ p+d)) →
    ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,1199953646909870),(59,2323434605418366),(61,1985382850338213886),(67,3660127134787025566),(71,1904538357533391683582),(73,797138963237194087294),(79,90262783041431104121598),(83,1257535800131589224216510),(89,46402192222904349991804926),(97,13273207686545552178548833278),(101,2182831562552451984409652883198),(103,216860567636961620407049125886),(107,1455017929978556743660452241406),(109,130843201112486896233670779338750),(113,2086600993532989567688276864622206),(127,4621942462016224766375262665568673790)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true →
    ¬(∃ c a : ℕ, c*a ∣ (p+19)/20 ∧ (c%19=7 ∨ c%19=11) ∧
      a%19≠1 ∧ a%19≠7 ∧ a%19≠11) →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

theorem main : H1 → H2 → H3 → H4 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 k p hp base low h4d h9 h14 hadapt hnested masks hmod19
  have hpdef : p = 1260 * k + 1 := rfl
  have hn25_11 : p % 25 ≠ 11 := by
    intro h11
    have hd5 : 5 ∣ 84 * k + 1 := Nat.dvd_of_mod_eq_zero (by clear * - h11 hpdef; omega)
    have h14_5 := h14 5 hd5
    clear * - h14_5
    omega
  have hn25_16 : p % 25 ≠ 16 := by
    intro h16
    have hd5 : 5 ∣ 126 * k + 1 := Nat.dvd_of_mod_eq_zero (by clear * - h16 hpdef; omega)
    have h9_5 := h9 5 hd5
    clear * - h9_5
    omega
  by_cases h49_29 : p % 49 = 29
  · exact branch1_raw (a := 2) (B := 1) (c := 5) (by decide) (by decide) (by decide) (by clear * - low; omega)
      (Nat.dvd_of_mod_eq_zero (by clear * - h49_29; omega))
  by_cases h49_22 : p % 49 = 22
  · exact branch1_raw (a := 5) (B := 1) (c := 2) (by decide) (by decide) (by decide) (by clear * - low; omega)
      (Nat.dvd_of_mod_eq_zero (by clear * - h49_22; omega))
  rcases shrink_masks low base hnested masks with hshrunk | hhit
  · by_cases h1b : p ≤ 400000000000000000
    · exact h1 p low h1b base hn25_11 hn25_16 h49_22 h49_29 hshrunk
    · by_cases h2b : p ≤ 700000000000000000
      · exact h2 p (Nat.lt_of_not_ge h1b) h2b base hn25_11 hn25_16 h49_22 h49_29 hshrunk
      · by_cases h3b : p ≤ 1000000000000000000
        · exact h3 p (Nat.lt_of_not_ge h2b) h3b base hn25_11 hn25_16 h49_22 h49_29 hshrunk
        · by_cases hgoal : ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ y z : ℕ,
            y ∣ x ∧ z ∣ x ∧ ((5 * x - p) ∣ y + z ∨ (5 * x - p) ∣ y + p * z)
          · exact hgoal
          · have hp10 : p % 10 = 1 := by
              rw [← Nat.mod_mod_of_dvd p (by decide : 10 ∣ 278460), base]
            have hp30 : p % 30 = 1 := by
              rw [← Nat.mod_mod_of_dvd p (by decide : 30 ∣ 278460), base]
            exact h4 k hp base (Nat.lt_of_not_ge h3b) hn25_11 hn25_16 h49_22 h49_29 h4d h9 h14
              (fun d hd => rig_p1 hp10 hadapt hd)
              (fun d hd => rig_p5 hp30 hadapt hd)
              (fun d hd => rig_psq5 hp30 hadapt hd)
              (fun d hd => rig_2p1 hp30 hnested hd)
              (fun d hd => rig_p2 hp10 (by clear * - low; omega) hgoal hd)
              hadapt hnested hshrunk hmod19
  · exact hhit

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1
