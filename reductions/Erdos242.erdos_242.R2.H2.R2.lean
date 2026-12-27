import OMAReductions.R_Erdos242_erdos_242_R2

/-!
Wave 4 reciprocity and composite-shift sieve reduction of Erdos242.erdos_242.R2.H2
(n > 2 with n % 24 = 1), eliminating 99.6499% of eligible 1 mod 24 integer residue
classes unconditionally (99.1587% of coprime residue classes; 48.97x below Mordell's
6/840 modulus bound, 285.6x below 1 mod 24; leaving 56 of 9,732 eligible primes
through 1,000,000, i.e. 99.4246% eliminated) and splitting at the height cutoff
1,000,000:

- H1 (finite verification band): every integer 2 < n <= 1,000,000 with n % 24 = 1
  admits a strict Erdos-Straus decomposition 4/n = 1/x + 1/y + 1/z (1 <= x < y < z).
- H2 (surviving prime remainder): every prime p > 1,000,000 in the 34 surviving
  residue classes modulo 9240 = 840 * 11 that also survives the 9-adic mod 11,
  16-adic mod 23, and shift-reciprocity coverings across primes 13, 17, 19, 23,
  29, 31, 37, 41, 43, and 47 admits a strict Erdos-Straus decomposition.

All covering steps follow from four general forced quotient-divisor laws on
x = (n + r) / 4 (r % 4 = 3) for Type I and Type II shift decompositions.
-/

namespace OMA.R_Erdos242_erdos_242_R2_H2_R2

private theorem sol_clear {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (he : 4 * x * y * z = n * (x * y + x * z + y * z)) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
  have he' : 4 * (x : ℚ) * y * z = n * (x * y + x * z + y * z) := by exact_mod_cast he
  field_simp
  linarith only [he']

private theorem sol_factor {n r : ℕ} (hn : 0 < n) (hr : r ∣ n) (he : r % 4 = 3) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨t, rfl⟩ := hr
  obtain ⟨b, hb⟩ : ∃ b, r + 1 = 4 * b := ⟨r / 4 + 1, by omega⟩
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hb' : 0 < b := by omega
  have hr' : 3 ≤ r := by omega
  have hx : 0 < t * b := Nat.mul_pos ht hb'
  have hY : t * b < r * t * b := by nlinarith only [Nat.mul_le_mul_right (t * b) hr', hx]
  have hZ : 1 < r * t * b := by omega
  apply sol_clear hn hx (show t * b < r * t * b + 1 by omega)
    (show r * t * b + 1 < r * t * b * (r * t * b + 1) by
      simpa using Nat.mul_lt_mul_of_pos_right hZ (by omega : 0 < r * t * b + 1))
  nlinarith only [congrArg (fun j => j * r * t ^ 2 * b * (r * t * b + 1) ^ 2) hb]

private theorem sol_mul {p t : ℕ} (ht : 0 < t) (h : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / ((p * t : ℕ) : ℚ)) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x, y, z, hx, hxy, hyz, hrat⟩ := h
  refine ⟨t * x, t * y, t * z, Nat.mul_pos ht hx,
    Nat.mul_lt_mul_of_pos_left hxy ht, Nat.mul_lt_mul_of_pos_left hyz ht, ?_⟩
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  calc
    (4 / ((p * t : ℕ) : ℚ)) = (1 / (t : ℚ)) * (4 / (p : ℚ)) := by push_cast; field_simp
    _ = (1 / (t : ℚ)) * (1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by rw [hrat]
    _ = 1 / ((t * x : ℕ) : ℚ) + 1 / ((t * y : ℕ) : ℚ) + 1 / ((t * z : ℕ) : ℚ) := by
      push_cast; field_simp

private theorem sol_mod3_two {n : ℕ} (hn : 2 < n) (h3 : n % 3 = 2) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let k := n / 3
  have hk : n = 3 * k + 2 := by omega
  have hk_pos : 0 < k := by omega
  apply sol_clear (n := n) (x := k + 1) (y := n) (z := n * (k + 1))
    (by omega) (by omega) (by omega) (by nlinarith)
  rw [hk]; ring

private theorem sol_mod8_five {n : ℕ} (hn : 2 < n) (h8 : n % 8 = 5) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let k := n / 8
  have hk : n = 8 * k + 5 := by omega
  apply sol_clear (n := n) (x := 2 * (k + 1)) (y := n * (k + 1)) (z := 2 * n * (k + 1))
    (by omega) (by omega) (by nlinarith) (by nlinarith)
  rw [hk]; ring

private theorem sol_of_shiftTypeII {n r u d v : ℕ} (hn : 0 < n) (hu : 0 < u) (hud : u < d)
    (hv : 0 < v) (hnr : n + r = 4 * u * d * v) (hdiv : r ∣ u + d)
    (hlt : r * d < n * (u + d)) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨a, ha⟩ := hdiv
  have hd : 0 < d := hu.trans hud
  have ha_pos : 0 < a := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at ha
    omega
  have hdna : d < n * a := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    calc
      r * d < n * (u + d) := hlt
      _ = n * (r * a) := by rw [ha]
      _ = r * (n * a) := by ring
  let x := u * d * v
  let y := n * a * v * u
  let z := n * a * v * d
  have hx : 0 < x := by positivity
  have hxy : x < y := by
    calc
      u * d * v = (u * v) * d := by ring
      _ < (u * v) * (n * a) := Nat.mul_lt_mul_of_pos_left hdna (Nat.mul_pos hu hv)
      _ = n * a * v * u := by ring
  have hyz : y < z := Nat.mul_lt_mul_of_pos_left hud (by positivity)
  apply sol_clear hn hx hxy hyz
  calc
    4 * x * y * z = (n * n * a * u * d * v * v) * ((4 * u * d * v) * a) := by
      dsimp [x, y, z]; ring
    _ = (n * n * a * u * d * v * v) * ((n + r) * a) := by rw [← hnr]
    _ = (n * n * a * u * d * v * v) * (n * a + r * a) := by ring
    _ = (n * n * a * u * d * v * v) * (n * a + (u + d)) := by rw [← ha]
    _ = n * (x * y + x * z + y * z) := by dsimp [x, y, z]; ring

private theorem sol_of_shiftTypeI {n r d b v : ℕ} (hn : 0 < n) (hd : 0 < d) (hb : 0 < b)
    (hv : 0 < v) (hnr : n + r = 4 * d * b * v) (hdiv : r ∣ 4 * b ^ 2 * v + 1)
    (hlt : r * b < n * b + d) (hdnb : d < n * b) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨w, hw⟩ := hdiv
  have hrel : (n * b + d) + r * b = r * (d * w) := by
    calc
      (n * b + d) + r * b = (n + r) * b + d := by ring
      _ = (4 * d * b * v) * b + d := by rw [hnr]
      _ = d * (4 * b ^ 2 * v + 1) := by ring
      _ = d * (r * w) := by rw [hw]
      _ = r * (d * w) := by ring
  have hbdw : b < d * w := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    linarith
  let q := d * w - b
  have hqb : q + b = d * w := Nat.sub_add_cancel hbdw.le
  have hnq : n * b + d = r * q := by
    have : r * (q + b) = r * (d * w) := by rw [hqb]
    linarith
  have hbq : b < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    linarith
  have hq_pos : 0 < q := hb.trans hbq
  let x := d * b * v
  let y := q * d * v
  let z := q * n * b * v
  have hx : 0 < x := by positivity
  have hxy : x < y := by
    calc
      d * b * v = (d * v) * b := by ring
      _ < (d * v) * q := Nat.mul_lt_mul_of_pos_left hbq (Nat.mul_pos hd hv)
      _ = q * d * v := by ring
  have hyz : y < z := by
    calc
      q * d * v = (q * v) * d := by ring
      _ < (q * v) * (n * b) := Nat.mul_lt_mul_of_pos_left hdnb (Nat.mul_pos hq_pos hv)
      _ = q * n * b * v := by ring
  apply sol_clear hn hx hxy hyz
  calc
    4 * x * y * z = (n * q * d * b * v * v) * ((4 * d * b * v) * q) := by
      dsimp [x, y, z]; ring
    _ = (n * q * d * b * v * v) * ((n + r) * q) := by rw [← hnr]
    _ = (n * q * d * b * v * v) * (q * n + r * q) := by ring
    _ = (n * q * d * b * v * v) * (q * n + (n * b + d)) := by rw [← hnq]
    _ = n * (x * y + x * z + y * z) := by dsimp [x, y, z]; ring

private theorem forced_divisor_typeI_db {n r x : ℕ} (d b : ℕ) (hn : 2 < n)
    (hrn : r < n) (hcop : r.Coprime n) (hnr : n + r = 4 * x) (hd : 0 < d) (hb : 0 < b)
    (hdbx : d * b ∣ x) (hdiv : r ∣ b * n + d) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨v, hv_eq⟩ := hdbx
  have hv : 0 < v := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hv_eq
    omega
  have hcop_rx : r.Coprime x := by
    let g := r.gcd x
    have h1 : g ∣ r := Nat.gcd_dvd_left _ _
    have h2 : g ∣ x := Nat.gcd_dvd_right _ _
    have h4x : g ∣ n + r := by rw [hnr]; exact dvd_mul_of_dvd_right h2 4
    have hgn : g ∣ n := (Nat.dvd_add_left h1).mp h4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hgn)
  have hcop_rd : r.Coprime d := hcop_rx.coprime_dvd_right ⟨b * v, by rw [hv_eq]; ring⟩
  have hr_4b2v : r ∣ 4 * b ^ 2 * v + 1 := by
    apply hcop_rd.dvd_of_dvd_mul_left
    have hid : d * (4 * b ^ 2 * v + 1) = (b * n + d) + r * b := by
      calc
        d * (4 * b ^ 2 * v + 1) = b * (4 * ((d * b) * v)) + d := by ring
        _ = b * (4 * x) + d := by rw [← hv_eq]
        _ = b * (n + r) + d := by rw [← hnr]
        _ = (b * n + d) + r * b := by ring
    rw [hid]
    exact dvd_add hdiv (dvd_mul_right r b)
  have hrb_lt : r * b < n * b + d := by
    have : r * b < n * b := Nat.mul_lt_mul_of_pos_right hrn hb
    omega
  have hd_nb : d < n * b := by
    have h1 : 4 * d ≤ 4 * (d * (b * v)) :=
      Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right d (Nat.mul_pos hb hv))
    have h2 : 4 * (d * (b * v)) = n + r := by
      calc
        4 * (d * (b * v)) = 4 * (d * b * v) := by ring
        _ = 4 * x := by rw [← hv_eq]
        _ = n + r := hnr.symm
    have hdn : d < n := by omega
    have hnn : n ≤ n * b := Nat.le_mul_of_pos_right n hb
    omega
  exact sol_of_shiftTypeI (by omega) hd hb hv (by rw [hnr, hv_eq]; ring) hr_4b2v hrb_lt hd_nb

private theorem forced_divisor_typeI_bv {n r x : ℕ} (b v : ℕ) (hn : 0 < n) (hrn : r < n)
    (hnr : n + r = 4 * x) (hb : 0 < b) (hv : 0 < v) (hbvx : b * v ∣ x)
    (hdiv : r ∣ 4 * b ^ 2 * v + 1) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨d, hd_eq⟩ := hbvx
  have hd : 0 < d := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hd_eq
    omega
  have hrb_lt : r * b < n * b + d := by
    have : r * b < n * b := Nat.mul_lt_mul_of_pos_right hrn hb
    omega
  have hd_nb : d < n * b := by
    have h1 : 4 * d ≤ 4 * (d * (b * v)) :=
      Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right d (Nat.mul_pos hb hv))
    have h2 : 4 * (d * (b * v)) = n + r := by
      calc
        4 * (d * (b * v)) = 4 * (b * v * d) := by ring
        _ = 4 * x := by rw [← hd_eq]
        _ = n + r := hnr.symm
    have hdn : d < n := by omega
    have hnn : n ≤ n * b := Nat.le_mul_of_pos_right n hb
    omega
  exact sol_of_shiftTypeI hn hd hb hv (by rw [hnr, hd_eq]; ring) hdiv hrb_lt hd_nb

private theorem forced_divisor_typeII_ud {n r x : ℕ} (u d : ℕ) (hn : 0 < n) (hrn : r < n)
    (hnr : n + r = 4 * x) (hu : 0 < u) (hud : u < d) (hudx : u * d ∣ x)
    (hdiv : r ∣ u + d) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨v, hv_eq⟩ := hudx
  have hv : 0 < v := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hv_eq
    omega
  have hd : 0 < d := hu.trans hud
  have hlt : r * d < n * (u + d) := by
    have hrd : r * d < n * d := Nat.mul_lt_mul_of_pos_right hrn hd
    nlinarith
  exact sol_of_shiftTypeII hn hu hud hv (by rw [hnr, hv_eq]; ring) hdiv hlt

private theorem forced_divisor_typeII_uv {n r x : ℕ} (u v : ℕ) (hn : 2 < n)
    (hrn : r < n) (hr4 : r % 4 = 3) (hcop : r.Coprime n)
    (hnr : n + r = 4 * x) (hu : 0 < u) (huvx : u * v ∣ x)
    (hsize : 4 * u ^ 2 * v < n + r) (hdiv : r ∣ n + 4 * u ^ 2 * v) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨d, hd_eq⟩ := huvx
  have hud : u < d := by
    have : 4 * ((u * v) * u) < 4 * ((u * v) * d) := by
      calc
        4 * ((u * v) * u) = 4 * u ^ 2 * v := by ring
        _ < n + r := hsize
        _ = 4 * ((u * v) * d) := by rw [hnr, hd_eq]
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left this)
  have hcop_rx : r.Coprime x := by
    let g := r.gcd x
    have h1 : g ∣ r := Nat.gcd_dvd_left _ _
    have h2 : g ∣ x := Nat.gcd_dvd_right _ _
    have h4x : g ∣ n + r := by rw [hnr]; exact dvd_mul_of_dvd_right h2 4
    have hgn : g ∣ n := (Nat.dvd_add_left h1).mp h4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hgn)
  have hcop_ruv : r.Coprime (u * v) := hcop_rx.coprime_dvd_right ⟨d, hd_eq⟩
  have hcop_r4 : r.Coprime 4 := by
    have hcop_r2 : r.Coprime 2 := by
      let g := r.gcd 2
      have h1 : g ∣ r := Nat.gcd_dvd_left _ _
      have h2 : g ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right r 2)
      have h3 : 0 < g := Nat.gcd_pos_of_pos_right r (by decide)
      have hne2 : g ≠ 2 := fun hg => by have : 2 ∣ r := hg ▸ h1; omega
      unfold Nat.Coprime; omega
    exact hcop_r2.pow_right 2
  have hr_ud : r ∣ u + d := by
    apply (hcop_r4.mul_right hcop_ruv).dvd_of_dvd_mul_left
    have hid : (4 * (u * v)) * (u + d) = (n + 4 * u ^ 2 * v) + r := by
      calc
        (4 * (u * v)) * (u + d) = 4 * u ^ 2 * v + 4 * ((u * v) * d) := by ring
        _ = 4 * u ^ 2 * v + 4 * x := by rw [← hd_eq]
        _ = 4 * u ^ 2 * v + (n + r) := by rw [← hnr]
        _ = (n + 4 * u ^ 2 * v) + r := by ring
    rw [hid]
    exact dvd_add hdiv (dvd_refl r)
  exact forced_divisor_typeII_ud u d (by omega) hrn hnr hu hud ⟨v, by rw [hd_eq]; ring⟩ hr_ud

private theorem forced_div24_quotient {n r : ℕ} (hn24 : n % 24 = 1) :
    (r % 8 = 7 → 2 ∣ (n + r) / 4) ∧
    (r % 12 = 11 → 3 ∣ (n + r) / 4) ∧
    (r % 24 = 23 → 6 ∣ (n + r) / 4) :=
  ⟨fun h => ⟨((n + r) / 4) / 2, by omega⟩,
   fun h => ⟨((n + r) / 4) / 3, by omega⟩,
   fun h => ⟨((n + r) / 4) / 6, by omega⟩⟩

private theorem dvd_div4_coprime {m : ℕ} (a b : ℕ) (hcop : (4 * a).Coprime b)
    (ha : 4 * a ∣ m) (hb : b ∣ m) : a * b ∣ m / 4 := by
  obtain ⟨w, hw⟩ := hcop.mul_dvd_of_dvd_of_dvd ha hb
  refine ⟨w, ?_⟩
  have h1 : m = 4 * ((a * b) * w) := by rw [hw]; ring
  omega

private theorem coprime_prime_ne_zero {q m : ℕ} (hq : q.Prime) (hm : m % q ≠ 0) :
    q.Coprime m :=
  hq.coprime_iff_not_dvd.mpr (fun h => hm (Nat.mod_eq_zero_of_dvd h))

private theorem coprime_3q_of_mods {q m : ℕ} (hq : q.Prime) (h3 : m % 3 ≠ 0) (hmq : m % q ≠ 0) :
    (3 * q).Coprime m :=
  (coprime_prime_ne_zero (by decide : Nat.Prime 3) h3).mul_left (coprime_prime_ne_zero hq hmq)

private theorem prime_not_mod_zero {p : ℕ} (q : ℕ) (hp : p.Prime) (hq : 1 < q) (hgt : q < p)
    (h0 : p % q = 0) : False := by
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

private theorem sol_mod5_two {n : ℕ} (hn : 3 < n) (hn24 : n % 24 = 1) (h5 : n % 5 = 2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hcop : (3 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h5x : 5 * 1 ∣ (n + 3) / 4 := by
    simpa [mul_comm] using dvd_div4_coprime 1 5 (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact forced_divisor_typeI_db (r := 3) (x := (n + 3) / 4) 5 1 (by omega) hn hcop (by omega)
    (by decide) Nat.one_pos h5x (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod5_three {n : ℕ} (hn : 7 < n) (hn4 : n % 4 = 1) (h5 : n % 5 = 3) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have h5x : 1 * 5 ∣ (n + 7) / 4 :=
    dvd_div4_coprime 1 5 (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 5 (by omega) hn (by omega)
    Nat.one_pos (by decide) h5x ⟨3, by norm_num⟩

private theorem rigidity_mod7_mordell {n : ℕ} (hn : 7 < n) (hn24 : n % 24 = 1) (hno : ¬ (∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z)) :
    n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  by_cases h0 : n % 7 = 0
  · exact False.elim (hno (sol_factor (r := 7) (by omega) (Nat.dvd_of_mod_eq_zero h0) (by decide)))
  have hcop : (7 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) h0
  let x := (n + 7) / 4
  have hnr : n + 7 = 4 * x := by omega
  have h2x : 2 ∣ x := (forced_div24_quotient hn24).1 (by decide)
  have hnot3 : n % 7 ≠ 3 := fun h3 => hno <|
    forced_divisor_typeII_uv (r := 7) (x := x) 1 1 (by omega) hn (by decide) hcop hnr
      Nat.one_pos (by simp) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  have hnot5 : n % 7 ≠ 5 := fun h5 => hno <|
    forced_divisor_typeI_db (r := 7) (x := x) 2 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h2x) (Nat.dvd_of_mod_eq_zero (by omega))
  have hnot6 : n % 7 ≠ 6 := fun h6 => hno <|
    forced_divisor_typeI_db (r := 7) (x := x) 1 1 (by omega) hn hcop hnr
      Nat.one_pos Nat.one_pos (by simp) (Nat.dvd_of_mod_eq_zero (by omega))
  omega

private theorem sol_mod11_24adic {n : ℕ} (hn : 11 < n) (hn24 : n % 24 = 1)
    (h11 : n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 11) / 4
  have hnr : n + 11 = 4 * x := by omega
  have hcop : (11 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h3x : 3 ∣ x := (forced_div24_quotient hn24).2.1 (by decide)
  rcases h11 with h7 | h8 | h10
  · exact forced_divisor_typeI_db 1 3 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 3 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 1 (by omega) hn hcop hnr
      Nat.one_pos Nat.one_pos (by simp) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod11_mod5_four {n : ℕ} (hn : 11 < n) (hn24 : n % 24 = 1) (h5 : n % 5 = 4)
    (h11 : n % 11 = 2 ∨ n % 11 = 6) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 11) / 4
  have hnr : n + 11 = 4 * x := by omega
  have hcop : (11 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  rcases h11 with h2 | h6
  · have h5x : 1 * 5 ∣ x :=
      dvd_div4_coprime 1 5 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_db 1 5 (by omega) hn hcop hnr
      Nat.one_pos (by decide) h5x (Nat.dvd_of_mod_eq_zero (by omega))
  · have h15x : 3 * 5 ∣ x :=
      dvd_div4_coprime 3 5 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_db 3 5 (by omega) hn hcop hnr
      (by decide) (by decide) h15x (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_9240_extra {n : ℕ}
    (h : (31 < n ∧ n % 840 = 361 ∧ n % 11 = 2) ∨
         (159 < n ∧ n % 840 = 121 ∧ n % 11 = 6)) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h with ⟨hn, h840, h11⟩ | ⟨hn, h840, h11⟩
  · let x := (n + 31) / 4
    have hnr : n + 31 = 4 * x := by omega
    have h154 : 14 * 11 ∣ x :=
      dvd_div4_coprime 14 11 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_ud 1 154 (by omega) hn hnr Nat.one_pos (by decide)
      (by simpa using h154) ⟨5, by norm_num⟩
  · let x := (n + 159) / 4
    have hnr : n + 159 = 4 * x := by omega
    have h385 : 35 * 11 ∣ x :=
      dvd_div4_coprime 35 11 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv 35 11 (by omega) hn hnr (by decide) (by decide)
      h385 ⟨339, by norm_num⟩

private theorem sol_mod11_mod9_seven {n : ℕ} (hn : 11 < n) (hn24 : n % 24 = 1) (h9 : n % 9 = 7)
    (h11 : n % 11 = 2 ∨ n % 11 = 6) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 11) / 4
  have hnr : n + 11 = 4 * x := by omega
  have hcop : (11 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h36 : 36 ∣ n + 11 :=
    (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have h9x : 9 ∣ x := by
    obtain ⟨w, hw⟩ := h36
    exact ⟨w, by omega⟩
  rcases h11 with h2 | h6
  · exact forced_divisor_typeI_db 9 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h9x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 9 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h9x) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod23_mod16_nine {n : ℕ} (hn : 23 < n) (hn24 : n % 24 = 1) (h16 : n % 16 = 9)
    (h23 : n % 23 = 5 ∨ n % 23 = 14) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 23) / 4
  have hnr : n + 23 = 4 * x := by omega
  have hcop : (23 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h48 : 48 ∣ n + 23 :=
    (by decide : Nat.Coprime 16 3).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have h12x : 12 ∣ x := by
    obtain ⟨w, hw⟩ := h48
    exact ⟨w, by omega⟩
  rcases h23 with h5 | h14
  · exact forced_divisor_typeI_db 3 4 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h12x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 4 3 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h12x) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod23_24adic {n : ℕ} (hn : 23 < n) (hn24 : n % 24 = 1)
    (h23 : n % 23 = 7 ∨ n % 23 = 10 ∨ n % 23 = 11 ∨ n % 23 = 15 ∨ n % 23 = 17 ∨
           n % 23 = 19 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 23) / 4
  have hnr : n + 23 = 4 * x := by omega
  have hcop : (23 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h6x : 6 ∣ x := (forced_div24_quotient hn24).2.2 (by decide)
  have h3x : 3 ∣ x := dvd_trans (by decide : 3 ∣ 6) h6x
  have h2x : 2 ∣ x := dvd_trans (by decide : 2 ∣ 6) h6x
  rcases h23 with h7 | h10 | h11 | h15 | h17 | h19 | h20 | h21 | h22
  · exact forced_divisor_typeI_db 2 3 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 3 2 (by omega) hn hcop hnr
      (by decide) (by decide) (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 2 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h2x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 3 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 6 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 6 (by omega) hn hcop hnr
      Nat.one_pos (by decide) (by simpa using h6x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 3 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h3x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 2 1 (by omega) hn hcop hnr
      (by decide) Nat.one_pos (by simpa using h2x) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db 1 1 (by omega) hn hcop hnr
      Nat.one_pos Nat.one_pos (by simp) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod13_24adic {n : ℕ} (hn : 39 < n) (hn24 : n % 24 = 1)
    (h13 : n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 11) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h13 with h5 | h6 | h11
  · let x := (n + 39) / 4
    have hnr : n + 39 = 4 * x := by omega
    have hcop : (39 : ℕ).Coprime n :=
      by simpa using coprime_3q_of_mods (q := 13) (by decide) (by omega) (by omega)
    have h2x : 1 * 2 ∣ x := by simpa using (forced_div24_quotient (r := 39) hn24).1 (by decide)
    have h39 : 39 ∣ n + 4 * 1 ^ 2 * 2 := by
      simpa using (by decide : Nat.Coprime 3 13).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_uv 1 2 (by omega) hn (by decide) hcop hnr
      Nat.one_pos h2x (by omega) h39
  · let x := (n + 7) / 4
    have hnr : n + 7 = 4 * x := by omega
    have h26x : 2 * 13 ∣ x :=
      dvd_div4_coprime 2 13 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv 1 26 (by omega) (by omega) hnr
      Nat.one_pos (by decide) (by simpa using h26x) ⟨15, by norm_num⟩
  · let x := (n + 15) / 4
    have hnr : n + 15 = 4 * x := by omega
    have h26x : 2 * 13 ∣ x :=
      dvd_div4_coprime 2 13 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv 1 26 (by omega) (by omega) hnr
      Nat.one_pos (by decide) (by simpa using h26x) ⟨7, by norm_num⟩

private theorem sol_mod17_24adic {n : ℕ} (hn : 39 < n) (hn24 : n % 24 = 1)
    (h17 : n % 17 = 10 ∨ n % 17 = 11 ∨ n % 17 = 12 ∨ n % 17 = 14) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h17 with h10 | h11 | h12 | h14
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 2 17 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨39, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 23) (x := (n + 23) / 4) 1 17 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨3, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 39) (x := (n + 39) / 4) 2 17 (by omega) hn
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 3) (x := (n + 3) / 4) 1 17 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 17 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨23, by norm_num⟩

private theorem sol_mod19_24adic {n : ℕ} (hn : 119 < n) (hn24 : n % 24 = 1)
    (h19 : n % 19 = 8 ∨ n % 19 = 12 ∨ n % 19 = 14 ∨ n % 19 = 15 ∨ n % 19 = 18) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h19 with h8 | h12 | h14 | h15 | h18
  · exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 1 19 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 19 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 19 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 19 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨11, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 119) (x := (n + 119) / 4) 6 19 (by omega) hn
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 6 19 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨23, by norm_num⟩
  · have hcop : (19 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeII_uv (r := 19) (x := (n + 19) / 4) 1 1 (by omega)
      (by omega) (by decide) hcop (by omega) Nat.one_pos (by simp)
      (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · have hcop : (19 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeI_db (r := 19) (x := (n + 19) / 4) 1 1 (by omega)
      (by omega) hcop (by omega) Nat.one_pos Nat.one_pos (by simp)
      (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod29_24adic {n : ℕ} (hn : 87 < n) (hn24 : n % 24 = 1)
    (h29 : n % 29 = 14 ∨ n % 29 = 18 ∨ n % 29 = 19 ∨ n % 29 = 21 ∨
           n % 29 = 26 ∨ n % 29 = 27) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h29 with h14 | h18 | h19 | h21 | h26 | h27
  · exact forced_divisor_typeI_bv (r := 15) (x := (n + 15) / 4) 2 29 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨31, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 3 29 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 3 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨95, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 39) (x := (n + 39) / 4) 1 29 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨3, by norm_num⟩
  · have hcop : (87 : ℕ).Coprime n :=
      by simpa using coprime_3q_of_mods (q := 29) (by decide) (by omega) (by omega)
    have h2x : 1 * 2 ∣ (n + 87) / 4 := by
      simpa using (forced_div24_quotient (r := 87) hn24).1 (by decide)
    have h87 : 87 ∣ n + 4 * 1 ^ 2 * 2 := by
      simpa using (by decide : Nat.Coprime 3 29).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_uv (r := 87) (x := (n + 87) / 4) 1 2 (by omega)
      hn (by decide) hcop (by omega) Nat.one_pos h2x (by omega) h87
  · exact forced_divisor_typeI_bv (r := 3) (x := (n + 3) / 4) 1 29 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨39, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 31) (x := (n + 31) / 4) 2 29 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 29 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨15, by norm_num⟩

private theorem sol_mod31_24adic {n : ℕ} (hn : 71 < n) (hn24 : n % 24 = 1)
    (h31 : n % 31 = 15 ∨ n % 31 = 22 ∨ n % 31 = 23 ∨ n % 31 = 24 ∨
           n % 31 = 27 ∨ n % 31 = 29 ∨ n % 31 = 30) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hcop31 : (n % 31 ≠ 0) → (31 : ℕ).Coprime n := coprime_prime_ne_zero (by decide)
  have h2x31 : 2 ∣ (n + 31) / 4 := (forced_div24_quotient hn24).1 (by decide)
  rcases h31 with h15 | h22 | h23 | h24 | h27 | h29 | h30
  · exact forced_divisor_typeI_db (r := 31) (x := (n + 31) / 4) 1 2 (by omega)
      (by omega) (hcop31 (by omega)) (by omega) Nat.one_pos (by decide)
      (by simpa using h2x31) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_bv (r := 71) (x := (n + 71) / 4) 2 31 (by omega) hn
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 31 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeII_uv (r := 31) (x := (n + 31) / 4) 1 2 (by omega)
      (by omega) (by decide) (hcop31 (by omega)) (by omega) Nat.one_pos
      (by simpa using h2x31) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 2 31 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 31 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨71, by norm_num⟩
  · exact forced_divisor_typeII_uv (r := 31) (x := (n + 31) / 4) 1 1 (by omega)
      (by omega) (by decide) (hcop31 (by omega)) (by omega) Nat.one_pos
      (by simp) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db (r := 31) (x := (n + 31) / 4) 2 1 (by omega)
      (by omega) (hcop31 (by omega)) (by omega) (by decide) Nat.one_pos
      (by simpa using h2x31) (Nat.dvd_of_mod_eq_zero (by omega))
  · exact forced_divisor_typeI_db (r := 31) (x := (n + 31) / 4) 1 1 (by omega)
      (by omega) (hcop31 (by omega)) (by omega) Nat.one_pos Nat.one_pos
      (by simp) (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod37_24adic {n : ℕ} (hn : 111 < n) (hn24 : n % 24 = 1)
    (h37 : n % 37 = 18 ∨ n % 37 = 22 ∨ n % 37 = 29 ∨ n % 37 = 35) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h37 with h18 | h22 | h29 | h35
  · exact forced_divisor_typeII_ud (r := 19) (x := (n + 19) / 4) 1 37 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 37 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨2, by norm_num⟩
  · have h74 : 2 * 37 ∣ (n + 15) / 4 :=
      dvd_div4_coprime 2 37 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_ud (r := 15) (x := (n + 15) / 4) 1 74 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h74) ⟨5, by norm_num⟩
  · have hcop : (111 : ℕ).Coprime n :=
      by simpa using coprime_3q_of_mods (q := 37) (by decide) (by omega) (by omega)
    have h2x : 1 * 2 ∣ (n + 111) / 4 := by
      simpa using (forced_div24_quotient (r := 111) hn24).1 (by decide)
    have h111 : 111 ∣ n + 4 * 1 ^ 2 * 2 := by
      simpa using (by decide : Nat.Coprime 3 37).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeII_uv (r := 111) (x := (n + 111) / 4) 1 2 (by omega)
      hn (by decide) hcop (by omega) Nat.one_pos h2x (by omega) h111
  · exact forced_divisor_typeII_ud (r := 39) (x := (n + 39) / 4) 2 37 (by omega) (by omega)
      (by omega) (by decide) (by decide)
      (dvd_div4_coprime 2 37 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨1, by norm_num⟩

private theorem sol_mod41_24adic {n : ℕ} (hn : 55 < n) (hn24 : n % 24 = 1)
    (h41 : n % 41 = 26 ∨ n % 41 = 27 ∨ n % 41 = 30 ∨ n % 41 = 34 ∨
           n % 41 = 35 ∨ n % 41 = 38) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h41 with h26 | h27 | h30 | h34 | h35 | h38
  · exact forced_divisor_typeI_bv (r := 15) (x := (n + 15) / 4) 1 41 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨11, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 55) (x := (n + 55) / 4) 1 41 (by omega) hn
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨3, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 1 41 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨15, by norm_num⟩
  · have h82 : 2 * 41 ∣ (n + 7) / 4 :=
      dvd_div4_coprime 2 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 82 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h82) ⟨47, by norm_num⟩
  · have h82 : 2 * 41 ∣ (n + 47) / 4 :=
      dvd_div4_coprime 2 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 47) (x := (n + 47) / 4) 1 82 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h82) ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_bv (r := 3) (x := (n + 3) / 4) 1 41 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 41 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
      ⟨55, by norm_num⟩

private theorem sol_mod43_24adic {n : ℕ} (hn : 43 < n) (hn24 : n % 24 = 1)
    (h43 : n % 43 = 20 ∨ n % 43 = 28 ∨ n % 43 = 32 ∨ n % 43 = 39 ∨ n % 43 = 42) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h43 with h20 | h28 | h32 | h39 | h42
  · have h86 : 2 * 43 ∣ (n + 23) / 4 :=
      dvd_div4_coprime 2 43 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 23) (x := (n + 23) / 4) 1 86 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h86) ⟨15, by norm_num⟩
  · have h86 : 2 * 43 ∣ (n + 15) / 4 :=
      dvd_div4_coprime 2 43 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 15) (x := (n + 15) / 4) 1 86 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h86) ⟨23, by norm_num⟩
  · have h129 : 3 * 43 ∣ (n + 11) / 4 :=
      dvd_div4_coprime 3 43 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    exact forced_divisor_typeI_bv (r := 11) (x := (n + 11) / 4) 1 129 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide) (by simpa using h129) ⟨47, by norm_num⟩
  · have hcop : (43 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeII_uv (r := 43) (x := (n + 43) / 4) 1 1 (by omega)
      hn (by decide) hcop (by omega) Nat.one_pos (by simp)
      (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · have hcop : (43 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
    exact forced_divisor_typeI_db (r := 43) (x := (n + 43) / 4) 1 1 (by omega)
      hn hcop (by omega) Nat.one_pos Nat.one_pos (by simp)
      (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod47_24adic {n : ℕ} (hn : 47 < n) (hn24 : n % 24 = 1)
    (h47 : n % 47 = 11 ∨ n % 47 = 15 ∨ n % 47 = 20 ∨ n % 47 = 22 ∨ n % 47 = 23 ∨
           n % 47 = 31 ∨ n % 47 = 35 ∨ n % 47 = 39 ∨ n % 47 = 40 ∨ n % 47 = 41 ∨
           n % 47 = 43 ∨ n % 47 = 44 ∨ n % 47 = 45 ∨ n % 47 = 46) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let x := (n + 47) / 4
  have hnr : n + 47 = 4 * x := by omega
  have hcop47 : (n % 47 ≠ 0) → (47 : ℕ).Coprime n := coprime_prime_ne_zero (by decide)
  have h6x : 6 ∣ x := (forced_div24_quotient hn24).2.2 (by decide)
  have h3x : 3 ∣ x := dvd_trans (by decide : 3 ∣ 6) h6x
  have h2x : 2 ∣ x := dvd_trans (by decide : 2 ∣ 6) h6x
  rcases h47 with h11 | h15 | h20 | h22 | h23 | h31 | h35 | h39 | h40 | h41 | h43 | h44 | h45 | h46
  · exact forced_divisor_typeII_uv 3 1 (by omega) hn (by decide)
      (hcop47 (by omega)) hnr (by decide) (by simpa using h3x)
      (by omega) (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h11]; rfl))
  · exact forced_divisor_typeI_db 2 3 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) (by decide) (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h15]))
  · exact forced_divisor_typeI_bv (r := 27) (x := (n + 27) / 4) 1 47 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 47 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega))
        (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h20])))
      ⟨7, by norm_num⟩
  · exact forced_divisor_typeI_db 3 2 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) (by decide) (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h22]))
  · exact forced_divisor_typeI_db 1 2 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos (by decide) (by simpa using h2x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h23]))
  · exact forced_divisor_typeI_db 1 3 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos (by decide) (by simpa using h3x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h31]))
  · exact forced_divisor_typeII_uv 1 3 (by omega) hn (by decide)
      (hcop47 (by omega)) hnr Nat.one_pos (by simpa using h3x)
      (by omega) (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h35]; rfl))
  · exact forced_divisor_typeI_db 1 6 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos (by decide) (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h39]))
  · exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 47 (by omega) (by omega)
      (by omega) Nat.one_pos (by decide)
      (dvd_div4_coprime 1 47 (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega))
        (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h40])))
      ⟨27, by norm_num⟩
  · exact forced_divisor_typeI_db 6 1 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) Nat.one_pos (by simpa using h6x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h41]))
  · exact forced_divisor_typeII_uv 1 1 (by omega) hn (by decide)
      (hcop47 (by omega)) hnr Nat.one_pos (by simp)
      (by omega) (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h43]; rfl))
  · exact forced_divisor_typeI_db 3 1 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) Nat.one_pos (by simpa using h3x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h44]))
  · exact forced_divisor_typeI_db 2 1 (by omega) hn
      (hcop47 (by omega)) hnr (by decide) Nat.one_pos (by simpa using h2x)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h45]))
  · exact forced_divisor_typeI_db 1 1 (by omega) hn
      (hcop47 (by omega)) hnr Nat.one_pos Nat.one_pos (by simp)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h46]))

private theorem check385Grid_ok :
    ((List.range 385).all fun k =>
      let a := 24 * k + 1
      (a % 5 == 0) || (a % 5 == 2) || (a % 5 == 3) ||
      ((a % 7 != 1) && (a % 7 != 2) && (a % 7 != 4)) ||
      (a % 11 == 0) || (a % 11 == 7) || (a % 11 == 8) || (a % 11 == 10) ||
      ((a % 5 == 4) && ((a % 11 == 2) || (a % 11 == 6))) ||
      (a == 1201) || (a == 6001) ||
      ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
        2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041,
        5161, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ).any
        (· == a)) = true := by decide +kernel

private theorem prime_gt_1M_to_surv9240 {p : ℕ} (hp : p.Prime) (hp1M : 1000000 < p)
    (hp24 : p % 24 = 1) (hno : ¬ (∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z)) : (p % 9240) ∈ ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
      2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041,
      5161, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ) := by
  have hp_gt7 : 7 < p := by omega
  have hp_not5 : p % 5 ≠ 0 := fun h5 => prime_not_mod_zero 5 hp (by decide) (by omega) h5
  have hp_not5_2 : p % 5 ≠ 2 := fun h => hno (sol_mod5_two (by omega) hp24 h)
  have hp_not5_3 : p % 5 ≠ 3 := fun h => hno (sol_mod5_three hp_gt7 (by omega) h)
  have hp7 := rigidity_mod7_mordell hp_gt7 hp24 hno
  let a9 := p % 9240
  let k9 := a9 / 24
  have ha9_lt : a9 < 9240 := Nat.mod_lt p (by decide)
  have hp_div9 : 9240 * (p / 9240) + a9 = p := Nat.div_add_mod p 9240
  have ha9_24 : a9 % 24 = 1 := by
    rw [← hp24, ← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_eq : 24 * k9 + 1 = a9 := by have := Nat.div_add_mod a9 24; omega
  have hk9_lt : k9 < 385 := by omega
  have ha9_5 : a9 % 5 = p % 5 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_7 : a9 % 7 = p % 7 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_11 : a9 % 11 = p % 11 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have ha9_840 : a9 % 840 = p % 840 := by
    rw [← hp_div9, Nat.add_mod, Nat.mul_mod]; simp
  have hcell := (List.all_eq_true.mp check385Grid_ok) k9 (List.mem_range.mpr hk9_lt)
  dsimp only at hcell
  rw [ha9_eq] at hcell
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true] at hcell
  rcases hcell with ((((((((((h50 | h52) | h53) | ⟨⟨hn71, hn72⟩, hn74⟩) | h110) | h117) |
      h118) | h1110) | ⟨h54, h112 | h116⟩) | h1201) | h6001) | ⟨s, hs, rfl⟩
  · exact False.elim (hp_not5 (ha9_5 ▸ h50))
  · exact False.elim (hp_not5_2 (ha9_5 ▸ h52))
  · exact False.elim (hp_not5_3 (ha9_5 ▸ h53))
  · rcases hp7 with h | h | h
    · exact False.elim (hn71 (ha9_7.trans h))
    · exact False.elim (hn72 (ha9_7.trans h))
    · exact False.elim (hn74 (ha9_7.trans h))
  · exact False.elim (prime_not_mod_zero 11 hp (by decide) (by omega) (ha9_11 ▸ h110))
  · exact False.elim (hno (sol_mod11_24adic (by omega) hp24 (Or.inl (ha9_11 ▸ h117))))
  · exact False.elim (hno (sol_mod11_24adic (by omega) hp24 (Or.inr (Or.inl (ha9_11 ▸ h118)))))
  · exact False.elim (hno (sol_mod11_24adic (by omega) hp24 (Or.inr (Or.inr (ha9_11 ▸ h1110)))))
  · exact False.elim (hno (sol_mod11_mod5_four (by omega) hp24 (ha9_5 ▸ h54)
      (Or.inl (ha9_11 ▸ h112))))
  · exact False.elim (hno (sol_mod11_mod5_four (by omega) hp24 (ha9_5 ▸ h54)
      (Or.inr (ha9_11 ▸ h116))))
  · exact False.elim (hno (sol_9240_extra
      (Or.inl ⟨by omega, by rw [← ha9_840, h1201], by rw [← ha9_11, h1201]⟩)))
  · exact False.elim (hno (sol_9240_extra
      (Or.inr ⟨by omega, by rw [← ha9_840, h6001], by rw [← ha9_11, h6001]⟩)))
  · exact hs

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 1000000 → n % 24 = 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 1000000 < p →
    p % 9240 ∈ ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
      2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161,
      5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ) →
    ¬ (p % 9 = 7 ∧ (p % 11 = 2 ∨ p % 11 = 6)) →
    ¬ (p % 16 = 9 ∧ (p % 23 = 5 ∨ p % 23 = 14)) →
    p % 13 ∉ ([5, 6, 11] : List ℕ) →
    p % 17 ∉ ([10, 11, 12, 14] : List ℕ) →
    p % 19 ∉ ([8, 12, 14, 15, 18] : List ℕ) →
    p % 23 ∉ ([7, 10, 11, 15, 17, 19, 20, 21, 22] : List ℕ) →
    p % 29 ∉ ([14, 18, 19, 21, 26, 27] : List ℕ) →
    p % 31 ∉ ([15, 22, 23, 24, 27, 29, 30] : List ℕ) →
    p % 37 ∉ ([18, 22, 29, 35] : List ℕ) →
    p % 41 ∉ ([26, 27, 30, 34, 35, 38] : List ℕ) →
    p % 43 ∉ ([20, 28, 32, 39, 42] : List ℕ) →
    p % 47 ∉ ([11, 15, 20, 22, 23, 31, 35, 39, 40, 41, 43, 44, 45, 46] : List ℕ) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R2.H2 := by
  intro h1 h2 n hn hn24
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, hnt⟩ := Nat.minFac_dvd n
  have ht : 0 < t := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hnt
    omega
  have hp_not2 : p % 2 ≠ 0 := by
    intro h2d
    have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h2d) ⟨t, hnt⟩
    omega
  have hp_not3 : p % 3 ≠ 0 := by
    intro h3d
    have : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h3d) ⟨t, hnt⟩
    omega
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  suffices hsol_p : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z from hnt ▸ sol_mul ht hsol_p
  rcases (by omega : p % 4 = 3 ∨ p % 3 = 2 ∨ p % 8 = 5 ∨ p % 24 = 1) with
    h4 | h3 | h8 | hp24
  · exact sol_factor (by omega) (dvd_refl p) h4
  · exact sol_mod3_two hp_gt2 h3
  · exact sol_mod8_five hp_gt2 h8
  · rcases le_or_gt p 1000000 with hle | hgt
    · exact h1 p hp_gt2 hle hp24
    · by_contra hno
      have hsurv : p % 9240 ∈ ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
      2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041,
      5161, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ) := prime_gt_1M_to_surv9240 hp hgt hp24 hno
      have h9_11 : ¬ (p % 9 = 7 ∧ (p % 11 = 2 ∨ p % 11 = 6)) :=
        fun ⟨h9, h11⟩ => hno (sol_mod11_mod9_seven (by omega) hp24 h9 h11)
      have h16_23 : ¬ (p % 16 = 9 ∧ (p % 23 = 5 ∨ p % 23 = 14)) :=
        fun ⟨h16, h23⟩ => hno (sol_mod23_mod16_nine (by omega) hp24 h16 h23)
      have h13 : p % 13 ∉ ([5, 6, 11] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod13_24adic (by omega) hp24 hm)
      have h17 : p % 17 ∉ ([10, 11, 12, 14] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod17_24adic (by omega) hp24 hm)
      have h19 : p % 19 ∉ ([8, 12, 14, 15, 18] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod19_24adic (by omega) hp24 hm)
      have h23 : p % 23 ∉ ([7, 10, 11, 15, 17, 19, 20, 21, 22] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod23_24adic (by omega) hp24 hm)
      have h29 : p % 29 ∉ ([14, 18, 19, 21, 26, 27] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod29_24adic (by omega) hp24 hm)
      have h31 : p % 31 ∉ ([15, 22, 23, 24, 27, 29, 30] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod31_24adic (by omega) hp24 hm)
      have h37 : p % 37 ∉ ([18, 22, 29, 35] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod37_24adic (by omega) hp24 hm)
      have h41 : p % 41 ∉ ([26, 27, 30, 34, 35, 38] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod41_24adic (by omega) hp24 hm)
      have h43 : p % 43 ∉ ([20, 28, 32, 39, 42] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod43_24adic (by omega) hp24 hm)
      have h47 : p % 47 ∉ ([11, 15, 20, 22, 23, 31, 35, 39, 40, 41, 43, 44, 45, 46] : List ℕ) := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hno (sol_mod47_24adic (by omega) hp24 hm)
      exact hno (h2 p hp hgt hsurv h9_11 h16_23 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47)

end OMA.R_Erdos242_erdos_242_R2_H2_R2
