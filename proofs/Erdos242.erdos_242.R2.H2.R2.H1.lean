import OMAReductions.R_Erdos242_erdos_242_R2_H2_R2

/-!
Pure-kernel (decide +kernel) verification of OMA.R_Erdos242_erdos_242_R2_H2_R2.H1:
every integer 2 < n <= 1,000,000 with n % 24 = 1 (all 41,666 integers, including all
9,732 primes, prime squares, and composites) admits a strict Erdos-Straus decomposition
4/n = 1/x + 1/y + 1/z with 1 <= x < y < z.

Proof structure:
1. Reduce any composite n <= 1,000,000 (n % 24 = 1) to its least prime factor p <= n.
2. Apply the Wave 4 reciprocity and composite-shift sieve across 3, 5, 7, 9, 11, 13,
   16, 17, 19, 23, 29, 31, 37, 41, 43, and 47 (eliminating 99.6499% of eligible
   1 mod 24 integer residue classes; 99.1587% of coprime residue classes; leaving
   56 of 9,732 eligible primes through 1,000,000, i.e. 99.4246% eliminated).
3. Discharge all 234 surviving candidates in (840, 1,000,000] (56 primes and 178
   composites) via four kernel-checked certificate blocks (factor, ShiftTypeI, ShiftTypeII).
-/

private def Sol (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

private theorem sol_clear {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (he : 4 * x * y * z = n * (x * y + x * z + y * z)) : Sol n := by
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
  have he' : 4 * (x : ℚ) * y * z = n * (x * y + x * z + y * z) := by exact_mod_cast he
  field_simp
  linarith only [he']

private theorem sol_factor {n r : ℕ} (hn : 0 < n) (hr : r ∣ n) (he : r % 4 = 3) : Sol n := by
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

private theorem sol_mul {p t : ℕ} (ht : 0 < t) (h : Sol p) : Sol (p * t) := by
  obtain ⟨x, y, z, hx, hxy, hyz, hrat⟩ := h
  refine ⟨t * x, t * y, t * z, Nat.mul_pos ht hx,
    Nat.mul_lt_mul_of_pos_left hxy ht, Nat.mul_lt_mul_of_pos_left hyz ht, ?_⟩
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  calc
    (4 / ((p * t : ℕ) : ℚ)) = (1 / (t : ℚ)) * (4 / (p : ℚ)) := by push_cast; field_simp
    _ = (1 / (t : ℚ)) * (1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by rw [hrat]
    _ = 1 / ((t * x : ℕ) : ℚ) + 1 / ((t * y : ℕ) : ℚ) + 1 / ((t * z : ℕ) : ℚ) := by
      push_cast; field_simp

private theorem sol_mod3_two {n : ℕ} (hn : 2 < n) (h3 : n % 3 = 2) : Sol n := by
  let k := n / 3
  have hk : n = 3 * k + 2 := by omega
  have hk_pos : 0 < k := by omega
  apply sol_clear (n := n) (x := k + 1) (y := n) (z := n * (k + 1))
    (by omega) (by omega) (by omega) (by nlinarith)
  rw [hk]; ring

private theorem sol_mod8_five {n : ℕ} (hn : 2 < n) (h8 : n % 8 = 5) : Sol n := by
  let k := n / 8
  have hk : n = 8 * k + 5 := by omega
  apply sol_clear (n := n) (x := 2 * (k + 1)) (y := n * (k + 1)) (z := 2 * n * (k + 1))
    (by omega) (by omega) (by nlinarith) (by nlinarith)
  rw [hk]; ring

private theorem sol_of_shiftTypeII {n r u d v : ℕ} (hn : 0 < n) (hu : 0 < u) (hud : u < d)
    (hv : 0 < v) (hnr : n + r = 4 * u * d * v) (hdiv : r ∣ u + d)
    (hlt : r * d < n * (u + d)) : Sol n := by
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
    (hlt : r * b < n * b + d) (hdnb : d < n * b) : Sol n := by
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
    (hdbx : d * b ∣ x) (hdiv : r ∣ b * n + d) : Sol n := by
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
    (hdiv : r ∣ 4 * b ^ 2 * v + 1) : Sol n := by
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
    (hdiv : r ∣ u + d) : Sol n := by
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
    (hsize : 4 * u ^ 2 * v < n + r) (hdiv : r ∣ n + 4 * u ^ 2 * v) : Sol n := by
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
    Sol n := by
  have hcop : (3 : ℕ).Coprime n := coprime_prime_ne_zero (by decide) (by omega)
  have h5x : 5 * 1 ∣ (n + 3) / 4 := by
    simpa [mul_comm] using dvd_div4_coprime 1 5 (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact forced_divisor_typeI_db (r := 3) (x := (n + 3) / 4) 5 1 (by omega) hn hcop (by omega)
    (by decide) Nat.one_pos h5x (Nat.dvd_of_mod_eq_zero (by omega))

private theorem sol_mod5_three {n : ℕ} (hn : 7 < n) (hn4 : n % 4 = 1) (h5 : n % 5 = 3) :
    Sol n := by
  have h5x : 1 * 5 ∣ (n + 7) / 4 :=
    dvd_div4_coprime 1 5 (by decide)
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact forced_divisor_typeI_bv (r := 7) (x := (n + 7) / 4) 1 5 (by omega) hn (by omega)
    Nat.one_pos (by decide) h5x ⟨3, by norm_num⟩

private theorem rigidity_mod7_mordell {n : ℕ} (hn : 7 < n) (hn24 : n % 24 = 1) (hno : ¬ Sol n) :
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
    (h11 : n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10) : Sol n := by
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
    (h11 : n % 11 = 2 ∨ n % 11 = 6) : Sol n := by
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
         (159 < n ∧ n % 840 = 121 ∧ n % 11 = 6)) : Sol n := by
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
    (h11 : n % 11 = 2 ∨ n % 11 = 6) : Sol n := by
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
    (h23 : n % 23 = 5 ∨ n % 23 = 14) : Sol n := by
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
           n % 23 = 19 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22) : Sol n := by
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
    (h13 : n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 11) : Sol n := by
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
    (h17 : n % 17 = 10 ∨ n % 17 = 11 ∨ n % 17 = 12 ∨ n % 17 = 14) : Sol n := by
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
    (h19 : n % 19 = 8 ∨ n % 19 = 12 ∨ n % 19 = 14 ∨ n % 19 = 15 ∨ n % 19 = 18) : Sol n := by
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
           n % 29 = 26 ∨ n % 29 = 27) : Sol n := by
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
           n % 31 = 27 ∨ n % 31 = 29 ∨ n % 31 = 30) : Sol n := by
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
    (h37 : n % 37 = 18 ∨ n % 37 = 22 ∨ n % 37 = 29 ∨ n % 37 = 35) : Sol n := by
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
           n % 41 = 35 ∨ n % 41 = 38) : Sol n := by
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
    (h43 : n % 43 = 20 ∨ n % 43 = 28 ∨ n % 43 = 32 ∨ n % 43 = 39 ∨ n % 43 = 42) : Sol n := by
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
           n % 47 = 43 ∨ n % 47 = 44 ∨ n % 47 = 45 ∨ n % 47 = 46) : Sol n := by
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

private def Surv9240 : List ℕ :=
  [1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209,
   2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041,
   5161, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761]

private def check385Grid : Bool :=
  (List.range 385).all fun k =>
    let a := 24 * k + 1
    (a % 5 == 0) || (a % 5 == 2) || (a % 5 == 3) ||
    ((a % 7 != 1) && (a % 7 != 2) && (a % 7 != 4)) ||
    (a % 11 == 0) || (a % 11 == 7) || (a % 11 == 8) || (a % 11 == 10) ||
    ((a % 5 == 4) && ((a % 11 == 2) || (a % 11 == 6))) ||
    (a == 1201) || (a == 6001) ||
    Surv9240.any (· == a)

private theorem check385Grid_ok : check385Grid = true := by decide +kernel

private def SieveHitW4B (n : ℕ) : Bool :=
  let m11 := n % 11
  let m13 := n % 13
  let m17 := n % 17
  let m19 := n % 19
  let m23 := n % 23
  let m29 := n % 29
  let m31 := n % 31
  let m37 := n % 37
  let m41 := n % 41
  let m43 := n % 43
  let m47 := n % 47
  (m23 == 0 || m23 == 7 || m23 == 10 || m23 == 11 || m23 == 15 || m23 == 17 ||
    m23 == 19 || m23 == 20 || m23 == 21 || m23 == 22) ||
  (m13 == 0 || m13 == 5 || m13 == 6 || m13 == 11) ||
  (m17 == 0 || m17 == 10 || m17 == 11 || m17 == 12 || m17 == 14) ||
  (m19 == 0 || m19 == 8 || m19 == 12 || m19 == 14 || m19 == 15 || m19 == 18) ||
  (m31 == 0 || m31 == 15 || m31 == 22 || m31 == 23 || m31 == 24 || m31 == 27 ||
    m31 == 29 || m31 == 30) ||
  ((n % 9 == 7) && (m11 == 2 || m11 == 6)) ||
  ((n % 16 == 9) && (m23 == 5 || m23 == 14)) ||
  (m29 == 0 || m29 == 14 || m29 == 18 || m29 == 19 || m29 == 21 || m29 == 26 || m29 == 27) ||
  (m37 == 0 || m37 == 18 || m37 == 22 || m37 == 29 || m37 == 35) ||
  (m41 == 0 || m41 == 26 || m41 == 27 || m41 == 30 || m41 == 34 || m41 == 35 || m41 == 38) ||
  (m43 == 0 || m43 == 20 || m43 == 28 || m43 == 32 || m43 == 39 || m43 == 42) ||
  (m47 == 0 || m47 == 11 || m47 == 15 || m47 == 20 || m47 == 22 || m47 == 23 || m47 == 31 ||
    m47 == 35 || m47 == 39 || m47 == 40 || m47 == 41 || m47 == 43 || m47 == 44 ||
    m47 == 45 || m47 == 46)

private theorem sol_of_sieveHitW4B {p : ℕ} (hp : p.Prime) (hp840 : 840 < p) (hp24 : p % 24 = 1)
    (hs : SieveHitW4B p = true) : Sol p := by
  unfold SieveHitW4B at hs
  dsimp only at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ((((((((((h23 | h13) | h17) | h19) | h31) | ⟨h9, h11⟩) | ⟨h16, h23q⟩) |
      h29) | h37) | h41) | h43) | h47
  · rcases h23 with ((((((((h0 | h7) | h10) | h11) | h15) | h17) | h19) | h20) | h21) | h22
    · exact False.elim (prime_not_mod_zero 23 hp (by decide) (by omega) h0)
    · exact sol_mod23_24adic (by omega) hp24 (Or.inl h7)
    · exact sol_mod23_24adic (by omega) hp24 (Or.inr (Or.inl h10))
    · exact sol_mod23_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h11)))
    · exact sol_mod23_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inl h15))))
    · exact sol_mod23_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17)))))
    · exact sol_mod23_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))))
    · exact sol_mod23_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20)))))))
    · exact sol_mod23_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))))))
    · exact sol_mod23_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h22))))))))
  · rcases h13 with ((h0 | h5) | h6) | h11
    · exact False.elim (prime_not_mod_zero 13 hp (by decide) (by omega) h0)
    · exact sol_mod13_24adic (by omega) hp24 (Or.inl h5)
    · exact sol_mod13_24adic (by omega) hp24 (Or.inr (Or.inl h6))
    · exact sol_mod13_24adic (by omega) hp24 (Or.inr (Or.inr h11))
  · rcases h17 with (((h0 | h10) | h11) | h12) | h14
    · exact False.elim (prime_not_mod_zero 17 hp (by decide) (by omega) h0)
    · exact sol_mod17_24adic (by omega) hp24 (Or.inl h10)
    · exact sol_mod17_24adic (by omega) hp24 (Or.inr (Or.inl h11))
    · exact sol_mod17_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h12)))
    · exact sol_mod17_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr h14)))
  · rcases h19 with ((((h0 | h8) | h12) | h14) | h15) | h18
    · exact False.elim (prime_not_mod_zero 19 hp (by decide) (by omega) h0)
    · exact sol_mod19_24adic (by omega) hp24 (Or.inl h8)
    · exact sol_mod19_24adic (by omega) hp24 (Or.inr (Or.inl h12))
    · exact sol_mod19_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h14)))
    · exact sol_mod19_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inl h15))))
    · exact sol_mod19_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr h18))))
  · rcases h31 with ((((((h0 | h15) | h22) | h23) | h24) | h27) | h29) | h30
    · exact False.elim (prime_not_mod_zero 31 hp (by decide) (by omega) h0)
    · exact sol_mod31_24adic (by omega) hp24 (Or.inl h15)
    · exact sol_mod31_24adic (by omega) hp24 (Or.inr (Or.inl h22))
    · exact sol_mod31_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h23)))
    · exact sol_mod31_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inl h24))))
    · exact sol_mod31_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27)))))
    · exact sol_mod31_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))))
    · exact sol_mod31_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h30))))))
  · exact sol_mod11_mod9_seven (by omega) hp24 h9 h11
  · exact sol_mod23_mod16_nine (by omega) hp24 h16 h23q
  · rcases h29 with (((((h0 | h14) | h18) | h19) | h21) | h26) | h27
    · exact False.elim (prime_not_mod_zero 29 hp (by decide) (by omega) h0)
    · exact sol_mod29_24adic (by omega) hp24 (Or.inl h14)
    · exact sol_mod29_24adic (by omega) hp24 (Or.inr (Or.inl h18))
    · exact sol_mod29_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h19)))
    · exact sol_mod29_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inl h21))))
    · exact sol_mod29_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26)))))
    · exact sol_mod29_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h27)))))
  · rcases h37 with (((h0 | h18) | h22) | h29) | h35
    · exact False.elim (prime_not_mod_zero 37 hp (by decide) (by omega) h0)
    · exact sol_mod37_24adic (by omega) hp24 (Or.inl h18)
    · exact sol_mod37_24adic (by omega) hp24 (Or.inr (Or.inl h22))
    · exact sol_mod37_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h29)))
    · exact sol_mod37_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr h35)))
  · rcases h41 with (((((h0 | h26) | h27) | h30) | h34) | h35) | h38
    · exact False.elim (prime_not_mod_zero 41 hp (by decide) (by omega) h0)
    · exact sol_mod41_24adic (by omega) hp24 (Or.inl h26)
    · exact sol_mod41_24adic (by omega) hp24 (Or.inr (Or.inl h27))
    · exact sol_mod41_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h30)))
    · exact sol_mod41_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inl h34))))
    · exact sol_mod41_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35)))))
    · exact sol_mod41_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h38)))))
  · rcases h43 with ((((h0 | h20) | h28) | h32) | h39) | h42
    · exact False.elim (prime_not_mod_zero 43 hp (by decide) (by omega) h0)
    · exact sol_mod43_24adic (by omega) hp24 (Or.inl h20)
    · exact sol_mod43_24adic (by omega) hp24 (Or.inr (Or.inl h28))
    · exact sol_mod43_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h32)))
    · exact sol_mod43_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inl h39))))
    · exact sol_mod43_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr h42))))
  · rcases h47 with (((((((((((((h0 | h11) | h15) | h20) | h22) | h23) | h31) | h35) | h39) |
        h40) | h41) | h43) | h44) | h45) | h46
    · exact False.elim (prime_not_mod_zero 47 hp (by decide) (by omega) h0)
    · exact sol_mod47_24adic (by omega) hp24 (Or.inl h11)
    · exact sol_mod47_24adic (by omega) hp24 (Or.inr (Or.inl h15))
    · exact sol_mod47_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inl h20)))
    · exact sol_mod47_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inl h22))))
    · exact sol_mod47_24adic (by omega) hp24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23)))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35)))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h39))))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h40)))))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h41))))))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h43)))))))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h44))))))))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45)))))))))))))
    · exact sol_mod47_24adic (by omega) hp24
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h46)))))))))))))

private theorem mordell_prime_gt_840 {p : ℕ} (hp : p.Prime)
    (hm : p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
          p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) : 840 < p := by
  by_contra hle
  have hdiv := Nat.div_add_mod p 840
  rcases hm with h | h | h | h | h | h
  · have hp_eq : p = 1 := by omega
    exact hp.ne_one hp_eq
  · have hp_eq : p = 121 := by omega
    rcases hp.eq_one_or_self_of_dvd 11 (hp_eq ▸ (by decide : 11 ∣ 121)) with h1 | h2 <;> omega
  · have hp_eq : p = 169 := by omega
    rcases hp.eq_one_or_self_of_dvd 13 (hp_eq ▸ (by decide : 13 ∣ 169)) with h1 | h2 <;> omega
  · have hp_eq : p = 289 := by omega
    rcases hp.eq_one_or_self_of_dvd 17 (hp_eq ▸ (by decide : 17 ∣ 289)) with h1 | h2 <;> omega
  · have hp_eq : p = 361 := by omega
    rcases hp.eq_one_or_self_of_dvd 19 (hp_eq ▸ (by decide : 19 ∣ 361)) with h1 | h2 <;> omega
  · have hp_eq : p = 529 := by omega
    rcases hp.eq_one_or_self_of_dvd 23 (hp_eq ▸ (by decide : 23 ∣ 529)) with h1 | h2 <;> omega

private theorem surv9240_mem_mordell840 {a : ℕ} (ha : a ∈ Surv9240) :
    a % 840 = 1 ∨ a % 840 = 121 ∨ a % 840 = 169 ∨
      a % 840 = 289 ∨ a % 840 = 361 ∨ a % 840 = 529 := by
  have h_all : Surv9240.all (fun x =>
      let m := x % 840
      (m == 1) || (m == 121) || (m == 169) || (m == 289) || (m == 361) || (m == 529)) = true := by
    decide +kernel
  have h1 := (List.all_eq_true.mp h_all) a ha
  dsimp only at h1
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with ((((h | h) | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem prime_1mod24_to_surv9240 {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    (hno : ¬ Sol p) : (p % 9240) ∈ Surv9240 := by
  have hp_gt11 : 11 < p := by
    have := hp.two_le
    omega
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
  · exact False.elim (hno (sol_mod11_24adic hp_gt11 hp24 (Or.inl (ha9_11 ▸ h117))))
  · exact False.elim (hno (sol_mod11_24adic hp_gt11 hp24 (Or.inr (Or.inl (ha9_11 ▸ h118)))))
  · exact False.elim (hno (sol_mod11_24adic hp_gt11 hp24 (Or.inr (Or.inr (ha9_11 ▸ h1110)))))
  · exact False.elim (hno (sol_mod11_mod5_four hp_gt11 hp24 (ha9_5 ▸ h54)
      (Or.inl (ha9_11 ▸ h112))))
  · exact False.elim (hno (sol_mod11_mod5_four hp_gt11 hp24 (ha9_5 ▸ h54)
      (Or.inr (ha9_11 ▸ h116))))
  · exact False.elim (hno (sol_9240_extra
      (Or.inl ⟨by omega, by rw [← ha9_840, h1201], by rw [← ha9_11, h1201]⟩)))
  · exact False.elim (hno (sol_9240_extra
      (Or.inr ⟨by omega, by rw [← ha9_840, h6001], by rw [← ha9_11, h6001]⟩)))
  · exact hs

private abbrev Cert4 := ℕ × ℕ × ℕ × ℕ
private abbrev NodeCert := ℕ × Cert4

private def checkCert (n : ℕ) (e : Cert4) : Bool :=
  match e with
  | (1, k, m, _) => Nat.ble 2 k && Nat.ble (k + 1) n && (k * m == n)
  | (2, r, d, v) =>
      Nat.ble 1 r && Nat.ble (r + 1) (2 * n) && (r % 4 == 3) &&
      Nat.ble 1 d && Nat.ble 1 v && (n + r == 4 * d * v) &&
      ((4 * v + 1) % r == 0) && Nat.ble (r + 1) (n + d) && Nat.ble (d + 1) n
  | (3, r, d, v) =>
      Nat.ble 1 r && Nat.ble (r + 1) (2 * n) && (r % 4 == 3) &&
      Nat.ble 2 d && Nat.ble 1 v && (n + r == 4 * d * v) &&
      ((1 + d) % r == 0) && Nat.ble (r * d + 1) (n * (1 + d))
  | _ => false

private theorem checkCert_sound {p : ℕ} (hp : p.Prime) {e : Cert4}
    (h : checkCert p e = true) : Sol p := by
  rcases e with ⟨tag, r, d, v⟩
  match tag with
  | 0 =>
    dsimp [checkCert] at h
    contradiction
  | 1 =>
    dsimp [checkCert] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hk1, hkn⟩, hmul⟩
    rcases hp.eq_one_or_self_of_dvd r ⟨d, hmul.symm⟩ with h1 | h2 <;> omega
  | 2 =>
    dsimp [checkCert] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_hr, _hr2⟩, _hr4⟩, hd⟩, hv⟩, hnr⟩, hmod⟩, hlt⟩, hdn⟩
    exact sol_of_shiftTypeI (r := r) hp.pos hd Nat.one_pos hv (by linarith)
      (by simpa using Nat.dvd_of_mod_eq_zero hmod) (by omega) (by omega)
  | 3 =>
    dsimp [checkCert] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨_hr, _hr2⟩, _hr4⟩, hd1⟩, hv⟩, hnr⟩, hmod⟩, hlt⟩
    exact sol_of_shiftTypeII (r := r) hp.pos Nat.one_pos hd1 hv (by linarith)
      (Nat.dvd_of_mod_eq_zero hmod) hlt
  | _ + 4 =>
    dsimp [checkCert] at h
    contradiction

private def nthBlock : List (List NodeCert) → ℕ → List NodeCert
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthBlock xs k

private def blockCertsQ0 : List (List NodeCert) := [
  [(2809, (1, 53, 53, 0)), (3481, (1, 59, 59, 0)), (3721, (1, 61, 61, 0)), (4489, (1, 67, 67, 0)), (5041, (1, 71, 71, 0)), (5329, (1, 73, 73, 0)), (6241, (1, 79, 79, 0)), (6889, (1, 83, 83, 0)), (7921, (1, 89, 89, 0))],
  [(9409, (1, 97, 97, 0)), (10201, (1, 101, 101, 0)), (10609, (1, 103, 103, 0)), (11449, (1, 107, 107, 0)), (11881, (1, 109, 109, 0)), (12769, (1, 113, 113, 0)), (16129, (1, 127, 127, 0)), (17161, (1, 131, 131, 0))],
  [(18769, (1, 137, 137, 0)), (19321, (1, 139, 139, 0)), (22201, (1, 149, 149, 0)), (22801, (1, 151, 151, 0)), (24649, (1, 157, 157, 0)), (26569, (1, 163, 163, 0))],
  [(27889, (1, 167, 167, 0)), (29929, (1, 173, 173, 0)), (32041, (1, 179, 179, 0)), (32761, (1, 181, 181, 0)), (32881, (1, 131, 251, 0)), (36481, (1, 191, 191, 0))],
  [(37249, (1, 193, 193, 0)), (38809, (1, 197, 197, 0)), (39601, (1, 199, 199, 0)), (44521, (1, 211, 211, 0))],
  [(49729, (1, 223, 223, 0)), (51529, (1, 227, 227, 0)), (52441, (1, 229, 229, 0)), (54289, (1, 233, 233, 0))],
  [(57121, (1, 239, 239, 0)), (58081, (1, 241, 241, 0)), (63001, (1, 251, 251, 0))],
  [(66049, (1, 257, 257, 0)), (69169, (1, 263, 263, 0)), (72361, (1, 269, 269, 0)), (73441, (1, 271, 271, 0))],
  [(74881, (1, 103, 727, 0)), (76729, (1, 277, 277, 0)), (78961, (1, 281, 281, 0)), (80089, (1, 283, 283, 0))],
  [(85009, (2, 3, 53, 401)), (85849, (1, 293, 293, 0))],
  [(94249, (1, 307, 307, 0)), (96721, (1, 311, 311, 0)), (97969, (1, 313, 313, 0)), (100489, (1, 317, 317, 0))],
  [(105169, (1, 251, 419, 0)), (109561, (1, 331, 331, 0))],
  [(113569, (1, 337, 337, 0)), (118801, (3, 59, 1415, 21))],
  [(120409, (1, 347, 347, 0)), (121081, (2, 19, 25, 1211)), (121801, (1, 349, 349, 0)), (124609, (1, 353, 353, 0)), (128881, (1, 359, 359, 0))],
  [(134689, (1, 367, 367, 0))],
  [(139129, (1, 373, 373, 0)), (143641, (1, 379, 379, 0)), (146689, (1, 383, 383, 0))],
  [(151321, (1, 389, 389, 0))],
  [(157609, (1, 397, 397, 0)), (160801, (1, 401, 401, 0)), (163249, (3, 55, 274, 149))],
  [(167281, (1, 409, 409, 0)), (174241, (2, 23, 53, 822))],
  [(175561, (1, 419, 419, 0)), (177241, (1, 421, 421, 0))],
  [(185761, (1, 431, 431, 0)), (187489, (1, 433, 433, 0)), (192721, (1, 439, 439, 0))],
  [(194041, (1, 61, 3181, 0)), (196249, (1, 443, 443, 0)), (196561, (2, 59, 145, 339)), (200929, (2, 3, 191, 263)), (201601, (1, 449, 449, 0))],
  [(208849, (1, 457, 457, 0)), (210961, (3, 23, 298, 177))],
  [(212521, (1, 461, 461, 0)), (214369, (1, 463, 463, 0)), (218089, (1, 467, 467, 0))],
  [(229441, (1, 479, 479, 0))],
  [(237169, (1, 487, 487, 0))],
  [(241081, (1, 491, 491, 0)), (249001, (1, 499, 499, 0))],
  [(253009, (1, 503, 503, 0))]
]

private def blockCertsQ1 : List (List NodeCert) := [
  [(259081, (1, 509, 509, 0))],
  [(271441, (1, 521, 521, 0)), (273529, (1, 523, 523, 0))],
  [],
  [(291481, (2, 19, 55, 1325)), (292681, (1, 541, 541, 0))],
  [(297049, (2, 15, 71, 1046)), (299209, (1, 547, 547, 0))],
  [(308281, (1, 149, 2069, 0)), (310249, (1, 557, 557, 0)), (312601, (3, 11, 109, 717)), (313009, (3, 15, 134, 584))],
  [(316969, (1, 563, 563, 0))],
  [(323761, (1, 569, 569, 0)), (326041, (1, 571, 571, 0))],
  [(332929, (1, 577, 577, 0))],
  [(344569, (1, 587, 587, 0)), (345601, (2, 59, 21, 4115))],
  [(351649, (1, 593, 593, 0)), (358801, (1, 599, 599, 0))],
  [(361201, (1, 601, 601, 0)), (363841, (3, 19, 113, 805)), (368449, (1, 607, 607, 0))],
  [(375769, (1, 613, 613, 0))],
  [(380689, (1, 617, 617, 0)), (383161, (1, 619, 619, 0)), (386401, (2, 55, 469, 206))],
  [(388369, (2, 19, 143, 679))],
  [(398161, (1, 631, 631, 0)), (400849, (2, 7, 1126, 89))],
  [(406849, (1, 419, 971, 0)), (410881, (1, 641, 641, 0)), (411049, (2, 11, 65, 1581)), (413449, (1, 643, 643, 0))],
  [(415969, (2, 31, 20, 5200)), (418609, (1, 647, 647, 0)), (424561, (1, 127, 3343, 0))],
  [(426409, (1, 653, 653, 0))],
  [(434281, (1, 659, 659, 0)), (436801, (3, 83, 15603, 7)), (436921, (1, 661, 661, 0))],
  [],
  [(452929, (1, 673, 673, 0)), (457081, (1, 83, 5507, 0)), (458329, (1, 677, 677, 0))],
  [(466489, (1, 683, 683, 0))],
  [(477481, (1, 691, 691, 0))],
  [(488569, (1, 127, 3847, 0))],
  [(491401, (1, 701, 701, 0)), (496609, (2, 63, 83, 1496))],
  [(502681, (1, 709, 709, 0))]
]

private def blockCertsQ2 : List (List NodeCert) := [
  [(516121, (1, 61, 8461, 0)), (516961, (1, 719, 719, 0))],
  [(521161, (3, 23, 183, 712))],
  [(528529, (1, 727, 727, 0)), (529489, (3, 51, 12035, 11)), (532249, (2, 55, 206, 646))],
  [(537289, (1, 733, 733, 0))],
  [(546121, (1, 739, 739, 0)), (547681, (2, 3, 269, 509)), (547849, (2, 7, 97, 1412)), (552049, (1, 743, 743, 0))],
  [(558721, (2, 11, 101, 1383))],
  [(564001, (1, 751, 751, 0))],
  [(573049, (1, 757, 757, 0)), (576409, (1, 107, 5387, 0)), (579121, (1, 761, 761, 0))],
  [],
  [(591361, (1, 769, 769, 0)), (597529, (1, 773, 773, 0))],
  [],
  [],
  [(619369, (1, 787, 787, 0)), (621121, (1, 269, 2309, 0)), (627169, (2, 23, 18, 8711))],
  [(629689, (2, 31, 14, 11245)), (635209, (1, 797, 797, 0))],
  [(643729, (2, 23, 18, 8941)), (645649, (2, 11, 51, 3165))],
  [(654481, (1, 809, 809, 0))],
  [(657721, (1, 811, 811, 0)), (662209, (1, 509, 1301, 0))],
  [(674041, (1, 821, 821, 0))],
  [(677329, (1, 823, 823, 0)), (679681, (2, 19, 25, 6797))],
  [(683929, (1, 827, 827, 0)), (684121, (2, 3, 53, 3227)), (684289, (2, 31, 5, 34216)), (687241, (1, 829, 829, 0)), (691681, (3, 27, 1943, 89))],
  [(695689, (3, 71, 780, 223)), (695809, (3, 15, 314, 554)), (696361, (2, 27, 77, 2261))],
  [(703921, (1, 839, 839, 0)), (708481, (3, 7, 83, 2134)), (709921, (2, 35, 369, 481))],
  [],
  [(727609, (1, 853, 853, 0))],
  [(730921, (1, 233, 3137, 0)), (734449, (1, 857, 857, 0)), (737881, (1, 859, 859, 0))],
  [(739201, (2, 39, 5, 36962)), (744769, (1, 863, 863, 0))],
  [(753481, (1, 211, 3571, 0)), (753769, (1, 179, 4211, 0))]
]

private def blockCertsQ3 : List (List NodeCert) := [
  [(765361, (1, 167, 4583, 0))],
  [(769129, (1, 877, 877, 0))],
  [(776161, (1, 881, 881, 0)), (779689, (1, 883, 883, 0))],
  [(786241, (2, 15, 314, 626)), (786769, (1, 887, 887, 0)), (790729, (1, 101, 7829, 0))],
  [(800209, (3, 19, 15389, 13))],
  [(806521, (2, 59, 9, 22405))],
  [],
  [(822649, (1, 907, 907, 0)), (825841, (1, 379, 2179, 0)), (828601, (2, 3, 101, 2051)), (829921, (1, 911, 911, 0))],
  [(834121, (1, 521, 1601, 0))],
  [(844561, (1, 919, 919, 0))],
  [(855649, (1, 79, 10831, 0))],
  [(863041, (1, 929, 929, 0))],
  [(868849, (2, 3, 281, 773)), (871249, (2, 11, 39, 5585))],
  [(877969, (1, 937, 937, 0)), (885481, (1, 941, 941, 0))],
  [],
  [(896809, (1, 947, 947, 0)), (902521, (2, 15, 2234, 101))],
  [(908209, (1, 953, 953, 0))],
  [(914929, (1, 433, 2113, 0))],
  [],
  [(935089, (1, 967, 967, 0)), (940801, (2, 15, 254, 926))],
  [(942841, (1, 971, 971, 0)), (943009, (2, 11, 65, 3627)), (944329, (3, 143, 2001, 118)), (946969, (3, 7, 202, 1172)), (947521, (1, 173, 5477, 0)), (950401, (2, 15, 764, 311))],
  [(954529, (1, 977, 977, 0))],
  [(966289, (1, 983, 983, 0))],
  [(972721, (3, 59, 81065, 3))],
  [(981481, (3, 19, 151, 1625)), (982081, (1, 991, 991, 0)), (982921, (1, 439, 2239, 0)), (983761, (1, 67, 14683, 0))],
  [(994009, (1, 997, 997, 0)), (996361, (3, 11, 19161, 13))],
  []
]

private def checkRange (q0 count : ℕ) (tbl : List (List NodeCert)) : Bool :=
  (List.range count).all fun idx =>
    let q := q0 + idx
    let es := nthBlock tbl idx
    Surv9240.all fun a =>
      let n := 9240 * q + a
      Nat.ble n 840 || Nat.ble 1000001 n || SieveHitW4B n ||
      es.any fun e => (e.1 == n) && checkCert n e.2

private theorem checkRange_sound {p q0 count : ℕ} {tbl : List (List NodeCert)}
    (hok : checkRange q0 count tbl = true) (hp : p.Prime) (hp840 : 840 < p)
    (hle : p ≤ 1000000) (hp24 : p % 24 = 1) (hsurv : (p % 9240) ∈ Surv9240)
    (hq_lo : q0 ≤ p / 9240) (hq_hi : p / 9240 < q0 + count) : Sol p := by
  let q := p / 9240
  let a := p % 9240
  have hidx_lt : q - q0 < count := by omega
  have hq_eq : q0 + (q - q0) = q := by omega
  have hp_eq : 9240 * q + a = p := Nat.div_add_mod p 9240
  have h1 := (List.all_eq_true.mp hok) (q - q0) (List.mem_range.mpr hidx_lt)
  have h2 := (List.all_eq_true.mp h1) a hsurv
  dsimp only at h2
  rw [hq_eq, hp_eq] at h2
  simp only [Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ((h840 | h1M) | hsieve) | ⟨⟨m, ec⟩, _, rfl, hcert⟩
  · omega
  · omega
  · exact sol_of_sieveHitW4B hp hp840 hp24 hsieve
  · exact checkCert_sound hp hcert

private theorem checkQ0_ok : checkRange 0 28 blockCertsQ0 = true := by decide +kernel
private theorem checkQ1_ok : checkRange 28 27 blockCertsQ1 = true := by decide +kernel
private theorem checkQ2_ok : checkRange 55 27 blockCertsQ2 = true := by decide +kernel
private theorem checkQ3_ok : checkRange 82 27 blockCertsQ3 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R2_H2_R2.H1 := by
  intro n hn hle hn24
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, hnt⟩ := Nat.minFac_dvd n
  have ht : 0 < t := by
    by_contra h0
    rw [Nat.le_zero.mp (not_lt.mp h0), mul_zero] at hnt
    omega
  have hp_le : p ≤ 1000000 := (Nat.le_of_dvd (by omega) ⟨t, hnt⟩).trans hle
  have hp_not2 : p % 2 ≠ 0 := by
    intro h2d
    have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h2d) ⟨t, hnt⟩
    omega
  have hp_not3 : p % 3 ≠ 0 := by
    intro h3d
    have : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h3d) ⟨t, hnt⟩
    omega
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  suffices hsol_p : Sol p from hnt ▸ sol_mul ht hsol_p
  rcases (by omega : p % 4 = 3 ∨ p % 3 = 2 ∨ p % 8 = 5 ∨ p % 24 = 1) with
    h4 | h3 | h8 | hp24
  · exact sol_factor (by omega) (dvd_refl p) h4
  · exact sol_mod3_two hp_gt2 h3
  · exact sol_mod8_five hp_gt2 h8
  · by_contra hno
    have hsurv : (p % 9240) ∈ Surv9240 := prime_1mod24_to_surv9240 hp hp24 hno
    have ha840 := surv9240_mem_mordell840 hsurv
    have hm_eq : (p % 9240) % 840 = p % 840 := Nat.mod_mod_of_dvd p (by decide)
    have hp_mord : p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
        p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529 := by
      simpa [hm_eq] using ha840
    have hp840 : 840 < p := mordell_prime_gt_840 hp hp_mord
    have hq_lt : p / 9240 < 109 := by omega
    rcases lt_or_ge (p / 9240) 28 with h0 | h1
    · exact hno (checkRange_sound checkQ0_ok hp hp840 hp_le hp24 hsurv (by omega) (by omega))
    · rcases lt_or_ge (p / 9240) 55 with h2 | h3
      · exact hno (checkRange_sound checkQ1_ok hp hp840 hp_le hp24 hsurv (by omega) (by omega))
      · rcases lt_or_ge (p / 9240) 82 with h4 | h5
        · exact hno (checkRange_sound checkQ2_ok hp hp840 hp_le hp24 hsurv (by omega) (by omega))
        · exact hno (checkRange_sound checkQ3_ok hp hp840 hp_le hp24 hsurv (by omega) (by omega))
