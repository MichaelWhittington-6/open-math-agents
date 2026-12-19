import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1

/- Finite verification of Sierpinski R2.H2.R1.H2.R1.H1 from 10^17 up to 1000000000000000000 via shrunken masks, pruned CRT progressions, and bitwise streams. -/

private def withNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | v + 1 => k (v + 1)

@[simp] private theorem withNat_eq {α : Type} (x : Nat) (k : Nat → α) :
    withNat x k = k x := by
  cases x <;> rfl

private def Goal (p : Nat) : Prop :=
  ∃ x : Nat, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : Nat,
    a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b)

private def acceptsRule (p r ta ua tb ub kind : Nat) : Bool :=
  (0 < r) && ((p + r ≤ 3 * p) && (((p + r) % 5 == 0) &&
  (let x := (p + r) / 5
   (x % ua == 0) && ((x % ub == 0) &&
   (let a := if ta == 0 then ua else x / ua
    let b := if tb == 0 then ub else x / ub
    if kind == 0 then (a + b) % r == 0 else (a + p * b) % r == 0)))))

private theorem sound_acceptsRule (p r ta ua tb ub kind : Nat)
    (h : acceptsRule p r ta ua tb ub kind = true) : Goal p := by
  unfold acceptsRule at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hr, hle, h5, hxua, hxub, hdiv⟩
  let x := (p + r) / 5
  let a := if ta = 0 then ua else x / ua
  let b := if tb = 0 then ub else x / ub
  have h5x : 5 * x = p + r := by
    have := Nat.div_add_mod (p + r) 5
    omega
  have ha : a ∣ x := by
    dsimp [a]
    by_cases hta : ta = 0
    · simp only [hta, ↓reduceIte]; exact Nat.dvd_of_mod_eq_zero hxua
    · simp only [hta, ↓reduceIte]
      refine ⟨ua, ?_⟩
      have hd := Nat.div_add_mod x ua
      rw [hxua, Nat.add_zero, Nat.mul_comm] at hd
      exact hd.symm
  have hb : b ∣ x := by
    dsimp [b]
    by_cases htb : tb = 0
    · simp only [htb, ↓reduceIte]; exact Nat.dvd_of_mod_eq_zero hxub
    · simp only [htb, ↓reduceIte]
      refine ⟨ub, ?_⟩
      have hd := Nat.div_add_mod x ub
      rw [hxub, Nat.add_zero, Nat.mul_comm] at hd
      exact hd.symm
  have hsub : 5 * x - p = r := by omega
  refine ⟨x, by omega, by omega, a, b, ha, hb, ?_⟩
  rw [hsub]
  by_cases hk : kind = 0
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv
    exact Or.inl (Nat.dvd_of_mod_eq_zero hdiv)
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv
    exact Or.inr (Nat.dvd_of_mod_eq_zero hdiv)

private def acceptsProg (M r0 r ta ua tb ub kind : Nat) : Bool :=
  (0 < r) && ((r ≤ 2000000000000000) && (((r0 + r) % 5 == 0) &&
  ((0 < ua) && ((0 < ub) &&
  ((M % (5 * ua) == 0) && ((M % (5 * ub) == 0) &&
  ((if ta == 0 then true else M % (5 * ua * r) == 0) &&
  ((if tb == 0 then true else M % (5 * ub * r) == 0) &&
  ((if kind == 0 then true else M % r == 0) &&
  (let x0 := (r0 + r) / 5
   (x0 % ua == 0) && ((x0 % ub == 0) &&
   (let a0 := if ta == 0 then ua else x0 / ua
    let b0 := if tb == 0 then ub else x0 / ub
    if kind == 0 then (a0 + b0) % r == 0 else (a0 + r0 * b0) % r == 0))))))))))))

private theorem div_shift_eq (r0 r M k u : Nat) (hM : M % (5 * u) = 0) :
    (r0 + M * k + r) / 5 = (r0 + r) / 5 + u * ((M / (5 * u)) * k) := by
  have hd := Nat.div_add_mod M (5 * u)
  rw [hM, Nat.add_zero] at hd
  have hrew : r0 + M * k + r = (r0 + r) + 5 * (u * ((M / (5 * u)) * k)) := by
    calc
      r0 + M * k + r = (r0 + r) + ((5 * u) * (M / (5 * u))) * k := by
        conv => lhs; rw [← hd]
        omega
      _ = (r0 + r) + 5 * (u * ((M / (5 * u)) * k)) := by
        simp [Nat.mul_assoc]
  rw [hrew]
  exact Nat.add_mul_div_left (r0 + r) (u * ((M / (5 * u)) * k)) (by decide : 0 < 5)

private theorem sound_acceptsProg (M r0 p r ta ua tb ub kind : Nat)
    (hlow : 100000000000000000 < p) (hpM : p % M = r0)
    (h : acceptsProg M r0 r ta ua tb ub kind = true) : Goal p := by
  apply sound_acceptsRule p r ta ua tb ub kind
  unfold acceptsProg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hr, hrle, hr5, hua0, hub0, hMua, hMub, hMta, hMtb, hMkr, hx0ua, hx0ub, hdiv0⟩
  have hp_eq0 : ∃ qM : Nat, p = r0 + M * qM := ⟨p / M, by have := Nat.div_add_mod p M; omega⟩
  rcases hp_eq0 with ⟨qM, hp_eq⟩
  have h5M : M % 5 = 0 := by
    have hdvd : 5 * ua ∣ M := Nat.dvd_of_mod_eq_zero hMua
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨ua, rfl⟩ hdvd)
  have hp5 : (p + r) % 5 = 0 := by
    rcases Nat.dvd_of_mod_eq_zero h5M with ⟨m5, hm5⟩
    have hpr : p + r = (r0 + r) + 5 * (m5 * qM) := by
      rw [hp_eq, hm5]; simp [Nat.mul_assoc]; omega
    rw [hpr, Nat.add_mul_mod_self_left, hr5]
  have hxa : (p + r) / 5 = (r0 + r) / 5 + ua * ((M / (5 * ua)) * qM) := by
    rw [hp_eq]; exact div_shift_eq r0 r M qM ua hMua
  have hxb : (p + r) / 5 = (r0 + r) / 5 + ub * ((M / (5 * ub)) * qM) := by
    rw [hp_eq]; exact div_shift_eq r0 r M qM ub hMub
  have hxua : ((p + r) / 5) % ua = 0 := by
    rw [hxa, Nat.add_mul_mod_self_left, hx0ua]
  have hxub : ((p + r) / 5) % ub = 0 := by
    rw [hxb, Nat.add_mul_mod_self_left, hx0ub]
  have ha_mod : (if ta = 0 then ua else ((p + r) / 5) / ua) % r =
      (if ta = 0 then ua else ((r0 + r) / 5) / ua) % r := by
    by_cases hta : ta = 0
    · simp [hta]
    · simp only [hta, ↓reduceIte, beq_iff_eq] at hMta ⊢
      rcases Nat.dvd_of_mod_eq_zero hMta with ⟨ma, hma⟩
      have hpr : p + r = (r0 + r) + 5 * (ua * (r * (ma * qM))) := by
        rw [hp_eq, hma]; simp [Nat.mul_assoc]; omega
      have hdiv5 : (p + r) / 5 = (r0 + r) / 5 + ua * (r * (ma * qM)) := by
        rw [hpr]; exact Nat.add_mul_div_left _ _ (by decide : 0 < 5)
      rw [hdiv5, Nat.add_mul_div_left _ _ hua0, Nat.add_mul_mod_self_left]
  have hb_mod : (if tb = 0 then ub else ((p + r) / 5) / ub) % r =
      (if tb = 0 then ub else ((r0 + r) / 5) / ub) % r := by
    by_cases htb : tb = 0
    · simp [htb]
    · simp only [htb, ↓reduceIte, beq_iff_eq] at hMtb ⊢
      rcases Nat.dvd_of_mod_eq_zero hMtb with ⟨mb, hmb⟩
      have hpr : p + r = (r0 + r) + 5 * (ub * (r * (mb * qM))) := by
        rw [hp_eq, hmb]; simp [Nat.mul_assoc]; omega
      have hdiv5 : (p + r) / 5 = (r0 + r) / 5 + ub * (r * (mb * qM)) := by
        rw [hpr]; exact Nat.add_mul_div_left _ _ (by decide : 0 < 5)
      rw [hdiv5, Nat.add_mul_div_left _ _ hub0, Nat.add_mul_mod_self_left]
  unfold acceptsRule
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨hr, by omega, hp5, hxua, hxub, ?_⟩
  by_cases hk : kind = 0
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv0 ⊢
    rw [Nat.add_mod, ha_mod, hb_mod, ← Nat.add_mod, hdiv0]
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hMkr hdiv0 ⊢
    have hp_mod_r : p % r = r0 % r := by
      rcases Nat.dvd_of_mod_eq_zero hMkr with ⟨mr, hmr⟩
      have hpr2 : p = r0 + r * (mr * qM) := by
        rw [hp_eq, hmr]; simp [Nat.mul_assoc]
      rw [hpr2, Nat.add_mul_mod_self_left]
    rw [Nat.add_mod, ha_mod, Nat.mul_mod, hp_mod_r, hb_mod, ← Nat.mul_mod, ← Nat.add_mod, hdiv0]

private def checkPruneList (M c : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (r, ta, ua, tb, ub, k) :: rest =>
    if acceptsProg M c r ta ua tb ub k then true else checkPruneList M c rest

private theorem sound_checkPruneList (M c p : Nat)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (hlow : 100000000000000000 < p) (hpM : p % M = c) :
    checkPruneList M c rules = true → Goal p := by
  induction rules with
  | nil => intro h; contradiction
  | cons hd tl ih =>
    rcases hd with ⟨r, ta, ua, tb, ub, k⟩
    simp only [checkPruneList]
    split
    · next hok => intro _; exact sound_acceptsProg M c p r ta ua tb ub k hlow hpM hok
    · next _ => exact ih

private def stepPrunedAux (M q modQ mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) (r0 : Nat) :
    Nat → List Nat → List Nat
  | 0, acc => acc
  | j + 1, acc =>
    let cand := M * j + r0
    if useMask && !(mask.testBit (cand % modQ)) then
      stepPrunedAux M q modQ mask useMask rules r0 j acc
    else if checkPruneList (M * q) cand rules then
      stepPrunedAux M q modQ mask useMask rules r0 j acc
    else
      stepPrunedAux M q modQ mask useMask rules r0 j (cand :: acc)

private def extendPruned (M q modQ mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) : List Nat → List Nat
  | [] => []
  | r0 :: rs =>
    stepPrunedAux M q modQ mask useMask rules r0 q (extendPruned M q modQ mask useMask rules rs)

private theorem mem_stepPrunedAux_acc (M q modQ mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) (r0 : Nat) :
    ∀ (n : Nat) (acc : List Nat) (y : Nat),
      y ∈ acc → y ∈ stepPrunedAux M q modQ mask useMask rules r0 n acc
  | 0, _, _, hy => hy
  | j + 1, acc, y, hy => by
    simp only [stepPrunedAux]
    split
    · exact mem_stepPrunedAux_acc M q modQ mask useMask rules r0 j acc y hy
    · split
      · exact mem_stepPrunedAux_acc M q modQ mask useMask rules r0 j acc y hy
      · exact mem_stepPrunedAux_acc M q modQ mask useMask rules r0 j _ y (List.mem_cons_of_mem _ hy)

private theorem stepPrunedAux_hit (M q modQ mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) (r0 p : Nat)
    (hlow : 100000000000000000 < p) :
    ∀ (n : Nat) (acc : List Nat) (j : Nat),
      j < n →
      (useMask = true → mask.testBit ((M * j + r0) % modQ) = true) →
      p % (M * q) = M * j + r0 →
      Goal p ∨ (M * j + r0) ∈ stepPrunedAux M q modQ mask useMask rules r0 n acc
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, acc, j, hj, hmk, hpMq => by
    simp only [stepPrunedAux]
    by_cases hjn : j = n
    · subst hjn
      have hcond1 : (useMask && !(mask.testBit ((M * j + r0) % modQ))) = false := by
        cases hum : useMask
        · rfl
        · simp [hmk hum]
      rw [hcond1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next hpr =>
        exact Or.inl (sound_checkPruneList (M * q) (M * j + r0) p rules hlow hpMq hpr)
      · exact Or.inr (mem_stepPrunedAux_acc M q modQ mask useMask rules r0 j _ _ (.head _))
    · have hlt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
      split
      · exact stepPrunedAux_hit M q modQ mask useMask rules r0 p hlow n acc j hlt hmk hpMq
      · split <;> exact stepPrunedAux_hit M q modQ mask useMask rules r0 p hlow n _ j hlt hmk hpMq

private theorem sound_extendPruned (M q modQ mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (rs : List Nat) (p : Nat)
    (hlow : 100000000000000000 < p) (hq : 0 < q) (hdvd : modQ ∣ M * q)
    (hmask : useMask = true → mask.testBit (p % modQ) = true) :
    (∃ r0 ∈ rs, r0 < M ∧ p % M = r0) →
    Goal p ∨ (∃ c ∈ extendPruned M q modQ mask useMask rules rs, c < M * q ∧ p % (M * q) = c) := by
  induction rs with
  | nil =>
    rintro ⟨_, hmem, _⟩
    nomatch hmem
  | cons r0 tl ih =>
    rintro ⟨r, hmem, hrlt, hpM⟩
    cases hmem with
    | tail _ htl =>
      rcases ih ⟨r, htl, hrlt, hpM⟩ with hg | ⟨c, hcmem, hclt, hpc⟩
      · exact Or.inl hg
      · exact Or.inr ⟨c, mem_stepPrunedAux_acc M q modQ mask useMask rules r0 q _ c hcmem, hclt, hpc⟩
    | head =>
      let j := (p / M) % q
      have hj : j < q := Nat.mod_lt (p / M) hq
      have hcand_lt : M * j + r0 < M * q := by
        have hj1 : j + 1 ≤ q := hj
        have hmul : M * (j + 1) ≤ M * q := Nat.mul_le_mul_left M hj1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      have hp_decomp : p = (M * j + r0) + (M * q) * ((p / M) / q) := by
        have hd1 := Nat.div_add_mod p M
        have hd2 := Nat.div_add_mod (p / M) q
        have hsub : M * (p / M) = M * (q * ((p / M) / q) + j) := by
          dsimp [j]; rw [hd2]
        calc
          p = M * (p / M) + p % M := hd1.symm
          _ = M * (q * ((p / M) / q) + j) + r0 := by rw [hsub, hpM]
          _ = (M * j + r0) + (M * q) * ((p / M) / q) := by
            rw [Nat.mul_add]; simp [Nat.mul_assoc]; omega
      have hpMq : p % (M * q) = M * j + r0 := by
        conv => lhs; rw [hp_decomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcand_lt]
      have hcand_q : (M * j + r0) % modQ = p % modQ := by
        rw [← hpMq, Nat.mod_mod_of_dvd p hdvd]
      have hmk_cand : useMask = true → mask.testBit ((M * j + r0) % modQ) = true := by
        intro hum; rw [hcand_q]; exact hmask hum
      simp only [extendPruned]
      rcases stepPrunedAux_hit M q modQ mask useMask rules r0 p hlow q (extendPruned M q modQ mask useMask rules tl) j hj hmk_cand hpMq with hg | hmem_step
      · exact Or.inl hg
      · exact Or.inr ⟨M * j + r0, hmem_step, hcand_lt, hpMq⟩

private def baseBlockAux (q mask step : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    let prev := baseBlockAux q mask step t
    if mask.testBit ((step * t) % q) then prev ||| (1 <<< t) else prev

private def repBlock (b period : Nat) : Nat → Nat
  | 0 => b
  | k + 1 =>
    withNat (repBlock b period k) fun r =>
      r ||| (r <<< (period * (1 <<< k)))

private def mkStream (M q mask k : Nat) : Nat :=
  repBlock (baseBlockAux q mask (M % q) q) q k

private theorem one_lt_two_pow_succ : ∀ d : Nat, 1 < 2 ^ (d + 1)
  | 0 => by decide
  | d + 1 => by
    have ih := one_lt_two_pow_succ d
    rw [Nat.pow_succ]
    omega

private theorem one_testBit : ∀ d : Nat, (1 : Nat).testBit d = decide (d = 0)
  | 0 => rfl
  | d + 1 => by
    have h := Nat.testBit_lt_two_pow (one_lt_two_pow_succ d)
    simp [h]

private theorem testBit_one_shiftLeft (t i : Nat) : (1 <<< t).testBit i = decide (i = t) := by
  rw [Nat.testBit_shiftLeft, one_testBit]
  by_cases h1 : i = t
  · subst h1; simp
  · by_cases h2 : i ≥ t
    · have h3 : i - t ≠ 0 := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

private theorem testBit_baseBlockAux (q mask step : Nat) :
    ∀ (n i : Nat),
      (baseBlockAux q mask step n).testBit i =
        (decide (i < n) && mask.testBit ((step * i) % q))
  | 0, i => by simp [baseBlockAux]
  | t + 1, i => by
    simp only [baseBlockAux]
    have ih := testBit_baseBlockAux q mask step t i
    split
    · next hbit =>
      rw [Nat.testBit_or, ih, testBit_one_shiftLeft]
      by_cases hit : i = t
      · subst hit; simp [hbit]
      · by_cases hlt : i < t
        · have hlt2 : i < t + 1 := by omega
          simp [hit, hlt, hlt2]
        · have hnlt2 : ¬ (i < t + 1) := by omega
          simp [hit, hlt, hnlt2]
    · next hbit =>
      rw [ih]
      by_cases hit : i = t
      · subst hit
        have hf : mask.testBit ((step * i) % q) = false := Bool.eq_false_iff.mpr hbit
        simp [hf]
      · by_cases hlt : i < t
        · have hlt2 : i < t + 1 := by omega
          simp [hlt, hlt2]
        · have hnlt2 : ¬ (i < t + 1) := by omega
          simp [hlt, hnlt2]

private theorem testBit_repBlock (b q : Nat) (f : Nat → Bool)
    (hb : ∀ i, b.testBit i = (decide (i < q) && f (i % q))) :
    ∀ (k i : Nat),
      (repBlock b q k).testBit i = (decide (i < q * 2 ^ k) && f (i % q))
  | 0, i => by simp [repBlock, hb]
  | k + 1, i => by
    simp only [repBlock, withNat_eq]
    have hsh : q * (1 <<< k) = q * 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [testBit_repBlock b q f hb k i, testBit_repBlock b q f hb k (i - q * 2 ^ k)]
    have hpow : q * 2 ^ (k + 1) = q * 2 ^ k + q * 2 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    by_cases h1 : i < q * 2 ^ k
    · have h2 : ¬ (i ≥ q * 2 ^ k) := by omega
      have h3 : i < q * 2 ^ (k + 1) := by omega
      simp [h1, h2, h3]
    · have h2 : i ≥ q * 2 ^ k := by omega
      by_cases h3 : i < q * 2 ^ (k + 1)
      · have h4 : i - q * 2 ^ k < q * 2 ^ k := by omega
        have hmod : (i - q * 2 ^ k) % q = i % q := by
          have hi : i = (i - q * 2 ^ k) + q * 2 ^ k := by omega
          conv => rhs; rw [hi]
          rw [Nat.add_mul_mod_self_left]
        simp [h1, h2, h3, h4, hmod]
      · have h4 : ¬ (i - q * 2 ^ k < q * 2 ^ k) := by omega
        simp [h1, h2, h3, h4]

private theorem sound_stream_shift (M q mask k inv p0 j : Nat)
    (hq : 0 < q) (hbound : q + j ≤ q * 2 ^ k)
    (hinv : (M * inv) % q = 1)
    (hmask : mask.testBit ((p0 + M * j) % q) = true) :
    ((mkStream M q mask k) >>> (((p0 % q) * inv) % q)).testBit j = true := by
  let s := ((p0 % q) * inv) % q
  have hs : s < q := Nat.mod_lt _ hq
  have hsj : s + j < q * 2 ^ k := by omega
  rw [Nat.testBit_shiftRight]
  unfold mkStream
  have hb : ∀ i, (baseBlockAux q mask (M % q) q).testBit i =
      (decide (i < q) && mask.testBit (((M % q) * (i % q)) % q)) := by
    intro i
    rw [testBit_baseBlockAux]
    by_cases hi : i < q
    · rw [Nat.mod_eq_of_lt hi]
    · simp [hi]
  rw [testBit_repBlock _ q (fun u => mask.testBit (((M % q) * u) % q)) hb k (s + j)]
  simp only [hsj, decide_true, Bool.true_and]
  have hcong : ((M % q) * ((s + j) % q)) % q = (p0 + M * j) % q := by
    rw [← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
    have hs_eq : (M * s) % q = p0 % q := by
      dsimp [s]
      rw [Nat.mul_mod M, Nat.mod_mod, ← Nat.mul_mod M]
      have hcomm : M * ((p0 % q) * inv) = (p0 % q) * (M * inv) := by
        rw [← Nat.mul_assoc, Nat.mul_comm M (p0 % q), Nat.mul_assoc]
      rw [hcomm, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
    rw [hs_eq, ← Nat.add_mod]
  rw [hcong, hmask]

private def andGuard (b next : Nat) : Nat :=
  if b == 0 then 0 else b &&& next

private theorem andGuard_testBit (b next j : Nat)
    (hb : b.testBit j = true) (hn : next.testBit j = true) :
    (andGuard b next).testBit j = true := by
  unfold andGuard
  have hne : b ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb
  rw [beq_eq_false_iff_ne.mpr hne]
  simp [Nat.testBit_and, hb, hn]

private theorem and_true_bit (b next j : Nat)
    (hb : b.testBit j = true) (hn : next.testBit j = true) :
    (b &&& next).testBit j = true := by
  rw [Nat.testBit_and, hb, hn]; rfl


private def M0 : Nat := 278460
private def M1 : Nat := M0 * 5
private def M2 : Nat := M1 * 7
private def M3 : Nat := M2 * 2
private def M4 : Nat := M3 * 23
private def M5 : Nat := M4 * 19
private def M6 : Nat := M5 * 29

private def pruneRules1 : List (Nat × Nat × Nat × Nat × Nat × Nat) := []
private def pruneRules2 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(49, 0, 2, 1, 2, 1), (49, 0, 5, 1, 5, 1)]
private def pruneRules3 : List (Nat × Nat × Nat × Nat × Nat × Nat) := []
private def pruneRules4 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(69, 1, 10, 0, 10, 0), (69, 0, 35, 1, 35, 1)]
private def pruneRules5 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(69, 1, 266, 0, 266, 0), (19, 0, 1, 0, 46, 1), (19, 0, 46, 0, 1, 1), (19, 0, 8, 0, 1, 1), (19, 1, 184, 0, 184, 0), (19, 0, 1, 0, 8, 1), (19, 1, 10, 0, 1, 0), (19, 0, 2, 0, 5, 1)]
private def pruneRules6 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(174, 0, 5, 1, 5, 1), (69, 0, 551, 0, 1, 0), (69, 0, 1, 0, 203, 1), (69, 0, 203, 0, 1, 1), (29, 1, 15, 0, 15, 0), (29, 0, 10, 1, 10, 1), (29, 0, 6, 0, 5, 1), (29, 1, 15, 0, 5, 0), (29, 0, 15, 1, 15, 1), (29, 1, 10, 0, 5, 0), (69, 1, 1015, 0, 1015, 0)]

private structure Streams where
  s43 : Nat
  s47 : Nat
  s59 : Nat
  s41 : Nat
  s89 : Nat
  s73 : Nat
  s67 : Nat
  s11 : Nat
  s37 : Nat
  s31 : Nat
  s53 : Nat
  s83 : Nat
  s97 : Nat
  s107 : Nat
  s61 : Nat
  s103 : Nat
  s109 : Nat
  s127 : Nat
  s101 : Nat
  s79 : Nat
  s113 : Nat
  s71 : Nat

private def sieveBits (st : Streams) (p0 nSteps : Nat) : Nat :=
  let b := (1 <<< nSteps) - 1
  let b := b &&& (st.s43 >>> (((p0 % 43) * 18) % 43))
  let b := b &&& (st.s47 >>> (((p0 % 47) * 14) % 47))
  let b := b &&& (st.s59 >>> (((p0 % 59) * 55) % 59))
  let b := b &&& (st.s41 >>> (((p0 % 41) * 21) % 41))
  let b := b &&& (st.s89 >>> (((p0 % 89) * 11) % 89))
  let b := andGuard b (st.s73 >>> (((p0 % 73) * 7) % 73))
  let b := andGuard b (st.s67 >>> (((p0 % 67) * 55) % 67))
  let b := andGuard b (st.s11 >>> (((p0 % 11) * 6) % 11))
  let b := andGuard b (st.s37 >>> (((p0 % 37) * 28) % 37))
  let b := andGuard b (st.s31 >>> (((p0 % 31) * 8) % 31))
  let b := andGuard b (st.s53 >>> (((p0 % 53) * 20) % 53))
  let b := andGuard b (st.s83 >>> (((p0 % 83) * 47) % 83))
  let b := andGuard b (st.s97 >>> (((p0 % 97) * 19) % 97))
  let b := andGuard b (st.s107 >>> (((p0 % 107) * 79) % 107))
  let b := andGuard b (st.s61 >>> (((p0 % 61) * 46) % 61))
  let b := andGuard b (st.s103 >>> (((p0 % 103) * 64) % 103))
  let b := andGuard b (st.s109 >>> (((p0 % 109) * 103) % 109))
  let b := andGuard b (st.s127 >>> (((p0 % 127) * 42) % 127))
  let b := andGuard b (st.s101 >>> (((p0 % 101) * 5) % 101))
  let b := andGuard b (st.s79 >>> (((p0 % 79) * 51) % 79))
  let b := andGuard b (st.s113 >>> (((p0 % 113) * 15) % 113))
  let b := andGuard b (st.s71 >>> (((p0 % 71) * 70) % 71))
  b

private def canonicalStreams : Streams := { s43 := mkStream M6 43 340796454 17, s47 := mkStream M6 47 1241303925602 17, s59 := mkStream M6 59 2323434605418366 16, s41 := mkStream M6 41 1316410451454 17, s89 := mkStream M6 89 46402192222904349991804926 16, s73 := mkStream M6 73 797138963237194087294 16, s67 := mkStream M6 67 3660127134787025566 16, s11 := mkStream M6 11 1594 19, s37 := mkStream M6 37 12048781294 17, s31 := mkStream M6 31 1916651182 17, s53 := mkStream M6 53 1199953646909870 17, s83 := mkStream M6 83 1257535800131589224216510 16, s97 := mkStream M6 97 13273207686545552178548833278 16, s107 := mkStream M6 107 1455017929978556743660452241406 16, s61 := mkStream M6 61 1985382850338213886 16, s103 := mkStream M6 103 216860567636961620407049125886 16, s109 := mkStream M6 109 130843201112486896233670779338750 16, s127 := mkStream M6 127 4621942462016224766375262665568673790 15, s101 := mkStream M6 101 2182831562552451984409652883198 16, s79 := mkStream M6 79 90262783041431104121598 16, s113 := mkStream M6 113 2086600993532989567688276864622206 15, s71 := mkStream M6 71 1904538357533391683582 16 }

private theorem sound_sieveBits (p0 nSteps j : Nat)
    (hj : j < nSteps) (hn : nSteps ≤ 3643363)
    (hm43 : (340796454 : Nat).testBit ((p0 + M6 * j) % 43) = true)
    (hm47 : (1241303925602 : Nat).testBit ((p0 + M6 * j) % 47) = true)
    (hm59 : (2323434605418366 : Nat).testBit ((p0 + M6 * j) % 59) = true)
    (hm41 : (1316410451454 : Nat).testBit ((p0 + M6 * j) % 41) = true)
    (hm89 : (46402192222904349991804926 : Nat).testBit ((p0 + M6 * j) % 89) = true)
    (hm73 : (797138963237194087294 : Nat).testBit ((p0 + M6 * j) % 73) = true)
    (hm67 : (3660127134787025566 : Nat).testBit ((p0 + M6 * j) % 67) = true)
    (hm11 : (1594 : Nat).testBit ((p0 + M6 * j) % 11) = true)
    (hm37 : (12048781294 : Nat).testBit ((p0 + M6 * j) % 37) = true)
    (hm31 : (1916651182 : Nat).testBit ((p0 + M6 * j) % 31) = true)
    (hm53 : (1199953646909870 : Nat).testBit ((p0 + M6 * j) % 53) = true)
    (hm83 : (1257535800131589224216510 : Nat).testBit ((p0 + M6 * j) % 83) = true)
    (hm97 : (13273207686545552178548833278 : Nat).testBit ((p0 + M6 * j) % 97) = true)
    (hm107 : (1455017929978556743660452241406 : Nat).testBit ((p0 + M6 * j) % 107) = true)
    (hm61 : (1985382850338213886 : Nat).testBit ((p0 + M6 * j) % 61) = true)
    (hm103 : (216860567636961620407049125886 : Nat).testBit ((p0 + M6 * j) % 103) = true)
    (hm109 : (130843201112486896233670779338750 : Nat).testBit ((p0 + M6 * j) % 109) = true)
    (hm127 : (4621942462016224766375262665568673790 : Nat).testBit ((p0 + M6 * j) % 127) = true)
    (hm101 : (2182831562552451984409652883198 : Nat).testBit ((p0 + M6 * j) % 101) = true)
    (hm79 : (90262783041431104121598 : Nat).testBit ((p0 + M6 * j) % 79) = true)
    (hm113 : (2086600993532989567688276864622206 : Nat).testBit ((p0 + M6 * j) % 113) = true)
    (hm71 : (1904538357533391683582 : Nat).testBit ((p0 + M6 * j) % 71) = true)
    : (sieveBits canonicalStreams p0 nSteps).testBit j = true := by
  unfold sieveBits
  have hinit : ((1 <<< nSteps) - 1).testBit j = true := by
    have hsh : (1 <<< nSteps) = 2 ^ nSteps := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hbit43 : (canonicalStreams.s43 >>> (((p0 % 43) * 18) % 43)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 43 340796454 17 18 p0 j (by decide) (by omega) rfl hm43
  have hstep0 : (((1 <<< nSteps) - 1) &&& (canonicalStreams.s43 >>> (((p0 % 43) * 18) % 43))).testBit j = true := by
    rw [Nat.testBit_and, hinit, hbit43]; rfl
  have hbit47 : (canonicalStreams.s47 >>> (((p0 % 47) * 14) % 47)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 47 1241303925602 17 14 p0 j (by decide) (by omega) rfl hm47
  have hstep1 := and_true_bit _ _ j hstep0 hbit47
  have hbit59 : (canonicalStreams.s59 >>> (((p0 % 59) * 55) % 59)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 59 2323434605418366 16 55 p0 j (by decide) (by omega) rfl hm59
  have hstep2 := and_true_bit _ _ j hstep1 hbit59
  have hbit41 : (canonicalStreams.s41 >>> (((p0 % 41) * 21) % 41)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 41 1316410451454 17 21 p0 j (by decide) (by omega) rfl hm41
  have hstep3 := and_true_bit _ _ j hstep2 hbit41
  have hbit89 : (canonicalStreams.s89 >>> (((p0 % 89) * 11) % 89)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 89 46402192222904349991804926 16 11 p0 j (by decide) (by omega) rfl hm89
  have hstep4 := and_true_bit _ _ j hstep3 hbit89
  have hbit73 : (canonicalStreams.s73 >>> (((p0 % 73) * 7) % 73)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 73 797138963237194087294 16 7 p0 j (by decide) (by omega) rfl hm73
  have hstep5 := andGuard_testBit _ _ j hstep4 hbit73
  have hbit67 : (canonicalStreams.s67 >>> (((p0 % 67) * 55) % 67)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 67 3660127134787025566 16 55 p0 j (by decide) (by omega) rfl hm67
  have hstep6 := andGuard_testBit _ _ j hstep5 hbit67
  have hbit11 : (canonicalStreams.s11 >>> (((p0 % 11) * 6) % 11)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 11 1594 19 6 p0 j (by decide) (by omega) rfl hm11
  have hstep7 := andGuard_testBit _ _ j hstep6 hbit11
  have hbit37 : (canonicalStreams.s37 >>> (((p0 % 37) * 28) % 37)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 37 12048781294 17 28 p0 j (by decide) (by omega) rfl hm37
  have hstep8 := andGuard_testBit _ _ j hstep7 hbit37
  have hbit31 : (canonicalStreams.s31 >>> (((p0 % 31) * 8) % 31)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 31 1916651182 17 8 p0 j (by decide) (by omega) rfl hm31
  have hstep9 := andGuard_testBit _ _ j hstep8 hbit31
  have hbit53 : (canonicalStreams.s53 >>> (((p0 % 53) * 20) % 53)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 53 1199953646909870 17 20 p0 j (by decide) (by omega) rfl hm53
  have hstep10 := andGuard_testBit _ _ j hstep9 hbit53
  have hbit83 : (canonicalStreams.s83 >>> (((p0 % 83) * 47) % 83)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 83 1257535800131589224216510 16 47 p0 j (by decide) (by omega) rfl hm83
  have hstep11 := andGuard_testBit _ _ j hstep10 hbit83
  have hbit97 : (canonicalStreams.s97 >>> (((p0 % 97) * 19) % 97)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 97 13273207686545552178548833278 16 19 p0 j (by decide) (by omega) rfl hm97
  have hstep12 := andGuard_testBit _ _ j hstep11 hbit97
  have hbit107 : (canonicalStreams.s107 >>> (((p0 % 107) * 79) % 107)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 107 1455017929978556743660452241406 16 79 p0 j (by decide) (by omega) rfl hm107
  have hstep13 := andGuard_testBit _ _ j hstep12 hbit107
  have hbit61 : (canonicalStreams.s61 >>> (((p0 % 61) * 46) % 61)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 61 1985382850338213886 16 46 p0 j (by decide) (by omega) rfl hm61
  have hstep14 := andGuard_testBit _ _ j hstep13 hbit61
  have hbit103 : (canonicalStreams.s103 >>> (((p0 % 103) * 64) % 103)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 103 216860567636961620407049125886 16 64 p0 j (by decide) (by omega) rfl hm103
  have hstep15 := andGuard_testBit _ _ j hstep14 hbit103
  have hbit109 : (canonicalStreams.s109 >>> (((p0 % 109) * 103) % 109)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 109 130843201112486896233670779338750 16 103 p0 j (by decide) (by omega) rfl hm109
  have hstep16 := andGuard_testBit _ _ j hstep15 hbit109
  have hbit127 : (canonicalStreams.s127 >>> (((p0 % 127) * 42) % 127)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 127 4621942462016224766375262665568673790 15 42 p0 j (by decide) (by omega) rfl hm127
  have hstep17 := andGuard_testBit _ _ j hstep16 hbit127
  have hbit101 : (canonicalStreams.s101 >>> (((p0 % 101) * 5) % 101)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 101 2182831562552451984409652883198 16 5 p0 j (by decide) (by omega) rfl hm101
  have hstep18 := andGuard_testBit _ _ j hstep17 hbit101
  have hbit79 : (canonicalStreams.s79 >>> (((p0 % 79) * 51) % 79)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 79 90262783041431104121598 16 51 p0 j (by decide) (by omega) rfl hm79
  have hstep19 := andGuard_testBit _ _ j hstep18 hbit79
  have hbit113 : (canonicalStreams.s113 >>> (((p0 % 113) * 15) % 113)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 113 2086600993532989567688276864622206 15 15 p0 j (by decide) (by omega) rfl hm113
  have hstep20 := andGuard_testBit _ _ j hstep19 hbit113
  have hbit71 : (canonicalStreams.s71 >>> (((p0 % 71) * 70) % 71)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 71 1904538357533391683582 16 70 p0 j (by decide) (by omega) rfl hm71
  have hstep21 := andGuard_testBit _ _ j hstep20 hbit71
  exact hstep21

private def checkAndBuildMask (p0 M : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (j, r, ta, ua, tb, ub, k) :: rest, acc =>
    if acceptsRule (p0 + M * j) r ta ua tb ub k then
      checkAndBuildMask p0 M rest (acc ||| (1 <<< j))
    else
      none

private theorem sound_checkAndBuildMask (p0 M : Nat) :
    ∀ (ws : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) (acc clearMask : Nat),
      checkAndBuildMask p0 M ws acc = some clearMask →
      ∀ j, clearMask.testBit j = true →
      acc.testBit j = true ∨ Goal (p0 + M * j)
  | [], acc, clearMask, h, j, hbit => by
    simp only [checkAndBuildMask, Option.some.injEq] at h
    subst h
    exact Or.inl hbit
  | (j0, r, ta, ua, tb, ub, k) :: rest, acc, clearMask, h, j, hbit => by
    simp only [checkAndBuildMask] at h
    by_cases hok : acceptsRule (p0 + M * j0) r ta ua tb ub k = true
    · simp only [hok, ↓reduceIte] at h
      rcases sound_checkAndBuildMask p0 M rest (acc ||| (1 <<< j0)) clearMask h j hbit with hacc | hg
      · rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true] at hacc
        rcases hacc with ha | hj0
        · exact Or.inl ha
        · have hjeq : j = j0 := of_decide_eq_true hj0
          subst hjeq
          exact Or.inr (sound_acceptsRule (p0 + M * j) r ta ua tb ub k hok)
      · exact Or.inr hg
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
      nomatch h

private def LOW : Nat := 100000000000000000
private def HIGH : Nat := 1000000000000000000

private def verifyRemsCert (st : Streams) :
    List Nat → List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) → Bool
  | [], _ => true
  | _, [] => false
  | r0 :: rs, ws :: wss =>
    let p0 := r0 + M6 * ((LOW - r0) / M6 + 1)
    if HIGH < p0 then
      verifyRemsCert st rs wss
    else
      let nSteps := (HIGH - p0) / M6 + 1
      let bits := sieveBits st p0 nSteps
      match checkAndBuildMask p0 M6 ws 0 with
      | none => false
      | some clearMask =>
        ((bits ||| clearMask) == clearMask) && verifyRemsCert st rs wss

private theorem sound_verifyRemsCert (st : Streams) :
    ∀ (rs : List Nat) (wss : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat))),
      verifyRemsCert st rs wss = true →
      ∀ r0, r0 ∈ rs →
        r0 + M6 * ((LOW - r0) / M6 + 1) ≤ HIGH →
        ∀ j,
          (sieveBits st (r0 + M6 * ((LOW - r0) / M6 + 1))
            ((HIGH - (r0 + M6 * ((LOW - r0) / M6 + 1))) / M6 + 1)).testBit j = true →
          Goal ((r0 + M6 * ((LOW - r0) / M6 + 1)) + M6 * j) := by
  intro rs
  induction rs with
  | nil =>
    intro _ _ _ hmem _ _ _
    nomatch hmem
  | cons r tl ih =>
    intro wss hv r0 hmem hp0 j hbit
    cases wss with
    | nil =>
      unfold verifyRemsCert at hv
      nomatch hv
    | cons ws wss2 =>
      unfold verifyRemsCert at hv
      cases hmem with
      | head =>
        have hnlt : ¬ (HIGH < r + M6 * ((LOW - r) / M6 + 1)) := Nat.not_lt.mpr hp0
        simp only [hnlt, ↓reduceIte] at hv
        cases hcm : checkAndBuildMask (r + M6 * ((LOW - r) / M6 + 1)) M6 ws 0 with
        | none =>
          rw [hcm] at hv
          nomatch hv
        | some clearMask =>
          rw [hcm] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          have hcm_bit : clearMask.testBit j = true := by
            rw [← hv.1, Nat.testBit_or, hbit]
            rfl
          rcases sound_checkAndBuildMask _ M6 ws 0 clearMask hcm j hcm_bit with h0 | hg
          · simp at h0
          · exact hg
      | tail _ htl =>
        by_cases hgt : HIGH < r + M6 * ((LOW - r) / M6 + 1)
        · simp only [hgt, ↓reduceIte] at hv
          exact ih wss2 hv r0 htl hp0 j hbit
        · simp only [hgt, ↓reduceIte] at hv
          cases hcm : checkAndBuildMask (r + M6 * ((LOW - r) / M6 + 1)) M6 ws 0 with
          | none =>
            rw [hcm] at hv
            nomatch hv
          | some clearMask =>
            rw [hcm] at hv
            simp only [Bool.and_eq_true] at hv
            exact ih wss2 hv.2 r0 htl hp0 j hbit


private def certChunk0 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(118849,49,0,19795,0,1,0),(411378,14,0,167,0,1,0),(1350357,49,1,6142,0,83,0),(1673620,44,1,31,0,1,0),(2342739,44,1,81,0,27,0),(2668006,49,0,635,0,2,0),(2716486,74,1,635,0,127,1),(2937176,29,0,4378,0,1,0)],
  [(59022,24,0,815,0,1,0),(436259,19,1,772,0,386,0),(937017,9,0,314,0,1,0),(1015442,29,0,869,0,1,0),(1664436,39,1,7831,0,1,0),(2062932,29,1,2183,0,1,0),(2085368,29,1,66,0,1,0),(2784641,44,0,111,0,1,1),(3132898,29,1,416361,0,1,0),(3180564,34,1,9779,0,11,0),(3244541,14,1,137,0,1,0)],
  [(63719,74,1,55,0,1,0),(174440,29,1,22,0,11,0),(487098,29,0,173,0,1,0),(621323,34,0,6697,0,1,0),(625322,14,0,167,0,1,0),(1368476,29,0,218,1,218,1),(2394922,29,1,22,0,11,0),(2588401,4,0,163,0,1,0),(3005360,14,0,489,0,1,0),(3199995,44,1,303,0,1,0),(3320363,9,1,131,0,131,0)],
  [(169868,14,0,489,0,1,0),(312500,29,0,249,0,2,1),(327636,34,1,583,0,53,0),(672609,19,0,10126,0,1,0),(801678,29,1,22,0,1,0),(1168594,29,1,22,0,1,0),(1517217,29,1,22,0,1,0),(1582543,39,0,584,0,1,0),(2010339,14,1,173,0,173,0),(2121023,19,1,167,0,1,0),(2523698,14,0,139,0,1,0),(2593435,29,1,22,0,1,0),(2595055,19,0,32204,0,1,0),(3008523,24,0,2759,0,1,0),(3077083,29,1,22,0,1,0),(3083677,19,0,3058,0,1,0),(3353331,29,0,1,0,111,1),(3400201,34,1,24367,0,3481,0),(3453313,14,1,131,0,131,0)],
  [(194701,79,0,1342,0,1,0),(475362,24,0,167,0,1,0),(485020,14,0,489,0,1,0),(576005,49,1,124375,0,199,0),(615729,29,0,222,1,222,1),(803447,39,0,179,0,16,0),(961563,19,1,737,0,1,0),(1211891,74,1,465,0,1,0),(1260135,29,1,1186,0,1,0),(1599135,34,1,163,0,1,0),(2885785,74,0,3,1,501,1),(3164476,14,0,17947,0,1,0),(3194492,39,0,1384,0,59,0),(3601822,59,0,834,0,1,1),(3616867,34,1,41251,0,71,0)],
  [(642631,69,1,262,0,1,0),(788831,14,1,179,0,1,0),(888197,54,1,103,0,103,0),(915919,29,0,219,1,219,1),(981537,29,0,3,0,11,1),(1796388,54,1,121,0,121,0),(2370084,44,0,3,1,981,1),(2494822,64,0,191,0,1,0),(3074906,34,1,197,0,1,0),(3333865,14,1,151,0,1,0),(3487697,64,0,3007,0,1,0),(3600816,44,0,111,0,1,1)],
  [(199799,9,0,278,0,1,0),(322224,29,0,11,1,11,1),(650623,9,0,179,0,1,0),(773367,29,0,11,1,11,1),(909333,54,0,103,1,103,1),(1101681,54,1,131,0,131,1),(1607373,4,0,167,0,1,0),(2422116,34,0,6391,0,1,0),(2437695,24,0,2759,0,1,0),(2847238,74,1,915,0,183,0),(2990117,39,0,101,0,16,0),(3148601,29,1,249,0,1,0),(3248976,29,0,489,0,2,1),(3340379,74,0,1,1,15,1),(3606818,74,0,15,0,11,1)],
  [(170546,74,0,3,1,15,1),(327292,74,1,1905,0,127,0),(578503,64,0,13,0,43,1),(629037,74,0,1,1,15,1),(719457,39,0,584,0,1,0),(1073741,9,1,382,0,382,0),(1095949,29,1,249,0,83,0),(1212307,14,0,1707,0,1,0),(1270211,39,1,1696,0,16,0),(1279602,29,0,66,0,1,1),(1493843,14,0,573,0,1,0),(2288384,79,1,54448,0,664,0),(2403863,29,1,249,0,83,0),(2701107,19,0,1994,0,1,0),(2824918,54,0,1,0,89,1),(3055943,74,1,141,0,141,0),(3428280,4,0,523,0,1,0)],
  [(22668,9,1,12191,0,167,0),(50589,34,0,781,0,1,0),(673686,69,1,2786,0,2786,0),(933386,24,0,167,0,1,0),(1093841,54,0,11,0,61,1),(1309753,29,0,186,1,186,1),(1390125,64,0,559,0,1,1),(1484747,44,1,81,0,27,0),(1747699,34,1,21497,0,37,0),(1856745,34,1,583,0,53,0),(2246379,74,0,3,1,15,1),(2781614,44,0,639,0,1,1),(2843446,4,0,151,0,1,0)],
  [(15009,19,1,163,0,1,0),(404598,29,1,942,0,157,1),(659708,49,1,17375,0,25,0),(683107,44,1,447,0,1,0),(733869,19,1,11,0,1,0),(796759,29,1,6882,0,6882,1),(1416902,19,1,107,0,107,0),(1640633,74,1,2865,0,1,0),(1643084,49,1,106465,0,107,0),(1882193,54,0,1,0,71,1),(2439978,44,0,131,0,1,0)],
  [(138099,19,1,596,0,298,1),(256030,74,1,475,0,95,1),(518930,9,0,197,0,1,0),(930562,34,0,173,0,31,0),(1253084,29,0,362,1,362,1),(1262465,74,0,85025,0,1,0),(1515025,19,1,334,0,1,0),(1815984,54,0,59,1,6431,1),(2086397,14,1,151,0,1,0),(2605712,74,1,635,0,1,0),(2657727,59,1,316,0,316,0),(2669391,74,1,95,0,95,0),(2994584,44,1,183,0,1,0),(3000310,64,0,4223,0,1,0)],
  [(779113,44,0,15707,0,1,0),(1284233,19,1,107,0,107,0),(1473549,29,1,166,0,1,0),(1508694,64,1,43,0,1,0),(1589346,39,0,1793,0,1,0),(2237702,19,1,83,0,83,0),(2409811,74,0,141,0,1,1),(2610376,19,1,11,0,1,0),(3210677,24,0,167,0,1,0)],
  [(188988,99,0,62,0,1,1),(198003,74,1,205,0,1,0),(515914,74,0,3477,0,1,0),(1090353,39,0,584,0,1,0),(1196563,74,1,5073,0,19,0),(1459485,24,0,4895,0,1,0),(1758199,69,0,1517,0,1,0),(2117280,34,1,4543,0,11,0),(2653315,74,0,796461,0,1,0),(2798455,24,0,9455,0,1,0),(3116655,74,1,285,0,19,0),(3123133,19,1,11,0,1,0),(3315874,54,0,1529,0,1,1),(3345259,24,0,671,0,1,0),(3395257,4,0,167,0,1,0),(3621333,24,0,815,0,1,0)],
  [(69555,54,1,67,0,67,0),(644379,64,0,41,0,199,1),(1560451,14,0,181,0,1,0),(1692022,9,1,149,0,149,0),(1866667,14,1,137,0,1,0),(1983003,64,1,3139,0,1,0),(2125075,19,1,197,0,197,0),(2257123,29,1,298,0,1,0),(2287809,29,1,66,0,1,0),(2636297,74,1,22713,0,3,1),(2640956,14,0,573,0,1,0),(3230399,29,1,66,0,1,0)],
  [(23972,44,0,36783,0,1,0),(257869,49,1,2675,0,25,0),(777075,39,0,1208,0,1,0),(790577,59,0,604,0,163,0),(1042675,64,1,179,0,1,1),(1053519,29,1,474,0,1,0),(1057366,29,1,573717,0,1,0),(1115201,24,0,167,0,1,0),(1234139,29,1,139,0,1,1),(1368600,29,1,33078,0,222,1),(1643854,9,0,197,0,1,0),(1888868,4,0,179,0,1,0),(2035201,74,0,15,0,19,1),(2250145,74,0,57,0,25,1),(2379783,29,1,22,0,11,0),(2691791,29,0,73,1,73,1),(3080972,19,1,11,0,1,0),(3151934,14,1,193,0,1,0),(3319920,29,1,22,0,11,0),(3373604,14,1,131,0,131,0),(3448139,74,1,285,0,19,0)],
  [(692,29,1,167,0,1,0),(282490,54,0,737,0,1,1),(354486,19,1,11,0,1,0),(1261666,74,1,475,0,95,1),(1320336,9,0,314,0,1,0),(2010954,19,1,11,0,1,0),(2319097,4,0,167,0,1,0),(2552311,74,1,118275,0,1,0),(2591158,4,0,199,0,1,0),(2622973,74,0,201,0,95,0),(2750628,44,0,12231,0,1,0),(2904482,34,1,3157,0,287,0)],
  [(282563,14,1,13659,0,471,0),(368020,19,0,398,0,1,0),(557254,74,0,573,0,19,0),(561950,79,0,47,0,32,0),(699562,19,1,11,0,1,0),(1234647,64,0,13,0,43,1),(2293157,14,1,5191,0,1,0),(3027656,9,1,778,0,778,0)],
  [(174360,74,0,3,0,95,1),(341587,29,0,3,0,11,1),(393958,29,0,3,0,11,1),(665276,9,1,167,0,167,0),(1232020,19,1,11,0,1,0),(1262733,14,1,151,0,1,0),(1336037,4,0,167,0,1,0),(2101008,29,0,274,1,274,1),(2494081,29,0,111,0,1,1),(2922231,19,1,83,0,83,0),(2974580,14,1,193,0,1,0),(3043993,29,0,173,0,1,0),(3198764,69,1,302,0,302,0),(3201400,19,0,151,0,1,0),(3305906,74,1,95,0,19,0),(3348476,74,1,285,0,19,0),(3427241,29,0,3,0,11,1),(3469310,19,0,14762,0,1,0),(3508319,74,0,267,0,19,1)],
  [(375224,29,1,22,0,1,0),(690429,29,1,341,0,1,0),(1112565,24,0,9455,0,1,0),(1332999,54,1,59,0,59,0),(1386328,9,0,278,0,1,0),(1615375,29,1,22,0,1,0),(1699225,54,1,61,0,1,0),(2253787,9,1,382,0,382,0),(2404323,49,0,635,0,2,0),(2416219,24,0,17711,0,1,0),(2417314,39,0,1208,0,1,0),(2743323,39,0,1208,0,1,0),(3096049,34,1,1043,0,149,0),(3126185,74,1,303,0,303,0)],
  [(58611,19,0,1177,0,1,0),(335832,49,1,415,0,415,0),(385068,19,1,428,0,1,0),(457477,64,0,13,0,67,1),(762125,29,0,942,0,1,1),(816476,34,0,407,0,1,0),(900293,19,1,262,0,1,1),(1251130,19,0,151,0,1,0),(1255278,19,0,1,0,236,1),(1266252,4,0,131,0,1,0),(1666711,84,0,2771,0,1,0),(2918026,49,1,7585,0,1,0),(2955856,34,1,6437,0,157,0)]
]
private def certChunk1 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(686365,39,0,8384,0,1,0),(748004,29,0,219,1,219,1),(1079720,29,0,579,0,1,0),(1085726,4,0,151,0,1,0),(1271638,49,1,173,0,173,0),(1908746,29,1,186,0,186,0),(2497301,19,0,2,0,149,1),(2684006,9,0,386,0,1,0)],
  [(170124,29,0,579,0,1,0),(733237,19,0,1,0,103,1),(1271386,29,0,1826,0,1,0),(1667854,74,0,5,1,75,1),(1809389,14,1,179,0,1,0),(1837253,24,0,6527,0,1,0),(2294192,39,0,584,0,1,0),(2387001,74,0,3,1,15,1),(2845087,54,0,1,0,71,1),(3113946,9,0,179,0,1,0),(3278842,29,0,11,1,11,1),(3385977,14,1,471,0,471,0),(3442581,59,1,556,0,278,1),(3538197,39,0,1208,0,1,0),(3619230,54,0,121,1,121,1)],
  [(75253,14,1,471,0,471,0),(148726,29,1,186,0,62,0),(234577,54,0,1,0,737,1),(333898,34,0,3127,0,1,0),(851898,64,0,1,1,403,1),(1608675,74,0,3,1,15,1),(1895680,4,0,163,0,1,0),(2306695,59,0,4,0,89,1),(2539884,4,0,191,0,1,0),(2577766,69,1,2527,0,2527,0),(2905178,14,1,471,0,471,0),(2971927,4,0,167,0,1,0),(2997700,54,0,11,0,61,1),(3171260,4,0,199,0,1,0),(3287439,4,0,179,0,1,0),(3290104,49,1,34225,0,34225,0)],
  [(92717,24,0,4895,0,1,0),(263081,19,0,1,0,103,1),(318895,39,0,584,0,1,0),(636051,69,1,1786,0,19,0),(703894,44,1,31,0,1,0),(875189,19,0,1,0,122,1),(1378417,29,1,139,0,1,1),(1438592,84,1,8041,0,187,0),(1575850,59,0,74,1,444,1),(1595697,54,1,61,0,1,0),(1611798,29,1,1529,0,1,0),(1666429,44,0,1,0,183,1),(1957355,74,0,1,1,5,1),(2785377,29,0,869,0,1,0),(2994117,24,0,2759,0,1,0),(3131869,14,1,173,0,173,0),(3322609,29,1,222,0,111,0),(3457983,9,1,149,0,149,0)],
  [(286427,19,0,151,0,1,0),(727739,19,1,67,0,1,0),(901693,24,0,6215,0,1,0),(1182793,19,0,1,0,236,1),(1260549,19,0,772,0,1,1),(1412870,74,0,3,1,15,1),(1454252,19,1,32804,0,1,0),(1936185,64,1,1339,0,1,0),(2107093,74,0,3,1,15,1),(2504984,24,0,28055,0,1,0),(2792502,69,1,13433,0,101,0),(2954483,29,1,242,0,11,0),(2995114,74,0,1,1,15,1),(3268307,29,0,6031,0,1,0),(3495735,59,1,772,0,1,0)],
  [(133344,34,1,187553,0,37,0),(507166,4,0,131,0,1,0),(685652,39,0,179,0,16,0),(971139,59,0,732,1,22692,1),(1064879,44,1,12927,0,1,1),(1096828,29,1,1298,0,11,0),(1354388,19,0,1,0,103,1),(1401844,24,0,7535,0,1,0),(2069005,9,0,314,0,1,0),(2166429,74,0,15,0,11,1),(2171082,54,1,59,0,59,0),(2177193,29,1,22,0,11,0),(2523974,44,0,38979,0,1,1),(2562758,74,0,3,1,15,1),(3097134,29,1,22,0,11,0),(3130424,49,0,70705,0,2,0)],
  [(356637,19,1,412,0,412,0),(386200,59,0,93,0,1,1),(440619,24,0,1991,0,1,0),(1268037,19,0,26219,0,1,0),(1942082,29,1,62,0,2,0),(2061761,24,0,7031,0,1,0),(2108148,29,1,37,0,1,0),(2328981,29,1,66,0,1,0),(2595834,69,1,80794,0,58,0),(3190782,59,1,79,0,79,0),(3582259,74,0,3,1,15,1)],
  [(202310,29,1,22,0,11,0),(265926,59,0,109,1,218,1),(388930,19,0,4,0,11,1),(867381,29,1,22,0,11,0),(1412886,29,1,474,0,1,0),(1415726,54,0,5183,0,1,0),(2117143,79,1,1276,0,11,0),(2364899,19,1,412,0,412,0),(2413140,14,0,447,0,1,0),(2774297,29,1,22,0,11,0),(3497088,14,1,471,0,471,0)],
  [(319027,14,0,447,0,1,0),(447334,59,0,2,0,127,1),(543917,14,0,573,0,1,0),(767689,9,1,2489,0,131,0),(828672,19,0,398,0,1,0),(954832,19,0,4,0,11,1),(1096216,39,1,5764,0,1,0),(1334343,19,0,28556,0,1,0),(1483281,39,0,179,0,94,0),(2544671,44,1,6499,0,1,0),(3030387,29,0,62,1,62,1),(3091108,64,1,43,0,1,0),(3230672,29,1,22,0,1,0)],
  [(44129,19,0,4,0,163,1),(137131,4,0,179,0,1,0),(162023,39,0,584,0,1,0),(208839,24,0,2759,0,1,0),(419885,79,0,8,1,656,1),(452746,24,0,695,0,1,0),(699815,74,1,123,0,1,0),(787098,49,0,56398,0,1,0),(811027,34,1,8897,0,217,0),(879290,19,0,4,0,11,1),(1209718,29,0,1362,0,1,0),(1256013,4,0,131,0,1,0),(1461827,79,0,98512,0,1,0),(1877004,54,0,167,1,167,1),(1887069,59,0,173046,0,1,0),(2220551,19,0,332,0,1,1),(2254989,49,1,4975,0,4975,0),(2278875,19,0,788,0,1,1),(2460744,19,1,131,0,1,0),(2522856,19,1,37442,0,193,0),(2951854,89,0,2,1,762,1),(3434844,19,0,151,0,1,0),(3549266,9,0,278,0,1,0)],
  [(409087,19,0,4,0,11,1),(531223,49,1,565,0,565,0),(1221036,29,0,3,0,11,1),(1317829,9,1,5863001,0,149,0),(1327582,29,0,3,0,11,1),(1370420,14,0,573,0,1,0),(1657766,59,1,556,0,278,0),(1809140,19,0,32204,0,1,0),(1823583,29,0,3,0,11,1),(2134817,29,0,111,0,1,1),(2143100,29,0,3,0,11,1),(2248772,89,1,194,0,1,0),(2824336,74,0,6519,0,1,1),(2987435,89,0,2491,0,1,0),(3010868,29,0,3,0,11,1),(3168756,19,0,4,0,11,1)],
  [(15375,29,1,242,0,11,1),(437107,44,0,1611,0,193,0),(446883,29,0,11,1,11,1),(534388,14,0,489,0,1,0),(717843,39,0,64076,0,1,0),(722813,44,0,3,0,61,1),(1272612,74,1,465,0,31,1),(1343860,74,1,825675,0,101,1),(1672683,4,0,131,0,1,0),(1688379,44,0,137,0,27,1),(1986311,29,0,1507,0,1,0),(2228306,79,0,1,0,664,1),(2683884,74,0,1,1,5,1),(2728850,24,0,311,0,1,0),(2973279,49,1,2675,0,25,0),(3092706,74,0,1,1,15,1)],
  [(190490,34,1,1177,0,11,0),(308195,44,0,1,1,327,1),(441060,14,1,173,0,173,0),(576815,19,0,788,0,1,1),(710639,9,1,7258,0,382,0),(1055607,39,0,4952,0,1,0),(1224993,29,0,66,0,1,1),(1543440,59,1,93,0,93,0),(1701792,74,1,208661,0,1,0),(1711916,19,1,131,0,1,0),(1896438,19,0,4,0,11,1),(2008243,39,0,1208,0,1,0),(2032495,24,0,695,0,1,0),(2103139,19,0,28556,0,1,0),(2205126,29,0,66,0,1,1),(2356314,29,1,186,0,62,0),(2838314,39,1,772,0,1,0),(3228893,24,0,1727,0,1,0),(3276270,29,1,186,0,62,0),(3348122,69,1,4747,0,1,0)],
  [(120465,74,1,3346311,0,37599,0),(178944,34,0,1903,0,1,0),(369260,14,1,173,0,173,0),(540142,9,0,179,0,1,0),(638933,19,0,4,0,11,1),(893559,59,1,111,0,3,0),(1046229,74,0,471,0,1,1),(1119345,79,0,1,0,292,1),(1759579,24,0,167,0,1,0),(2314107,39,1,15826,0,1,0),(2698315,39,0,179,0,16,0),(2702858,44,0,131,0,1,0),(2935219,54,1,67,0,67,0),(3028125,29,1,57702,0,1,0),(3098730,44,1,167,0,1,0),(3126979,19,0,122,0,11,0),(3415125,84,0,199,0,53,0),(3564691,19,0,4,0,11,1)],
  [(141016,44,1,13527,0,1,0),(186252,39,0,584,0,1,0),(372173,59,1,978,0,489,1),(884455,9,1,3173,0,167,0),(934428,74,0,1,1,15,1),(1030977,74,1,2865,0,191,1),(1216931,19,0,4,0,11,1),(1375178,54,1,6649,0,1,0),(1769918,19,1,412,0,412,0),(2203164,29,0,1507,0,1,0),(2405006,4,0,179,0,1,0),(2640451,9,0,278,0,1,0),(2750461,19,1,716,0,716,0),(3197025,29,0,869,0,1,0),(3559406,24,0,1727,0,1,0)],
  [(265292,19,0,692,0,1,1),(682779,4,0,151,0,1,0),(742682,14,1,151,0,1,0),(958049,39,0,584,0,1,0),(987653,9,0,314,0,1,0),(1055621,74,0,15,0,11,1),(1281285,14,0,489,0,1,0),(1336383,39,0,3392,0,1,0),(1385800,24,0,695,0,1,0),(1631694,29,1,222,0,111,0),(2004674,4,0,163,0,1,0),(2132610,74,0,203275,0,3,0),(2157335,29,0,453,0,1,1),(2363654,59,0,1,0,321,1),(2769875,19,1,262,0,1,1)],
  [(72491,14,0,167,0,1,0),(283622,74,1,265,0,1,0),(380400,59,0,411,0,2,0),(853114,19,0,236,0,1,1),(990661,64,0,559,0,1,1),(1340882,54,1,157,0,157,0),(1787086,9,0,278,0,1,0),(2327014,4,0,139,0,1,0),(2370497,49,1,565,0,565,0),(2452542,44,0,1503,0,1,1),(2465431,39,0,584,0,1,0),(2470599,4,0,191,0,1,0),(2949748,94,1,137093,0,11,1),(3153259,14,1,131,0,131,0)],
  [(296414,9,1,274,0,274,0),(472024,19,1,412,0,1,0),(805019,74,0,1,1,15,1),(1030500,19,0,4,0,181,1),(1272758,29,1,66,0,1,0),(1308095,29,1,298,0,1,0),(1381408,54,1,67,0,67,0),(1508789,74,0,5,1,565,1),(1583137,34,1,163,0,1,0),(1624799,24,0,4895,0,1,0),(1894742,29,1,66,0,1,0),(2206464,89,1,67,0,1,0),(2241433,74,0,15,1,75,1),(2300404,29,0,591,0,1,1),(2302857,34,0,51947,0,73,0),(2679331,24,0,6527,0,1,0),(2726636,29,1,37,0,1,0),(3194733,29,1,1071906,0,1,0)],
  [(17705,29,1,22,0,11,0),(167531,14,0,167,0,1,0),(276191,44,1,183,0,1,0),(449133,74,0,1,1,15,1),(493653,19,1,298,0,1,0),(511884,54,0,24299,0,1,0),(649267,34,1,1337,0,191,0),(749330,19,0,388,0,1,1),(761302,9,0,314,0,1,0),(871694,9,1,149,0,149,0),(940982,4,0,199,0,1,0),(1165891,9,0,314,0,1,0),(1362338,9,1,18203,0,167,0),(1617749,4,0,179,0,1,0),(1977344,14,1,131,0,131,0),(1996737,29,1,22,0,11,0),(2237894,34,1,1277509,0,1,0),(2308265,49,1,4387,0,4387,0),(2493281,14,0,181,0,1,0),(2977780,19,0,1,0,107,1),(3581566,19,0,4,0,67,1)],
  [(33810,74,1,93,0,3,0),(41029,24,0,191,0,1,0),(73180,9,1,346,0,346,0),(117212,9,0,314,0,1,0),(494686,44,1,603,0,1,0),(496275,29,1,573,0,1,0),(912832,29,0,458,0,1,1),(1067039,54,0,59,1,59,1),(1537321,19,0,388,0,1,1),(1563707,4,0,131,0,1,0),(1596226,19,0,122,0,1,1),(1659666,9,1,382,0,382,0),(1799707,64,0,1,0,559,1),(1970317,14,0,139,0,1,0),(2073970,14,1,193,0,1,0),(2188196,34,0,581,0,31,0),(2263620,19,0,151,0,1,0),(2426803,84,1,84151,0,1,0),(2454520,19,0,236,0,1,1),(2741950,29,1,22,0,1,0),(3587110,24,0,6215,0,1,0)]
]
private def certChunk2 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(166829,44,0,3,1,981,1),(200280,14,0,167,0,1,0),(342345,54,1,151,0,1,1),(557845,34,0,5983,0,1,0),(697224,19,0,388,0,1,1),(824612,19,0,274,0,1,1),(1102268,74,1,55,0,11,0),(1355667,54,0,1,0,197,1),(1394005,49,1,565,0,565,0),(1428296,29,1,906,0,302,0),(1493239,19,0,122,0,1,1),(1554972,24,0,695,0,1,0),(1598671,29,1,121,0,11,0),(1651631,74,0,1,1,15,1),(1813633,64,0,1,0,559,1),(2133638,99,0,2075,0,4,0),(2377057,19,0,236,0,1,1),(2435119,44,0,1,1,327,1),(2636954,64,0,13,0,43,1),(2874083,9,0,179,0,1,0),(2941174,34,1,163,0,1,0),(3601755,59,0,4,1,732,1)],
  [(378031,9,1,149,0,149,0),(796945,19,0,122,0,1,1),(1056126,19,1,412,0,1,0),(1456901,29,1,139,0,1,1),(1615685,74,1,5907,0,3,0),(1749632,19,1,716,0,1,0),(2322760,19,0,388,0,1,1),(2883757,79,1,88,0,1,0),(2925662,19,1,10919,0,1,0),(3050262,19,0,274,0,1,1),(3080675,54,0,167,1,167,1),(3471780,29,0,158,1,158,1)],
  [(658763,19,0,4,0,67,1),(2060496,44,1,31,0,1,0),(2313078,34,1,9779,0,11,0),(2554665,54,0,139,0,131,0),(3157424,4,0,167,0,1,0),(3332761,34,1,52451,0,7493,0),(3388938,34,0,1393,0,1,0)],
  [(617852,44,1,519,0,1,1),(907405,29,1,222,0,1,0),(1122147,29,1,314,0,2,0),(1390189,29,0,66,0,1,1),(1440313,64,0,51609727,0,1,0),(1449429,9,1,149,0,149,0),(1524034,24,0,1199,0,1,0),(1757754,29,0,66,0,1,1),(2089068,14,1,173,0,173,0),(2242106,29,1,3441,0,1,0),(2255620,14,1,471,0,471,0)],
  [(947421,59,1,2883,0,3,0),(1188166,4,0,419,0,1,0),(1446052,4,0,191,0,1,0),(1523019,64,0,147199,0,1,0),(1759111,44,1,167,0,1,1),(1809401,69,0,7,0,41,1),(2225814,29,0,11,1,11,1),(2418021,59,0,267,1,534,1),(3039049,29,1,249,0,1,0),(3243707,69,0,1,1,94,1),(3279268,69,1,151,0,151,0),(3345519,9,1,151,0,1,0),(3408956,9,0,314,0,1,0)],
  [(86432,34,0,917,0,1,0),(411337,54,0,59,1,59,1),(1077508,59,0,1,0,852,1),(1887218,59,1,7067,0,1,0),(2043551,64,1,63011,0,1,0),(2500107,34,0,917,0,1,0),(3465943,19,1,772,0,386,0)],
  [(34427,44,0,131,0,1,0),(379000,14,0,447,0,1,0),(776655,44,0,1,0,303,1),(902151,49,1,565,0,565,0),(979366,29,1,2662,0,1,1),(1178727,29,1,166,0,1,0),(1696005,14,1,137,0,1,0),(1977525,69,1,193,0,1,1),(2136625,9,1,346,0,346,0),(2311722,29,1,222,0,111,0),(2497795,29,0,111,0,11,1),(2599721,64,1,107,0,1,0),(2753824,4,0,151,0,1,0)],
  [(150486,74,0,3,1,15,1),(338649,49,1,5125,0,25,0),(416493,19,0,388,0,11,0),(661551,19,0,3058,0,1,0),(752872,89,0,1503,0,2,1),(1150688,14,1,173,0,173,0),(1724227,54,1,517,0,517,0),(2419453,9,1,167,0,167,0),(3098017,74,0,3,1,15,1),(3502709,14,1,137,0,1,0),(3507667,4,0,131,0,1,0),(3599882,59,0,764,0,3,0)],
  [(599811,14,1,137,0,1,0),(944823,34,1,163,0,1,0),(1044948,34,1,1043,0,149,0),(1117187,4,0,199,0,1,0),(1662471,29,1,22,0,11,0),(1758930,29,1,22,0,11,0),(1968617,74,1,465,0,1,0),(2088009,29,0,131,1,131,1),(2180406,29,1,22,0,11,0),(2377287,34,0,781,0,1,0),(2910374,24,0,1199,0,1,0),(3194012,29,1,242,0,1,0),(3492604,44,1,183,0,1,0)],
  [(96974,89,0,3114,0,1,0),(142671,44,1,10919,0,1,0),(362800,19,1,262,0,1,0),(418920,54,1,571,0,571,0),(998533,9,0,278,0,1,0),(2251646,29,0,1,0,894,1),(2285995,29,0,1,0,111,1),(2804132,74,1,465,0,31,0),(2895032,24,0,695,0,1,0),(2906164,34,1,138103,0,763,0),(3089236,34,0,407,0,1,0),(3127430,74,0,3,0,55,1),(3347860,29,1,11098,0,62,0)],
  [(58662,74,0,3,1,15,1),(119034,9,1,131,0,131,0),(280327,29,0,222,1,222,1),(419346,74,1,6875,0,55,1),(704307,29,0,1826,0,1,0),(1017216,44,0,149,0,27,0),(1745834,34,1,1342517,0,1,0),(2096570,4,0,179,0,1,0),(2761038,9,0,314,0,1,0),(3400679,24,0,167,0,1,0)],
  [(29541,49,1,2825,0,113,0),(437059,9,0,314,0,1,0),(524707,19,0,122,0,11,0),(737541,24,0,695,0,1,0),(890859,24,0,167,0,1,0),(972925,74,1,20705,0,1,1),(1235137,29,0,3,0,11,1),(1726414,54,1,193,0,193,1),(1734163,14,1,471,0,471,0),(2481465,44,0,3,0,193,1),(2557656,29,0,579,0,1,0),(2663149,29,1,186,0,186,0),(2785389,14,1,179,0,1,0),(3057202,14,1,471,0,471,0),(3101482,24,0,6215,0,1,0)],
  [(787687,19,1,11,0,1,0),(1040663,34,1,3157,0,287,0),(1265317,54,0,1,0,71,1),(1422632,59,1,654,0,327,0),(1546379,9,0,179,0,1,0),(2655378,29,0,3,0,158,1),(2679553,29,1,597,0,1,0),(2814691,54,1,151,0,1,1),(3257548,14,0,447,0,1,0),(3499740,89,1,657,0,219,0)],
  [(180610,9,0,386,0,1,0),(725829,4,0,199,0,1,0),(950423,54,0,59,1,59,1),(958996,4,0,151,0,1,0),(1169319,29,0,66,0,1,1),(1391302,44,1,603,0,1,0),(1392392,54,0,59,1,59,1),(1884985,74,1,1425,0,1,0),(1914786,64,1,923,0,1,0),(2015032,29,0,66,0,1,1),(2466447,14,0,181,0,1,0),(3158683,29,0,298,0,1,1)],
  [(273229,29,1,242,0,11,1),(320911,44,0,1,0,303,1),(1176989,14,0,447,0,1,0),(1483837,44,1,17763,0,1,0),(1534704,29,0,186,1,186,1),(1555876,34,1,3157,0,287,0),(1646143,59,1,316,0,316,0),(1902291,69,0,1,1,94,1),(2108048,29,0,6,1,894,1),(2190265,34,1,1099,0,157,0),(2362426,69,0,2,0,889,1),(2573180,19,1,1474,0,1,0),(3066767,9,0,382,0,131,0),(3277983,19,1,11,0,1,0)],
  [(478077,9,1,346,0,346,0),(535598,19,1,11,0,1,0),(717200,74,1,2945,0,1,1),(1106178,14,0,447,0,1,0),(1670807,14,1,471,0,471,0),(1954665,39,0,34397,0,1,0),(2023525,9,0,179,0,1,0),(2530490,74,0,5,0,19,1),(2593576,49,1,39562,0,131,0),(2739834,49,0,1910,0,1,0),(2805996,44,0,131,0,1,0),(3008638,44,1,1791,0,1,0),(3423175,19,1,11,0,1,0),(3586242,74,1,7125,0,19,0)],
  [(307867,19,1,11,0,1,0),(1065590,29,1,942,0,157,1),(1096034,14,0,489,0,1,0),(1505592,54,0,167,1,167,1),(2017281,29,1,474,0,1,0),(2360346,4,0,179,0,1,0),(2446431,54,0,5183,0,1,0),(2651000,14,0,573,0,1,0),(2669290,14,1,179,0,1,0),(2748754,19,1,83,0,83,0),(3029015,74,1,1425,0,19,0),(3046272,34,1,1099,0,157,0),(3147891,19,1,11,0,1,0),(3485097,14,0,573,0,1,0)],
  [(1009741,59,0,20413,0,1,0),(1208304,29,1,109,0,1,0),(1460882,54,1,517,0,517,1),(1623598,9,1,167,0,167,0),(2084010,29,1,834,0,1,0),(2124986,19,1,11,0,1,0),(2364699,49,1,173,0,173,0),(2633550,9,1,274,0,274,0),(2692488,19,0,788,0,67,0),(3461792,54,0,71,0,1,1),(3467762,9,1,131,0,131,0),(3579526,39,0,584,0,1,0)],
  [(39912,39,0,584,0,1,0),(107485,54,1,167,0,167,0),(283293,39,0,7526,0,1,0),(301214,19,1,11,0,1,0),(754945,19,0,398,0,1,0),(773450,69,0,707,0,1,1),(1104162,74,1,57,0,3,0),(1689670,39,0,101,0,16,0),(1809977,29,1,6882,0,222,0),(1863413,54,0,1,0,71,1),(2006421,34,1,803,0,11,0),(2012652,79,1,44,0,11,0),(2373766,34,1,583,0,53,0),(2504845,14,1,5017,0,173,0),(3120762,64,0,1,0,71,1),(3345426,9,1,131,0,131,0),(3353478,74,0,15,0,19,1)],
  [(217088,14,1,173,0,173,0),(524475,19,1,524,0,1,0),(566893,29,0,69222,0,1,0),(1775064,19,1,11,0,1,0),(1824325,59,0,411,0,2,0),(1937587,19,1,1772,0,443,0),(2231696,19,1,11,0,1,0),(2667079,79,1,44,0,1,0),(2985213,9,0,197,0,1,0),(3085075,64,0,559,0,1,1),(3139606,34,1,3869,0,1,0),(3358283,19,1,11,0,1,0),(3409348,69,0,26978,0,1,0)]
]
private def certChunk3 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(74634,44,0,2727,0,1,0),(96614,19,1,167,0,1,1),(159688,24,0,671,0,1,0),(504032,64,0,2119,0,1,1),(1647196,14,1,471,0,471,0),(1669339,29,0,16761,0,1,0),(1974145,9,1,2869,0,1,0),(2839959,49,1,23165,0,205,0),(2891316,19,0,332,0,1,1),(2911715,29,0,11,1,11,1),(3546067,54,1,121,0,121,0)],
  [(36876,29,1,222,0,1,0),(749913,34,1,1727,0,1,0),(937507,39,0,584,0,1,0),(938487,44,1,519,0,1,0),(1414898,19,1,1727,0,1,0),(1565377,29,0,219,0,2,1),(1950516,24,0,695,0,1,0),(2149391,29,1,222,0,1,0),(2812597,29,0,1826,0,1,0),(2853257,54,0,59,1,59,1),(3149927,19,0,788,0,1,1),(3199506,9,0,386,0,1,0),(3490214,69,0,1,1,94,1),(3587726,24,0,9455,0,1,0)],
  [(124508,29,1,803,0,803,1),(774162,19,0,4,0,11,1),(1213662,69,1,6674,0,2,0),(1542691,9,0,314,0,1,0),(1679630,24,0,1991,0,1,0),(2095064,19,0,4,0,11,1),(2185204,64,1,1963,0,1,0),(2457151,19,0,4,0,11,1),(2572412,54,1,151,0,1,1),(2577250,64,0,871,0,1,1),(2638082,74,0,1,1,15,1),(3062525,19,0,4,0,11,1),(3186538,49,0,685,0,1,0)],
  [(358189,9,1,5206,0,274,0),(1072277,74,0,3,1,15,1),(1837890,59,0,12802,0,1,0),(2207927,19,0,151,0,1,0),(2264336,89,0,1,0,141,1),(2322072,79,0,16999,0,32,1),(2974072,29,0,1826,0,1,0),(2981153,19,1,412,0,412,0),(3070359,54,1,517,0,517,1),(3170075,19,0,4,0,11,1)],
  [(36340,69,0,74,1,74,1),(44295,19,0,4,0,11,1),(375327,79,1,460868,0,1,0),(513443,4,0,179,0,1,0),(1145482,14,1,179,0,1,0),(1217305,4,0,199,0,1,0),(1235628,19,0,4,0,11,1),(1534344,19,0,4,0,11,1),(1738109,24,0,62015,0,1,0),(1867400,44,1,2187,0,1,0),(1940034,49,0,25283,0,1,0),(2401510,29,1,358,0,1,0),(2706339,19,0,4,0,11,1),(2909661,29,1,474,0,1,0),(2949266,24,0,671,0,1,0),(3225362,19,0,332,0,1,1)],
  [(774417,14,1,151,0,1,0),(878420,9,1,17518,0,922,0),(957798,44,0,3,0,61,1),(1293791,9,0,278,0,1,0),(1373640,89,0,1,0,54,1),(1934988,4,0,199,0,1,0),(2876802,19,0,4,0,11,1),(2929535,24,0,191,0,1,0),(3103512,14,1,597,0,597,0),(3355682,29,1,22,0,1,0)],
  [(117412,19,0,398,0,1,0),(192019,19,1,412,0,412,0),(427617,24,0,695,0,1,0),(516010,19,0,4,0,11,1),(543931,14,1,5597,0,1,0),(655620,29,0,222,1,13098,1),(1280125,19,0,4,0,11,1),(1475087,19,0,151,0,1,0),(1541188,19,0,4,0,11,1),(1654311,39,0,584,0,1,0),(2127654,39,0,2222,0,1,0),(2144404,4,0,167,0,1,0),(2497914,49,0,685,0,1,0),(2545422,19,0,4,0,11,1),(3524247,14,0,181,0,1,0)],
  [(41861,59,1,788,0,2,0),(50437,59,0,1002,0,1,0),(107650,99,0,4,1,2020,1),(594185,29,0,3,0,11,1),(1213381,19,1,14884,0,244,0),(1409422,4,0,191,0,1,0),(1506990,39,1,772,0,1,0),(1907244,29,0,3,0,11,1),(2062018,29,0,219,1,219,1),(2295867,69,0,7,0,41,1),(2360722,4,0,131,0,1,0),(2380901,24,0,1199,0,1,0),(2515362,14,1,33441,0,471,0),(3107644,9,0,386,0,1,0),(3326835,14,1,173,0,173,0),(3382055,9,0,278,0,1,0),(3487592,29,0,869,0,1,0),(3566841,19,0,4,0,11,1)],
  [(19677,74,0,1,1,5,1),(182968,69,0,1,1,94,1),(809594,9,1,149,0,149,0),(1019649,74,0,1,0,139,1),(1444224,29,0,11,1,11,1),(1544262,19,0,236,0,1,1),(2646835,19,1,19982,0,1,0),(3007090,4,0,179,0,1,0),(3007896,29,0,10758,0,1,0),(3056810,79,0,1,0,22,1),(3185282,19,0,388,0,1,1),(3516467,74,0,36481,0,1,0)],
  [(47769,19,0,22742,0,1,0),(586414,29,0,66,0,1,1),(745578,29,1,249,0,83,0),(967801,14,1,137,0,1,0),(1129653,34,1,75047,0,71,0),(1646349,74,1,465,0,31,1),(1745897,44,1,167,0,1,1),(2340584,19,1,412,0,1,0),(2434453,19,0,4,0,67,1),(2849439,64,0,13,1,559,1),(2901276,19,0,388,0,1,1),(3001959,29,0,66,0,1,1)],
  [(481496,24,0,695,0,1,0),(864899,29,1,1146,0,191,1),(1088413,54,0,1,0,179,1),(1554271,29,1,543,0,1,0),(1811572,74,0,1,1,15,1),(1870011,74,1,615,0,1,0),(2019406,14,0,573,0,1,0),(2172380,19,0,28556,0,1,0),(2341486,4,0,167,0,1,0),(2675023,29,1,543,0,1,0),(2679656,64,1,2587,0,1,0),(2770725,34,1,163,0,1,0),(2829147,29,1,166,0,1,0),(3068230,29,0,186,1,186,1),(3165384,29,1,3441,0,111,0),(3201519,4,0,163,0,1,0),(3310276,19,0,122,0,1,1)],
  [(336737,54,0,59,1,59,1),(365474,39,0,19928,0,1,0),(372943,49,1,51035,0,173,0),(957928,49,1,565,0,565,0),(1024985,54,1,67,0,67,0),(1242380,64,1,179,0,1,1),(1484064,79,1,976,0,244,0),(1492726,9,1,167,0,167,0),(2269585,4,0,151,0,1,0),(2547109,59,0,1002,0,1,0),(2759386,19,0,1,0,107,1),(3329012,79,0,4,0,109,1),(3544150,79,1,134,0,67,0)],
  [(187666,29,1,474,0,1,0),(372851,69,0,2,0,9583,1),(659620,29,0,579,0,1,0),(1087049,94,1,71,0,1,0),(1520666,29,0,166,0,1,1),(1577082,29,1,22,0,11,0),(2083321,14,1,471,0,471,0),(2226877,9,1,382,0,382,0),(2397091,9,1,149,0,149,0),(2460613,14,1,151,0,1,0),(2502985,4,0,163,0,1,0),(2610845,19,1,412,0,1,0),(3044787,4,0,139,0,1,0),(3262689,29,1,242,0,1,0)],
  [(294618,9,1,131,0,131,0),(775668,49,1,415,0,415,0),(811792,9,1,346,0,346,0),(1184845,74,0,275,0,3,1),(1237945,24,0,1199,0,1,0),(1373812,49,1,28495,0,28495,0),(1653169,24,0,815,0,1,0),(1928072,19,1,412,0,1,0),(1976318,19,0,4,0,67,1),(2252120,69,0,362,0,1,1),(2253182,29,1,22,0,1,0),(2363905,69,0,74,1,74,1),(2663125,64,0,165191,0,1,1),(2950599,69,0,362,0,1,1),(2962696,34,1,1331,0,121,0),(3028536,44,1,183,0,1,0),(3556740,19,0,274,0,1,1)],
  [(221404,84,0,1007,0,1,0),(304409,44,0,12231,0,1,0),(668796,29,1,274,0,2,0),(674229,29,0,173,0,1,0),(709712,74,0,15,1,11325,1),(757301,44,1,31,0,1,0),(1293224,74,0,1,1,5,1),(1591333,19,1,278,0,139,1),(2096894,19,0,236,0,1,1),(2407741,44,1,31,0,1,0),(2623212,89,0,27,1,27,1),(2680652,54,1,151,0,1,1),(2870756,39,0,584,0,1,0),(3095109,34,1,3157,0,287,0)],
  [(728429,9,1,382,0,382,0),(977384,39,1,2332,0,1,0),(978404,89,0,46101,0,1,0),(1257185,29,1,3938,0,1,1),(1468115,59,0,158,1,316,1),(1756876,44,1,121347,0,1,0),(2106928,54,1,121,0,121,0),(2255164,29,0,579,0,1,0),(2438742,19,0,236,0,1,1),(2710674,59,1,762,0,1,0),(2764658,19,0,236,0,1,1)],
  [(157207,19,1,5428,0,5428,0),(535792,74,0,1,1,5,1),(665374,19,1,5428,0,5428,0),(861975,14,1,151,0,1,0),(1030879,19,0,46,0,11,0),(1149097,54,1,193,0,193,0),(1169236,59,0,642,1,1284,1),(1298893,29,1,222,0,1,0),(1320982,19,0,46,0,11,0),(1438284,34,1,803,0,11,0),(1844032,19,0,46,0,11,0),(1924528,9,0,278,0,1,0),(2532907,19,0,46,0,11,0),(2802366,39,0,1208,0,1,0),(3143813,9,0,386,0,1,0),(3396655,29,0,66,0,1,1)],
  [(16099,14,1,151,0,1,0),(429279,4,0,151,0,1,0),(870486,14,1,173,0,173,0),(1081100,69,0,137,0,1,0),(1156107,14,1,179,0,1,0),(1736345,19,0,1177,0,1,0),(1749809,19,0,46,0,11,0),(1807342,19,0,163,0,46,0),(1849578,29,1,222,0,111,0),(1912788,19,0,151,0,1,0),(2188345,69,1,358,0,1,0),(2368235,64,0,559,0,1,1),(2461101,9,1,7258,0,382,0),(2502825,14,0,447,0,1,0),(2761566,34,1,68231,0,1,0),(2777476,74,0,253005,0,1,0),(2846147,29,1,1146,0,191,1)],
  [(123556,54,1,4087,0,61,1),(186957,14,1,173,0,173,0),(210170,19,1,2116,0,92,0),(403088,59,1,13764,0,93,1),(475050,74,0,1,0,2787,1),(783152,4,0,191,0,1,0),(1012254,9,1,7258,0,382,0),(1361697,9,0,197,0,1,0),(1461326,19,0,46,0,11,0),(1926307,19,1,737,0,1,1),(1965632,19,0,46,0,11,0),(2221072,44,1,106731,0,1,0),(2224080,84,1,145469,0,3383,0),(2237349,19,1,15916,0,15916,0),(2928028,19,1,5428,0,5428,0),(2953727,49,0,13375,0,2,0),(3114891,39,0,8384,0,1,0),(3458696,34,0,1393,0,1,0),(3560371,9,0,278,0,1,0),(3579365,19,0,46,0,11,0)],
  [(28628,29,1,22,0,11,0),(62945,14,0,573,0,1,0),(492729,29,1,22,0,11,0),(1349677,14,0,181,0,1,0),(1417485,64,0,1,0,871,1),(1685707,74,0,1,1,5,1),(2123438,19,1,131,0,1,0),(2470276,29,1,22,0,11,0),(2655971,14,0,447,0,1,0),(3430265,34,1,1337,0,191,0),(3548408,29,1,22,0,11,0)]
]
private def certChunk4 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(147837,19,0,151,0,1,0),(190024,29,1,6431,0,1,0),(328839,59,0,321,0,1,1),(601760,69,0,889,0,2,1),(664067,29,1,1182,0,1,0),(1218541,34,1,150403,0,11,0),(1273835,24,0,8927,0,1,0),(1487428,74,0,1,1,15,1),(1536870,69,0,7,1,658,1),(1754994,29,0,1,0,111,1),(2372963,34,1,6437,0,157,0),(2478537,29,0,62,1,62,1),(2537146,19,0,5566,0,1,0),(2854719,19,1,5428,0,5428,0),(2923018,54,1,61,0,1,0),(2955708,69,1,259,0,259,0),(3127398,29,1,762693,0,1,0),(3610460,19,0,169004,0,1,0),(3638654,19,0,9062,0,1,0)],
  [(337547,19,1,5428,0,5428,0),(1070215,4,0,131,0,1,0),(1212027,4,0,163,0,1,0),(1627359,9,1,5206,0,274,0),(1659759,19,0,46,0,11,0),(1674623,54,1,2209,0,2209,0),(1801064,4,0,131,0,1,0),(2166308,49,1,2825,0,113,0),(2310419,59,0,1,0,393,1),(2982105,9,0,386,0,1,0),(3116093,14,0,447,0,1,0),(3138313,4,0,139,0,1,0),(3223332,14,1,3973,0,1,0),(3428634,19,1,2116,0,92,0),(3447235,9,0,386,0,1,0),(3494521,14,0,489,0,1,0)],
  [(183100,19,0,46,0,11,0),(512781,19,0,46,0,11,0),(595215,19,0,46,0,11,0),(599031,44,0,2727,0,1,0),(774482,9,1,5206,0,274,0),(793763,44,0,111,0,1,1),(901236,54,0,1,1,61,1),(1621012,54,0,1,0,71,1),(2090401,14,1,151,0,1,0),(2568239,14,0,573,0,1,0),(2996626,29,0,6,0,167,1),(3209514,29,1,4202,0,2,1),(3468558,14,1,179,0,1,0)],
  [(865530,29,0,11,1,11,1),(1377715,44,1,81,0,27,0),(1858228,34,1,583,0,53,0),(2033485,9,1,7258,0,382,0),(2192785,54,1,167,0,167,0),(2264532,14,1,173,0,173,0),(2319909,19,1,5428,0,5428,0),(3016088,19,1,8924,0,8924,0),(3241899,29,0,3,0,274,1)],
  [(123746,4,0,151,0,1,0),(215269,9,1,346,0,346,0),(281374,64,1,5891,0,1,0),(347659,14,0,447,0,1,0),(418895,9,1,149,0,149,0),(664612,14,1,179,0,1,0),(1239765,9,1,151,0,1,0),(1283226,19,0,9062,0,1,0),(1300774,34,0,1393,0,1,0),(1428297,69,0,173,1,173,1),(1641061,9,0,314,0,1,0),(2168157,9,0,386,0,1,0),(2514373,19,0,46,0,11,0),(2534182,19,0,398,0,1,0),(3080488,19,0,46,0,11,0),(3349408,4,0,151,0,1,0),(3488083,9,1,346,0,346,0),(3535924,54,1,3337,0,1,1)],
  [(24140,54,1,2893,0,2893,1),(43108,64,1,43,0,1,0),(156499,9,1,167,0,167,0),(280153,29,1,597,0,199,0),(679508,19,1,5612,0,2806,0),(686374,19,0,46,0,11,0),(711581,29,0,66,0,1,1),(755746,29,0,66,0,1,1),(1134921,19,0,46,0,11,0),(1399595,69,1,259,0,259,0),(1640795,9,1,167,0,167,0),(1648308,29,0,66,0,1,1),(2977299,54,1,8833,0,8833,0),(3184715,19,0,9313,0,92,0),(3240082,79,1,88,0,1,0),(3381451,19,0,46,0,11,0)],
  [(89813,74,0,12505,0,1,0),(128331,29,1,242,0,11,1),(246309,19,1,9476,0,92,0),(617938,29,0,186,1,186,1),(723794,99,0,197,0,1,0),(775318,4,0,179,0,1,0),(1365655,9,0,179,0,1,0),(1592589,29,0,6,1,894,1),(1676369,14,0,447,0,1,0),(1754398,4,0,139,0,1,0),(2137965,9,1,151,0,1,0),(2179782,49,1,2675,0,25,0),(2227491,29,0,579,0,1,0),(2536083,54,0,59,1,59,1),(2696386,34,1,3317,0,107,0),(2866148,9,1,10877,0,149,0),(3034151,19,0,5566,0,1,0)],
  [(346747,19,1,167,0,1,0),(369524,19,1,31064444,0,92,0),(379412,4,0,167,0,1,0),(500348,19,0,46,0,11,0),(830525,14,0,573,0,1,0),(985927,29,1,1199,0,11,0),(1027840,44,1,31,0,1,0),(1375866,29,1,242,0,11,0),(1634898,19,1,16468,0,92,0),(1720488,14,0,56307,0,1,0),(1968695,19,1,278,0,139,0),(2063495,54,1,4307,0,59,0),(2269110,4,0,179,0,1,0),(2552052,39,0,1208,0,1,0),(2672359,19,1,5612,0,2806,0),(2782444,59,1,2883,0,31,1),(2960006,74,0,1,1,5,1),(3463317,74,0,12505,0,1,0)],
  [(697909,89,1,23973,0,1,0),(1108045,19,0,46,0,11,0),(1164760,59,1,519,0,1,1),(1198402,34,0,287,0,53,0),(1488853,39,1,382,0,1,0),(2126457,29,1,822,0,1,0),(2348351,34,0,917,0,1,0),(2445101,29,1,242,0,1,0),(2733626,74,0,201,0,1,1),(3302086,4,0,139,0,1,0),(3382328,19,0,46,0,11,0)],
  [(28892,19,0,9313,0,92,0),(326523,19,1,2116,0,1058,0),(384264,59,0,222,1,444,1),(459424,29,0,597,0,2,1),(676718,44,1,81,0,27,0),(736442,4,0,199,0,1,0),(929770,29,1,22,0,1,0),(1094523,74,0,15,1,75,1),(1370207,9,0,278,0,1,0),(2031151,54,0,397,0,197,0),(2317868,54,1,131,0,131,1),(2879971,29,1,22,0,1,0),(3107239,54,1,139,0,139,0)],
  [(280671,9,1,131,0,131,0),(570964,19,0,398,0,1,0),(836070,34,1,4543,0,11,0),(1631602,19,0,3818,0,1,0),(1668397,74,0,3,1,15,1),(1786231,19,0,151,0,1,0),(1874668,14,1,1734693,0,471,0),(2246116,49,1,7585,0,1,0),(2372199,24,0,191,0,1,0),(2449485,39,0,584,0,1,0),(2720535,29,0,222,1,222,1),(2918213,14,0,489,0,1,0),(2930418,64,1,66859,0,1,0)],
  [(78783,79,1,484,0,1,0),(257519,14,0,489,0,1,0),(259222,44,0,111,0,1,1),(1451052,19,0,46,0,11,0),(1934545,29,1,20294,0,1,1),(2244789,54,1,149,0,149,0)],
  [(246829,64,1,923,0,1,0),(331795,54,0,1,1,61,1),(539758,29,1,597,0,1,0),(789480,64,0,1,0,559,1),(1279236,49,0,1910,0,1,0),(1302866,14,1,137,0,1,0),(1347576,74,1,95,0,95,0),(1545771,29,0,11,1,11,1),(1565157,34,0,67319,0,1,0),(2510233,29,1,249,0,1,0),(2700515,34,0,371,0,37,0),(2769210,24,0,671,0,1,0),(3271707,19,1,2116,0,1058,1)],
  [(111839,44,1,81,0,27,0),(413944,64,0,1,1,1027,1),(595503,29,0,362,1,362,1),(656989,19,1,3013,0,1,0),(1010335,59,1,444,0,1,0),(1417157,69,0,1379,0,1,0),(1443966,64,1,107,0,1,0),(1895337,14,0,181,0,1,0),(2275294,29,0,66,0,1,1),(2873071,9,1,346,0,346,0),(2993996,19,1,9476,0,92,1),(3303041,19,0,3818,0,1,0),(3470296,9,1,382,0,382,0),(3583904,29,1,186,0,62,0),(3621034,29,0,1507,0,1,0)],
  [(685011,59,1,556,0,278,1),(733596,54,1,1507,0,1507,0),(948386,29,1,137,0,1,0),(1258373,14,0,181,0,1,0),(1328703,19,1,107,0,107,0),(1395473,49,1,415,0,415,0),(1855509,19,0,5566,0,1,0),(2007155,19,1,11,0,1,0),(2133061,19,1,11,0,1,0),(2580408,14,0,573,0,1,0),(2652347,29,1,79,0,1,0),(2928250,19,1,9476,0,92,1),(3095204,39,0,584,0,1,0),(3432984,29,1,166,0,1,0),(3604383,24,0,167,0,1,0)],
  [(439822,49,1,565,0,565,0),(468718,74,0,15,0,19,1),(759178,69,0,149,1,149,1),(859912,74,1,19,0,1,0),(1172393,19,1,2116,0,1058,1),(1601664,19,0,3818,0,1,0),(1830485,19,1,877507,0,1,0),(1944833,69,1,262,0,1,1),(2039265,89,0,33,0,2,1),(2230712,44,0,3,1,1773,1),(2257728,74,0,3,1,57,1),(2309249,14,1,137,0,1,0),(2958601,34,0,917,0,1,0),(3196363,4,0,199,0,1,0),(3262036,44,1,31,0,1,0),(3448590,49,1,12625,0,505,0),(3610255,19,1,2116,0,1058,1)],
  [(114455,74,0,141,0,19,1),(128847,54,1,139,0,139,1),(198937,24,0,695,0,1,0),(275220,34,0,287,0,53,0),(382107,54,0,11,0,61,1),(1212738,19,1,334,0,1,0),(1217898,39,0,101,0,16,0),(1320979,49,0,1910,0,1,0),(1330124,59,0,12,1,372,1),(1522561,29,1,1298,0,11,0),(1782488,39,1,2649028,0,1,0),(2438679,19,1,3013,0,1,0),(3085325,14,1,179,0,1,0),(3139536,9,1,131,0,131,0),(3253562,19,1,2116,0,1058,1),(3261345,64,0,1,0,559,1)],
  [(578471,4,0,139,0,1,0),(726304,29,0,1,0,894,1),(737987,4,0,151,0,1,0),(977060,29,0,62,1,62,1),(1315862,19,1,5612,0,2806,1),(1360324,74,1,53,0,1,0),(1368505,19,1,5612,0,2806,1),(1575899,9,0,197,0,1,0),(2011324,29,0,1,0,111,1),(2099023,29,1,22,0,1,0),(2282742,4,0,179,0,1,0),(2933494,29,1,22,0,1,0),(3069526,54,1,139,0,139,1),(3471080,14,0,573,0,1,0)],
  [(123939,74,0,3,0,95,1),(332011,14,0,139,0,1,0),(402723,14,0,181,0,1,0),(946251,29,1,121,0,11,0),(1877932,34,1,9779,0,11,0),(2248865,14,1,13659,0,471,0),(2588221,29,1,121,0,11,0),(2891473,14,0,181,0,1,0),(3016488,54,1,121,0,121,0),(3281573,29,0,173,0,1,0),(3522899,79,0,176,0,1,1),(3561834,74,0,3477,0,1,0)],
  [(62289,19,1,15458,0,1,0),(137496,74,0,3,1,57,1),(369145,74,0,95,0,3,1),(402189,69,0,9583,0,2,1),(471961,19,0,5566,0,1,0),(638834,44,1,183,0,1,0),(642516,19,1,11,0,1,0),(998149,19,1,13708,0,46,1),(1010783,19,1,163,0,1,0),(1026716,59,1,31,0,1,0),(1786800,44,1,999,0,1,0),(1971275,64,0,13,1,559,1),(2035544,134,0,11523,0,1,0),(2221415,29,0,111,0,1,1),(2419721,49,1,415,0,415,0),(2447724,79,0,47,0,32,0),(2967827,29,1,139,0,1,1),(3094430,19,1,13708,0,46,1)]
]
private def certChunk5 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(1211997,29,1,22,0,1,0),(1566189,34,0,407,0,1,0),(1640651,9,1,2869,0,1,0),(1933517,24,1,55,0,1,0),(2024105,9,0,197,0,1,0),(2179110,24,1,31,0,1,0),(2713200,19,1,32,0,32,0),(3105288,4,0,163,0,1,0),(3214761,19,0,11,0,8,0),(3373974,9,1,3173,0,167,0),(3418337,9,0,278,0,1,0)],
  [(495204,19,0,11,0,8,0),(964221,24,1,775,0,1,0),(1101739,49,0,635,0,2,0),(1201198,19,1,32,0,32,0),(1291627,39,0,2222,0,1,0),(1306817,19,0,11,0,8,0),(1517787,14,1,3799,0,131,0),(1830857,14,0,139,0,1,0),(1859185,24,1,55,0,1,0),(1939590,14,0,489,0,1,0),(2078041,14,1,5017,0,173,0),(2272695,59,0,1,0,8,1),(2290762,4,0,179,0,1,0),(2326402,19,1,64,0,16,0),(2391977,9,0,314,0,1,0),(3409345,54,0,737,0,1,1),(3617025,44,1,519,0,1,0)],
  [(338645,19,1,128,0,8,0),(677466,14,1,26989,0,1,0),(719863,9,0,197,0,1,0),(725583,24,1,319,0,1,0),(1425780,29,0,3,0,11,1),(1489217,19,1,32,0,32,0),(1598373,19,0,512,0,1,0),(2381675,9,0,386,0,1,0),(2463944,44,1,8201,0,59,1),(2501343,19,0,11,0,8,0),(2832969,19,1,32,0,32,0),(2944641,19,1,32,0,32,0)],
  [(298007,24,1,55,0,1,0),(687756,19,0,1576,0,1,0),(1007593,24,0,167,0,1,0),(1090224,19,0,46112,0,1,0),(1744569,19,1,131,0,1,0),(1880275,14,0,573,0,1,0),(2256356,19,1,737,0,1,1),(2328011,9,0,278,0,1,0),(2334477,34,1,10619,0,259,0),(2827666,24,1,55,0,1,0),(3091072,19,1,64,0,16,0),(3165608,19,0,15104,0,1,0),(3192938,24,1,199,0,1,0),(3574518,9,1,2869,0,1,0)],
  [(945756,24,1,55,0,1,0),(1216288,19,1,167,0,1,1),(1344944,29,1,186,0,62,0),(1448825,29,0,11222,0,1,0),(1612815,19,0,11,0,8,0),(1732043,19,0,8768,0,1,1),(1815248,19,0,11,0,8,0),(2044081,19,0,11,0,8,0),(2179337,19,0,11,0,8,0),(3228471,19,1,167,0,1,1),(3244192,9,1,7258,0,382,0)],
  [(154785,14,0,139,0,1,0),(559989,24,1,55,0,1,0),(1025474,19,0,664,0,1,0),(1221769,19,0,664,0,1,0),(1249333,54,1,517,0,517,1),(1421289,24,1,55,0,1,0),(1717577,29,1,242,0,11,1),(1857266,19,1,32,0,32,0),(2014363,54,1,67,0,67,0),(2078319,9,0,278,0,1,0),(2160665,19,0,664,0,1,0),(2666211,4,0,179,0,1,0),(2704270,19,1,128,0,8,0),(2997970,19,1,32,0,32,0),(3528581,24,1,55,0,1,0)],
  [(18108,99,0,4,1,40,1),(415603,19,0,11,0,8,0),(993211,34,1,1727,0,1,0),(1741153,19,1,64,0,16,0),(1916960,19,0,11,0,8,0),(1995564,59,1,12576,0,1572,0),(2030200,49,1,2525,0,2525,0),(2623911,24,1,55,0,1,0),(2698642,9,0,179,0,1,0),(3029085,19,1,1952,0,8,0),(3348107,14,1,597,0,597,0),(3500585,19,0,512,0,1,0)],
  [(120490,19,1,64,0,16,0),(351284,24,1,655,0,1,0),(680159,24,1,55,0,1,0),(725696,4,0,131,0,1,0),(739430,19,0,139,0,32,0),(967905,19,0,11,0,8,0),(1236333,29,1,22,0,11,0),(1759449,29,1,22,0,11,0),(1782411,19,0,11,0,8,0),(1832915,24,1,55,0,1,0),(1985873,14,1,137,0,1,0),(2047071,9,1,53789,0,149,0),(2325394,19,1,128,0,8,0),(2469859,24,1,55,0,1,0),(2508289,24,1,895,0,1,0),(2569407,14,1,597,0,597,0),(2619256,44,1,603,0,1,0),(2636377,24,1,64735,0,1,0),(3036986,19,1,167,0,1,1),(3063939,29,1,22,0,11,0),(3298500,24,1,55,0,1,0),(3442949,19,0,11,0,8,0),(3587550,19,1,32,0,32,0)],
  [(414637,59,0,8,0,1,1),(918317,19,0,11,0,8,0),(933288,14,1,193,0,1,0),(1467512,14,1,193,0,1,0),(1890404,29,1,22,0,1,0),(1958615,29,1,22,0,1,0),(1969247,39,1,2332,0,1,0),(2022349,14,1,151,0,1,0),(2399146,9,1,382,0,382,0),(2457674,24,1,103,0,1,0),(2658135,24,1,93775,0,1,0),(2700107,69,1,193,0,1,1),(3059015,14,1,597,0,597,0),(3131484,19,0,11,0,8,0),(3561769,19,0,512,0,1,0),(3596622,24,1,55,0,1,0)],
  [(240899,19,0,11,0,8,0),(909323,44,1,81,0,27,0),(1043814,4,0,151,0,1,0),(1539656,24,0,16895,0,1,0),(1578777,24,1,55,0,1,0),(2116963,24,1,55,0,1,0),(2369355,19,0,11,0,8,0),(2614875,19,0,11,0,8,0),(2660440,24,1,55,0,1,0),(2821434,64,0,40703,0,1,0),(2968561,19,0,664,0,1,0),(3104516,14,0,167,0,1,0),(3143255,9,0,314,0,1,0),(3152720,19,0,11,0,8,0),(3185797,19,0,11,0,8,0),(3303184,14,0,447,0,1,0),(3382120,44,0,579,0,1,1),(3619428,19,0,11,0,8,0)],
  [(236930,19,1,64,0,32,0),(430167,24,1,11455,0,1,0),(504562,19,1,64,0,32,0),(558264,19,0,163,0,8,0),(690306,19,1,64,0,32,0),(740919,99,0,421640,0,1,0),(1241869,19,0,11,0,8,0),(1305647,14,1,137,0,1,0),(1501266,19,1,64,0,32,0),(3474581,24,0,815,0,1,0),(3635263,24,1,5662975,0,1,0)],
  [(85285,14,1,173,0,173,0),(273910,9,0,179,0,1,0),(371488,19,0,1576,0,1,0),(446093,19,0,15104,0,1,0),(670601,59,0,1,0,8,1),(697374,19,0,11,0,8,0),(1272178,24,1,895,0,1,0),(1274407,19,0,163,0,8,0),(1319966,19,0,664,0,1,0),(1327211,54,0,1133,0,1,0),(1348066,9,1,382,0,382,0),(1475905,29,0,11,1,11,1),(1820946,19,0,163,0,8,0),(2156293,19,0,11,0,8,0),(2195209,14,1,131,0,131,0),(2300473,24,1,1639,0,1,0),(2382828,59,0,3,1,96,1),(2740975,54,0,1,0,71,1),(2874307,19,0,664,0,1,0),(3010068,4,0,167,0,1,0)],
  [(583803,79,0,4,1,596,1),(608085,14,1,173,0,173,0),(610623,24,1,1375,0,1,0),(670679,54,1,1903,0,1903,0),(864170,14,0,489,0,1,0),(1043392,19,1,64,0,32,0),(1076074,19,0,11,0,8,0),(1252000,19,1,64,0,32,0),(1341205,44,1,603,0,1,0),(2173950,19,1,2384,0,8,0),(2588190,24,1,31,0,1,0),(2895198,59,0,1158,0,1,1),(2996090,9,1,131,0,131,0),(3053400,19,1,256,0,8,0),(3093915,29,1,186,0,62,0),(3202361,34,0,407,0,1,0)],
  [(121786,24,1,55,0,1,0),(377731,19,0,512,0,1,0),(553576,74,0,3,1,15,1),(725384,24,1,2575,0,1,0),(797153,24,0,6215,0,1,0),(837091,19,0,11,0,8,0),(881840,59,0,3,0,16,1),(1014293,24,1,55,0,1,0),(1408676,24,1,55,0,1,0),(1544749,24,1,2575,0,1,0),(1558400,24,1,535,0,1,0),(1961907,9,1,382,0,382,0),(2148543,29,1,79,0,1,0),(2287997,24,1,103,0,1,0),(2716557,29,0,111,0,11,1),(3258491,19,1,64,0,32,0),(3407438,54,0,1133,0,1,0),(3489201,99,1,208640,0,8,0)],
  [(337638,19,0,664,0,1,0),(700601,24,1,31,0,1,0),(973742,14,0,181,0,1,0),(1078356,54,0,121,1,121,1),(1499919,44,1,81,0,27,0),(1785366,19,1,64,0,32,0),(1887416,59,1,3048,0,508,1),(2584274,29,1,242,0,11,0),(3028008,14,0,139,0,1,0)],
  [(207812,24,1,55,0,1,0),(211855,19,1,6208,0,16,0),(521612,4,0,139,0,1,0),(545911,19,1,128,0,16,0),(834578,14,1,151,0,1,0),(884145,19,1,167,0,1,0),(921481,24,1,52855,0,1,0),(1264340,24,1,199,0,1,0),(1752922,14,1,131,0,131,0),(1878578,9,1,20002,0,274,0),(2370827,19,0,11,0,8,0),(3165385,24,1,31,0,1,0),(3397529,29,1,22,0,11,0)],
  [(36261,19,1,1474,0,1,0),(71263,19,1,11,0,1,0),(216084,24,0,815,0,1,0),(409018,19,1,11,0,1,0),(824398,54,0,1,0,89,1),(955059,89,1,317754,0,139,0),(1270566,19,0,664,0,1,0),(2212438,19,1,107,0,107,0),(2237147,24,1,31,0,1,0),(2878902,19,1,1192,0,149,1),(2901727,9,0,179,0,1,0),(2954604,19,0,1576,0,1,0),(3048411,64,1,167,0,1,0),(3086971,24,1,55,0,1,0),(3091443,19,1,107,0,107,0),(3292261,19,1,11,0,1,0),(3479462,24,1,55,0,1,0),(3635361,19,1,128,0,16,1)],
  [(383250,9,1,151,0,1,0),(464383,29,1,22,0,1,0),(695251,4,0,167,0,1,0),(1205703,4,0,163,0,1,0),(1568160,4,0,167,0,1,0),(1590908,19,1,422971,0,107,0),(1607410,64,0,63167,0,1,0),(1972432,29,0,62,1,62,1),(2091187,19,0,512,0,1,0),(2341857,19,1,11,0,1,0),(2463067,19,1,64,0,32,1),(2520214,24,0,671,0,1,0),(2767579,19,1,11,0,1,0),(3183389,19,1,107,0,107,0),(3187345,29,1,22,0,1,0),(3339149,64,0,1,0,43,1),(3465727,19,0,398,0,1,0)],
  [(228186,59,0,8,1,48,1),(539098,24,0,671,0,1,0),(759797,54,1,139,0,139,0),(894665,19,0,512,0,1,0),(983000,19,1,11,0,1,0),(1185971,54,0,15468893,0,1,0),(1330339,19,0,139,0,16,1),(2752329,19,0,512,0,1,0),(3339294,24,1,775,0,1,0)],
  [(59056,9,1,346,0,346,0),(1523664,19,0,3058,0,1,0),(1892658,24,1,21895,0,1,0),(2451864,29,0,98106,0,1,0),(2666776,24,1,319,0,1,0),(3140036,19,1,128,0,16,1),(3140466,19,1,11,0,1,0)]
]
private def certChunk6 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(606184,24,1,1375,0,1,0),(1241987,29,0,1826,0,1,0),(2007785,24,0,815,0,1,0),(2260184,29,0,3,0,274,1),(2325718,29,0,1826,0,1,0),(2657764,19,1,107,0,107,0),(2729927,19,1,7552,0,8,1),(2807984,24,1,1975,0,1,0),(2886666,49,1,565,0,565,0),(3470378,29,0,11,1,11,1),(3534835,24,0,671,0,1,0),(3636680,69,0,707,0,1,1)],
  [(398426,19,1,3776,0,16,1),(690137,39,0,1793,0,1,0),(987483,14,0,30967,0,1,0),(1458973,24,1,55,0,1,0),(1545480,19,1,334,0,1,0),(1810255,19,1,11,0,1,0),(2061263,19,0,193,0,8,1),(2585975,19,0,398,0,1,0),(2743157,24,1,55,0,1,0),(2855187,34,1,4543,0,11,0)],
  [(61932,24,1,55,0,1,0),(1822368,19,1,1192,0,149,1),(2109230,24,1,55,0,1,0),(2339180,34,0,781,0,1,0),(2396557,19,0,512,0,1,0),(2768676,9,1,131,0,131,0),(2983777,9,1,382,0,382,0),(3086489,19,1,11,0,1,0),(3365989,19,1,64,0,32,1)],
  [(330661,4,0,151,0,1,0),(442505,74,0,141,0,95,1),(657676,14,0,167,0,1,0),(896412,34,1,803,0,11,0),(1180316,9,1,151,0,1,0),(1274297,19,1,11,0,1,0),(1758967,24,1,775,0,1,0),(1859770,59,1,3048,0,8,0),(1902001,19,1,11,0,1,0),(2197132,9,1,131,0,131,0),(2472310,24,0,1727,0,1,0),(2635201,9,1,151,0,1,0),(2702711,59,0,1,1,32,1),(2712487,49,0,635,0,2,0),(2907465,19,1,107,0,107,0),(3256184,19,1,256,0,8,1),(3370738,14,0,139,0,1,0),(3387737,59,1,31,0,1,0),(3438418,24,1,55,0,1,0)],
  [(128135,19,0,2944,0,1,0),(657101,19,0,664,0,1,0),(836298,19,0,664,0,1,0),(905155,19,1,736,0,16,0),(956784,59,0,1121766,0,1,0),(1039616,19,0,11,0,8,0),(1146504,14,0,167,0,1,0),(2657145,14,1,173,0,173,0),(3187070,59,0,111,1,222,1),(3193914,24,1,55,0,1,0),(3249900,34,0,1393,0,1,0),(3331302,29,1,131,0,131,0)],
  [(193843,19,0,11,0,8,0),(415700,14,1,5191,0,1,0),(1005110,59,0,2,1,48,1),(1023462,54,0,1903,1,1903,1),(1297479,19,1,21712,0,16,0),(1541046,19,0,11,0,8,0),(2019105,19,1,127328,0,8,0)],
  [(107582,19,1,368,0,184,0),(345306,14,0,139,0,1,0),(1128959,19,1,11224,0,92,0),(1877394,19,1,368,0,184,0),(1946435,24,1,275935,0,1,0),(1965913,9,1,149,0,149,0),(2227631,29,0,3,0,11,1),(3040028,19,0,44896,0,1,0),(3250796,19,1,736,0,16,0),(3534854,19,0,664,0,1,0),(3608762,19,1,368,0,184,0)],
  [(934938,29,0,11,1,11,1),(943832,24,0,191,0,1,0),(994792,29,1,10138,0,1,0),(1221855,19,1,736,0,16,0),(1763847,19,1,736,0,16,0),(1771856,19,0,11,0,8,0),(2566554,24,1,55,0,1,0),(3032577,19,0,398,0,1,0),(3559553,19,1,368,0,184,0)],
  [(88332,19,1,368,0,184,0),(579119,74,0,1175,0,3,1),(816771,29,1,186,0,62,0),(962006,19,0,2944,0,1,0),(1117623,4,0,163,0,1,0),(1796311,59,0,16,0,3,1),(2234580,19,0,184,0,139,0),(2308118,19,0,2944,0,1,0),(2481494,19,0,2944,0,1,0),(2485055,19,0,11,0,8,0),(2653086,19,1,1472,0,8,0),(3032260,19,1,368,0,184,0),(3499770,19,0,16928,0,1,0)],
  [(154753,19,0,2944,0,1,0),(418816,4,0,139,0,1,0),(604157,19,0,11,0,8,0),(651196,24,1,55,0,1,0),(1244556,14,1,179,0,1,0),(1313044,19,1,11224,0,92,0),(1708568,14,0,573,0,1,0),(1730604,24,1,55,0,1,0),(1735945,19,1,1472,0,8,0),(1762445,19,1,736,0,16,0),(1799987,19,0,1576,0,1,0),(2146371,19,1,368,0,184,0),(2266010,54,0,103,0,59,0),(2600733,19,1,736,0,16,0),(2639895,9,1,167,0,167,0),(2855097,19,1,1472,0,8,0),(3055362,29,1,166,0,1,0),(3436165,14,1,151,0,1,0),(3623457,19,0,2944,0,1,0)],
  [(75137,19,1,737,0,1,0),(280794,19,1,368,0,184,0),(540187,4,0,163,0,1,0),(700980,4,0,179,0,1,0),(793803,24,1,55,0,1,0),(923919,19,0,11,0,8,0),(1097942,19,1,368,0,184,0),(1162012,19,0,512,0,1,0),(1623927,59,1,93,0,93,0),(1871908,19,0,142784,0,1,0),(2244406,19,1,262,0,1,0),(2896954,19,1,368,0,184,0),(2936665,9,0,314,0,1,0),(2936732,19,0,512,0,1,0),(3375762,19,0,65872,0,1,0),(3502902,19,0,11,0,8,0),(3638234,19,1,368,0,184,0)],
  [(659340,74,0,1005,0,31,0),(1256989,19,0,86848,0,1,0),(1509429,14,0,181,0,1,0),(1780471,9,0,278,0,1,0),(2206674,19,0,664,0,1,0),(2211757,19,0,100832,0,1,0),(2427500,54,1,979,0,1,0),(2569990,29,1,22,0,11,0),(2586474,29,0,167,1,10354,1),(2742134,19,0,11,0,8,0),(2801665,19,1,736,0,16,0),(2892375,19,1,368,0,184,0),(3007226,24,1,55,0,1,0)],
  [(7136,19,1,10856,0,184,1),(33710,59,1,64,0,1,0),(116299,19,0,968,0,1,0),(196528,14,1,151,0,1,0),(229135,14,0,139,0,1,0),(343285,19,1,368,0,184,1),(1718623,19,0,2944,0,1,0),(2255667,19,1,11,0,1,0),(3073839,19,0,2944,0,1,0),(3208606,44,1,183,0,61,0)],
  [(348528,59,1,64,0,2,0),(508412,19,1,11,0,1,0),(1084954,14,1,179,0,1,0),(1095405,19,1,11,0,1,0),(1579414,14,1,193,0,1,0),(1592003,19,1,50416,0,8,1),(1725002,19,1,17848,0,184,1),(1841582,9,0,278,0,1,0),(2033033,19,1,1472,0,8,1),(2867921,19,0,2944,0,1,0),(3003543,19,1,368,0,184,1),(3186816,9,1,131,0,131,0),(3484099,19,0,27416,0,1,0)],
  [(848493,19,1,368,0,184,1),(899848,29,1,962797,0,1,0),(1020656,19,1,4232,0,92,1),(1348252,49,1,7585,0,1,0),(2024455,19,0,2944,0,1,0),(2040322,9,1,131,0,131,0),(2057482,19,1,11,0,1,0),(2679926,14,1,3799,0,131,0)],
  [(59699,29,0,158,1,158,1),(313031,24,0,6215,0,1,0),(326030,4,0,191,0,1,0),(419995,24,1,319,0,1,0),(458781,24,1,84535,0,1,0),(491072,19,0,398,0,1,0),(530581,19,1,11224,0,92,1),(534393,59,1,96,0,1,0),(571212,19,1,368,0,184,1),(723318,4,0,167,0,1,0),(1047265,19,1,10856,0,184,1),(1676817,54,0,103,0,59,0),(1861267,19,1,11,0,1,0),(1939764,19,0,193,0,8,1),(2187394,4,0,139,0,1,0),(2239282,19,0,2944,0,1,0),(2261332,19,1,368,0,184,1),(2360285,4,0,199,0,1,0),(2403500,19,1,368,0,184,1),(2440049,19,1,163,0,1,0),(2684065,4,0,167,0,1,0),(2768215,19,1,4232,0,92,1),(2828726,19,1,736,0,16,1),(3486968,19,1,11,0,1,0),(3557245,19,0,151,0,1,0)],
  [(589818,19,1,11224,0,92,1),(621608,14,1,151,0,1,0),(1185402,19,1,10856,0,184,1),(1266765,14,0,167,0,1,0),(1283041,19,1,736,0,16,1),(1351348,24,1,55,0,1,0),(2401727,19,1,368,0,184,1),(2522224,19,1,10856,0,184,1),(2542337,19,1,11,0,1,0),(3303052,14,1,131,0,131,0),(3311566,4,0,151,0,1,0),(3477387,19,1,368,0,184,1)],
  [(93839,19,1,11,0,1,0),(329226,19,1,368,0,184,1),(384017,29,0,173,0,1,0),(534345,19,0,968,0,1,0),(722146,19,1,368,0,184,1),(797119,14,0,181,0,1,0),(1220344,19,0,16928,0,1,0),(1366198,19,1,11,0,1,0),(1383595,4,0,139,0,1,0),(2125924,19,1,11,0,1,0),(2126023,19,1,11,0,1,0),(3064967,19,1,249688,0,8,1),(3079836,19,1,736,0,16,1),(3503078,19,1,368,0,184,1)],
  [(114609,19,1,22448,0,8,1),(491183,19,1,736,0,16,1),(972039,19,1,736,0,16,1),(1021823,19,1,736,0,16,1),(1781934,24,1,535,0,1,0),(1931172,4,0,199,0,1,0),(2245011,14,0,489,0,1,0),(2551902,19,1,11,0,1,0),(2573273,19,0,368,0,107,0),(2902052,74,1,57,0,3,0),(3100797,19,0,97336,0,1,0)],
  [(251397,19,1,163,0,1,0),(707821,19,1,11,0,1,0),(835717,24,1,199,0,1,0),(1590217,69,0,7,1,658,1),(1679850,19,1,736,0,16,1),(1715311,19,1,1474,0,1,0),(1731105,4,0,167,0,1,0),(1809107,49,1,2525,0,2525,0),(1905556,9,1,346,0,346,0),(1929174,19,0,2944,0,1,0),(1958318,9,0,179,0,1,0),(2636696,19,1,368,0,184,1),(3042132,19,1,368,0,184,1),(3117625,64,0,13,1,871,1)]
]
private def certChunk7 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(19513,9,1,274,0,274,0),(54581,24,1,31,0,1,0),(509392,19,0,11,0,8,0),(671780,59,0,12,1,24,1),(931571,24,1,31,0,1,0),(1385001,44,1,81,0,27,0),(1499897,29,0,2,0,83,1),(1793764,9,0,197,0,1,0),(1997943,49,0,15875,0,1,0),(3028277,29,1,1331,0,1,0),(3201137,59,0,33216,0,1,0),(3226635,64,1,179,0,1,1)],
  [(381523,24,0,191,0,1,0),(1087253,19,1,64,0,32,0),(1099478,29,0,219,1,219,1),(2882172,19,0,11,0,8,0),(3346559,19,1,737,0,1,0)],
  [(108493,89,1,3431,0,1,0),(476940,24,1,7663,0,1,0),(791759,19,0,11,0,8,0),(861623,24,1,55,0,1,0),(1038269,19,0,11,0,8,0),(1168122,59,0,8,0,1,1),(1225785,59,0,3,0,386,1),(1668260,24,1,20935,0,1,0),(1670823,9,1,382,0,382,0),(2006220,29,0,11,1,11,1),(2089941,29,0,11,1,11,1),(2213482,29,0,1826,0,1,0),(2438272,14,1,193,0,1,0),(2837109,24,1,535,0,1,0),(3104658,29,0,11,1,11,1),(3278453,14,0,447,0,1,0)],
  [(266353,29,0,66,0,1,1),(667083,19,1,128,0,16,0),(692947,19,1,64,0,32,0),(753647,19,0,11,0,8,0),(764326,19,1,1192,0,149,0),(981843,19,1,64,0,32,0),(1034076,29,1,222,0,1,0),(1118396,19,0,11,0,8,0),(1137308,24,1,1375,0,1,0),(1552140,24,1,55,0,1,0),(2119342,9,1,346,0,346,0),(2934590,29,0,66,0,1,1),(3163648,19,0,11,0,8,0),(3597409,74,1,93,0,3,0)],
  [(18688,24,1,55,0,1,0),(308596,24,0,13439,0,1,0),(375388,34,1,1829,0,1,0),(420491,59,0,3,0,16,1),(850968,29,0,186,1,186,1),(985717,19,0,11,0,8,0),(1092486,19,0,512,0,1,0),(1289956,49,1,358,0,179,0),(1353853,54,1,61,0,1,0),(1754297,24,1,655,0,1,0),(2107286,19,1,128,0,16,0),(2466164,14,0,139,0,1,0),(2927740,9,1,131,0,131,0),(3378336,29,1,3441,0,111,0),(3500142,19,1,64,0,32,0)],
  [(1256197,9,0,278,0,1,0),(1322144,14,1,131,0,131,0),(1477412,24,1,55,0,1,0),(1556711,24,1,55,0,1,0),(1970867,59,0,93,0,8,1),(2305248,59,0,3,0,16,1),(2616589,34,1,803,0,11,0),(2645851,19,0,11,0,8,0),(2997940,59,0,3,1,96,1),(3123296,9,1,167,0,167,0),(3376613,74,0,3,1,15,1),(3444597,14,0,489,0,1,0),(3634441,14,1,151,0,1,0)],
  [(298933,14,0,181,0,1,0),(336445,19,0,163,0,8,0),(472425,4,0,151,0,1,0),(645759,29,1,66,0,1,0),(1096325,29,1,37,0,1,0),(1434412,9,1,131,0,131,0),(1455233,24,0,28055,0,1,0),(1470281,44,1,3753,0,27,0),(1473336,14,1,9727,0,1,0),(2850990,19,1,128,0,16,0),(2920499,24,1,199,0,1,0),(3009400,19,0,11,0,8,0),(3594774,19,0,664,0,1,0)],
  [(28875,59,0,4,1,8,1),(355475,44,0,111,0,1,1),(479601,19,0,11,0,8,0),(646702,14,1,173,0,173,0),(733622,59,0,3,0,16,1),(784722,14,1,137,0,1,0),(1025680,29,1,22,0,11,0),(1068016,4,0,179,0,1,0),(1243389,24,1,55,0,1,0),(1267361,19,1,64,0,32,0),(1486704,24,1,79,0,1,0),(1684354,19,0,11,0,8,0),(1760055,59,1,1112,0,139,0),(1767638,24,1,55,0,1,0),(1800088,24,1,55,0,1,0),(2225403,24,1,55,0,1,0),(2249655,19,0,151,0,1,0),(2343858,54,1,781,0,1,0),(2418959,24,1,55,0,1,0),(2440781,19,1,1952,0,16,0),(2446495,4,0,179,0,1,0),(2599117,19,1,3104,0,32,0),(3007290,59,0,1,0,8,1),(3330623,74,0,3,1,15,1),(3396526,9,1,149,0,149,0)],
  [(228357,9,1,346,0,346,0),(656506,29,1,121242,0,1,0),(661935,59,1,6816,0,1,0),(875692,14,1,131,0,131,0),(2077252,14,1,179,0,1,0),(2118048,19,0,11,0,8,0),(2142502,14,0,573,0,1,0),(2204144,19,1,3296,0,8,0),(2598402,14,0,447,0,1,0),(2629056,9,1,274,0,274,0),(2643260,4,0,179,0,1,0),(2806646,34,0,407,0,1,0),(3188930,34,0,6697,0,1,0)],
  [(294509,14,0,447,0,1,0),(608733,64,1,179,0,1,1),(949021,74,0,2629885,0,1,0),(1100911,9,1,149,0,149,0),(1284980,34,0,407,0,1,0),(1301936,4,0,191,0,1,0),(1463930,19,1,3982,0,1,0),(1547828,74,1,95,0,19,0),(2489109,24,1,151,0,1,0),(2810935,19,0,968,0,1,0),(3123030,9,1,167,0,167,0),(3145235,19,0,193,0,8,1),(3150605,34,0,791,0,59,0),(3151938,24,1,55,0,1,0),(3231903,19,1,334,0,1,0)],
  [(212387,49,1,415,0,415,0),(907016,34,1,2627,0,37,0),(920151,19,1,11,0,1,0),(979362,39,1,59428,0,1,0),(1101068,19,0,512,0,1,0),(1361906,19,1,524,0,1,0),(1381263,24,1,55,0,1,0),(1706475,14,1,13659,0,471,0),(1874774,64,1,167,0,1,0),(2311212,19,1,256,0,8,1),(2783367,24,1,55,0,1,0),(2930072,59,0,89,1,534,1),(3006147,19,1,11,0,1,0),(3060949,19,1,11,0,1,0),(3439559,24,0,4247,0,1,0)],
  [(672468,44,0,3,0,193,1),(937436,9,0,278,0,1,0),(938148,74,0,15,0,19,1),(1175025,24,1,4495,0,1,0),(1302671,19,1,3776,0,16,1),(1424232,24,1,319,0,1,0),(1518208,29,0,3,0,11,1),(1708424,74,1,7239,0,3,0),(2127975,19,1,163,0,1,0),(2210001,44,0,111,0,1,1),(2419510,29,0,219,1,219,1),(2736365,4,0,163,0,1,0),(2889098,24,1,28855,0,1,0),(2933820,29,0,3,0,11,1)],
  [(1056284,19,1,11,0,1,0),(2987692,29,0,11,1,11,1),(3558474,19,1,128,0,16,1),(3581192,44,0,11259,0,1,1)],
  [(127472,24,1,55,0,1,0),(223346,29,0,393,0,2,1),(241518,9,0,386,0,1,0),(346885,19,0,512,0,1,0),(648912,54,0,121,1,121,1),(968409,39,1,382,0,1,0),(2332125,19,1,64,0,32,1),(2622719,19,1,163,0,1,0),(2645174,24,1,55,0,1,0),(3424225,4,0,151,0,1,0),(3613578,4,0,131,0,1,0)],
  [(223558,74,1,2375,0,19,1),(362248,19,1,64,0,32,1),(898583,19,1,11,0,1,0),(1295961,24,1,55,0,1,0),(1857354,19,0,664,0,1,0),(1990702,44,0,2727,0,1,0),(2100232,4,0,167,0,1,0),(3378269,19,1,11,0,1,0)],
  [(140189,4,0,179,0,1,0),(357242,54,1,59,0,59,0),(533257,19,0,1576,0,1,0),(648698,9,1,274,0,274,0),(792843,19,1,11,0,1,0),(988895,74,0,15,0,19,1),(1050370,59,1,256,0,256,0),(1258001,64,1,71,0,1,0),(1291141,74,1,19,0,1,0),(1294751,19,1,11,0,1,0),(1300879,59,0,1,0,8,1),(1575642,59,0,96,0,1,1),(2978689,24,1,55,0,1,0),(3405107,19,1,64,0,32,1)],
  [(380209,59,0,16,0,3,1),(532340,19,1,11,0,1,0),(719684,24,1,55,0,1,0),(1108540,9,0,197,0,1,0),(1447626,34,1,1331,0,121,0),(2331290,19,1,1648,0,16,1),(3106340,14,0,489,0,1,0),(3175452,14,0,489,0,1,0),(3238891,74,1,475,0,19,0)],
  [(7223,34,0,11627,0,1,0),(542573,19,1,11,0,1,0),(642280,24,1,55,0,1,0),(997542,74,1,57,0,3,0),(1089877,19,1,524,0,1,0),(1266780,19,0,151,0,1,0),(1811666,24,0,695,0,1,0),(1912156,29,1,22,0,11,0),(2036824,19,1,11,0,1,0),(2111601,34,0,917,0,1,0),(2545245,19,1,976,0,488,1),(2546402,24,1,55,0,1,0),(2639185,19,0,139,0,16,1),(2723465,24,1,535,0,1,0),(2763091,19,1,256,0,8,1),(3457018,29,1,1298,0,11,0)],
  [(112389,9,1,2489,0,131,0),(404619,24,1,319,0,1,0),(592950,24,0,191,0,1,0),(869512,19,0,398,0,1,0),(941947,24,1,7975,0,1,0),(1645933,14,0,139,0,1,0),(1829566,19,1,55696,0,16,0),(1885215,74,0,1,1,15,1),(2515695,24,1,319,0,1,0),(2655601,19,0,11,0,8,0),(2680299,14,1,137,0,1,0),(2699692,14,0,139,0,1,0),(2906608,19,0,664,0,1,0)],
  [(901131,9,0,314,0,1,0),(1008861,19,0,193,0,16,0),(1152305,24,1,55,0,1,0),(1190437,19,1,944,0,944,0),(1396206,59,0,1,1,32,1),(1716993,29,0,11,1,649,1),(1759325,24,1,31,0,1,0),(1801422,29,1,14691,0,1,0),(2162633,24,1,55,0,1,0)]
]
private def certChunk8 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(344574,9,1,2831,0,149,0),(575848,24,1,151,0,1,0),(702943,19,1,139,0,139,0),(1035397,19,0,11,0,8,0),(1052060,24,0,167,0,1,0),(1301301,59,0,3,1,96,1),(1352888,29,0,219,0,2,1),(1988828,9,1,5206,0,274,0),(1992898,9,1,2869,0,1,0),(2158775,24,1,55,0,1,0),(2161653,29,1,222,0,1,0),(2241289,4,0,167,0,1,0),(2774363,59,1,2932,0,733,0),(3188958,19,1,64,0,16,0)],
  [(1041407,19,1,944,0,944,0),(1185638,19,0,11,0,8,0),(1565776,19,0,11,0,8,0),(1699704,4,0,151,0,1,0),(2006612,19,0,11,0,8,0),(2130647,29,0,173,0,1,0),(2396175,19,0,1576,0,1,0),(2483993,19,1,64,0,16,0),(2516779,34,0,917,0,1,0),(2650575,59,1,744,0,744,0),(3293640,24,1,31,0,1,0),(3310430,14,1,179,0,1,0)],
  [(340642,4,0,191,0,1,0),(361670,19,1,944,0,944,0),(1479839,9,0,179,0,1,0),(1482794,24,1,27295,0,1,0),(1792140,19,0,24832,0,1,0),(1942023,19,0,11,0,8,0),(1975330,14,0,181,0,1,0),(2280835,59,0,96,0,1,1),(2434140,19,1,128,0,8,0),(2676694,24,1,775,0,1,0)],
  [(2513,19,0,46112,0,1,0),(12463,19,1,944,0,944,0),(18155,19,0,11,0,8,0),(28001,19,1,64,0,16,0),(80806,9,0,278,0,1,0),(258649,19,0,256,0,1,1),(427600,24,1,55,0,1,0),(612098,34,1,583,0,53,0),(621517,19,1,3104,0,16,0),(627861,19,1,32,0,32,0),(866984,24,1,55,0,1,0),(1050456,29,1,66,0,1,0),(1265107,24,1,55,0,1,0),(1416170,24,1,55,0,1,0),(2152111,19,0,11,0,8,0),(2343547,24,0,6215,0,1,0),(2466640,29,1,66,0,1,0),(2677199,4,0,167,0,1,0),(2906732,19,0,163,0,8,0),(3278715,29,1,66,0,1,0),(3599912,24,1,55,0,1,0)],
  [(974944,19,1,32,0,32,0),(1040719,34,0,497,0,149,0),(1164559,24,1,55,0,1,0),(1676700,19,1,64,0,16,0),(2106145,19,0,11,0,8,0),(2148616,19,0,11,0,8,0),(2759540,19,1,128,0,8,0),(2986624,4,0,191,0,1,0),(3109637,29,1,22,0,11,0)],
  [(102586,19,0,1576,0,1,0),(653702,19,0,11,0,8,0),(767561,34,1,4543,0,11,0),(848042,24,1,55,0,1,0),(1427599,19,1,64,0,16,0),(2833410,24,1,55,0,1,0),(2901671,19,0,256,0,1,1),(3021370,14,0,167,0,1,0),(3251218,59,1,786,0,393,0),(3314372,24,1,5983,0,1,0),(3351419,19,0,11,0,8,0),(3582285,49,0,25625,0,2,0)],
  [(142236,14,1,4379,0,1,0),(266562,74,0,1,1,15,1),(566345,19,1,32,0,32,0),(797374,59,0,8,0,1,1),(1491180,69,1,115486,0,115486,0),(1794282,19,1,131,0,1,0),(2441475,24,1,55,0,1,0),(2554140,14,0,111747,0,1,0),(2570853,19,0,664,0,1,0),(2583903,14,1,3973,0,1,0),(2632083,19,1,1648,0,8,0),(2872425,14,1,3973,0,1,0),(2902397,19,0,256,0,1,1),(3300219,34,0,37,0,31,0),(3303444,34,1,61537,0,59,0)],
  [(246195,29,0,11,1,11,1),(590840,24,1,8215,0,1,0),(794751,14,1,151,0,1,0),(1011315,34,1,1099,0,157,0),(1624990,29,0,11,1,11,1),(1666860,49,1,415,0,415,1),(1756214,19,0,11,0,8,0),(2836417,14,1,131,0,131,0),(2924027,34,1,4543,0,11,0),(3226826,19,0,11,0,8,0),(3490007,29,0,11,1,11,1),(3613025,19,0,11,0,8,0)],
  [(88957,19,1,256,0,8,0),(285628,59,0,393,0,1,1),(347315,19,0,11,0,8,0),(350295,59,1,8,0,8,0),(449899,24,1,31,0,1,0),(577710,19,0,11,0,8,0),(673719,4,0,151,0,1,0),(685510,19,0,11,0,8,0),(1019921,19,0,11,0,8,0),(1053345,24,1,31,0,1,0),(1091966,24,0,191,0,1,0),(1251166,24,1,55,0,1,0),(1363919,29,0,66,0,1,1),(1576934,29,0,66,0,1,1),(1811182,34,1,803,0,11,0),(2331680,29,1,222,0,1,0),(2333503,29,0,66,0,1,1),(2806003,54,0,71,0,1,1),(3073257,39,0,356,0,151,0),(3635050,19,0,11,0,8,0)],
  [(881415,24,0,167,0,1,0),(1137020,39,1,118162,0,1,0),(1550658,64,0,1,0,43,1),(1701529,44,0,3,0,61,1),(1985216,19,1,64,0,32,0),(2159868,24,1,55,0,1,0),(2204913,24,1,55,0,1,0),(2308877,14,1,179,0,1,0),(2315463,24,1,55,0,1,0),(3027493,24,1,14575,0,1,0)],
  [(690192,4,0,139,0,1,0),(838403,19,1,128,0,16,0),(924131,19,1,128,0,16,0),(1248609,24,1,55,0,1,0),(1442949,74,0,1,1,15,1),(1448916,19,0,11,0,8,0),(1488977,74,0,1,1,15,1),(1631588,4,0,179,0,1,0),(1658956,84,1,8041,0,187,0),(1676440,19,0,14344,0,1,0),(2409580,9,0,386,0,1,0),(2687339,19,1,64,0,32,0),(3029133,54,1,59,0,59,0),(3072984,59,0,2,1,16,1),(3324834,14,0,62061,0,1,0),(3625088,24,1,535,0,1,0)],
  [(223876,29,1,22,0,11,0),(256381,29,1,22,0,11,0),(1013669,29,0,73,1,73,1),(1034554,29,0,869,0,1,0),(1886026,24,0,695,0,1,0),(2167261,19,1,976,0,488,0),(2340422,49,1,905,0,905,1),(2368814,44,0,61,0,27,0),(2453954,49,1,158,0,1,0),(2911049,19,0,11,0,8,0),(3215343,29,1,6882,0,6882,1),(3342384,24,1,55,0,1,0),(3485282,19,1,737,0,1,0),(3510679,64,1,2077,0,67,0)],
  [(410253,14,1,137,0,1,0),(557785,24,0,1991,0,1,0),(651634,19,0,11,0,8,0),(849766,19,0,968,0,1,0),(1197367,14,0,181,0,1,0),(1314242,59,1,632,0,1,0),(1349716,4,0,167,0,1,0),(1476533,19,1,64,0,32,0),(1518800,9,0,278,0,1,0),(1845344,54,0,1,1,61,1),(2042433,24,1,55,0,1,0),(2768572,9,0,179,0,1,0),(3597580,19,0,151,0,1,0)],
  [(107063,19,0,11,0,8,0),(715374,9,1,131,0,131,0),(966419,19,1,128,0,16,0),(1334617,14,1,4379,0,1,0),(1668035,19,1,256,0,8,0),(2504634,14,1,3799,0,131,0),(2601311,59,0,4,1,8,1),(2630164,14,0,489,0,1,0),(3363095,19,0,664,0,1,0),(3427513,59,0,111,1,222,1),(3586839,24,1,55,0,1,0)],
  [(137237,19,0,664,0,1,0),(274178,19,0,11,0,8,0),(1038926,19,1,256,0,8,0),(1154022,19,1,64,0,32,0),(1294394,24,0,22487,0,1,0),(1358029,29,0,83,0,62,0),(1592020,29,0,111,0,1,1),(1788576,29,0,869,0,1,0),(1840133,29,0,3,0,11,1),(1964334,14,0,167,0,1,0),(2574906,19,1,3104,0,32,0),(2799905,29,0,1826,0,1,0),(3021973,4,0,179,0,1,0),(3304280,24,1,4495,0,1,0)],
  [(977148,9,0,314,0,1,0),(1241135,4,0,151,0,1,0),(1358284,19,1,128,0,16,1),(1400419,24,1,55,0,1,0),(1800046,19,1,11,0,1,0),(1963993,24,1,55,0,1,0),(2007781,19,1,11,0,1,0),(3242818,64,0,7267,0,1,1),(3259067,24,1,55,0,1,0)],
  [(185666,54,0,1,0,737,1),(579490,59,0,3,0,6176,1),(1255665,14,0,447,0,1,0),(1372411,39,0,39038,0,1,0),(1569578,29,0,327,0,1,1),(1585516,19,1,11,0,1,0),(1871368,24,1,31,0,1,0),(2559610,19,1,11,0,1,0),(3418422,44,1,909,0,303,0)],
  [(17941,54,1,121,0,121,0),(613771,19,0,193,0,8,1),(873147,49,1,158,0,1,0),(879713,24,0,6527,0,1,0),(950105,59,0,267,0,16,1),(1189333,59,0,16,1,32,1),(1511272,14,0,181,0,1,0),(1768536,74,0,64527,0,1,0),(1858219,69,1,1022,0,1022,0),(2351001,24,1,55,0,1,0),(2688356,19,1,334,0,1,0),(2808777,24,0,671,0,1,0),(2826567,44,0,4671,0,1,1),(2887512,19,1,11,0,1,0),(3169750,4,0,167,0,1,0),(3319304,29,1,166,0,1,0)],
  [(73946,19,0,968,0,1,0),(455535,34,0,3127,0,1,0),(602631,24,1,1375,0,1,0),(1290006,59,0,2,1,48,1),(1535845,4,0,167,0,1,0),(1605391,24,1,55,0,1,0),(1783239,19,1,334,0,1,0),(2034020,29,1,242,0,11,0),(2040472,69,1,151,0,151,0),(2261506,9,1,149,0,149,0),(2939810,19,0,17441,0,1,0),(3073905,44,0,447,0,1,1),(3386737,44,1,31,0,1,0),(3527605,19,1,11,0,1,0),(3529562,14,1,179,0,1,0)],
  [(411536,9,1,274,0,274,0),(437862,19,0,664,0,1,0),(600606,19,0,398,0,1,0),(724388,64,0,1339,0,1,1),(2365628,29,1,341,0,11,0),(2837477,19,1,128,0,16,1),(3411096,14,1,151,0,1,0),(3475652,34,1,583,0,53,0),(3509951,74,1,95,0,1,0),(3535008,4,0,131,0,1,0)]
]
private def certChunk9 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(205117,29,0,62,1,62,1),(290138,19,1,11,0,1,0),(498044,29,1,22,0,1,0),(1388500,4,0,151,0,1,0),(1671769,34,1,224983,0,1243,0),(1844730,9,1,346,0,346,0),(2037777,24,1,55,0,1,0),(2348910,19,0,398,0,1,0),(2628178,59,1,8277,0,3,0),(2642686,19,1,11,0,1,0),(2648043,19,1,1474,0,1,0),(3186378,29,1,22,0,1,0)],
  [(20557,19,1,11,0,1,0),(159661,64,0,13,1,871,1),(252220,24,1,1639,0,1,0),(562723,9,1,382,0,382,0),(600708,19,1,11,0,1,0),(1539102,14,1,3973,0,1,0),(1635902,14,0,167,0,1,0),(1707758,19,0,512,0,1,0),(1913459,19,1,11,0,1,0),(1942277,19,1,556,0,139,0),(2349780,49,1,158,0,1,0),(2402313,24,1,55,0,1,0),(2515682,24,1,31,0,1,0),(2774190,19,0,512,0,1,0)],
  [(104540,4,0,199,0,1,0),(791845,9,0,314,0,1,0),(1487284,14,0,489,0,1,0),(1591237,59,0,4,1,8,1),(1795474,34,0,781,0,1,0),(2581634,59,0,93,0,8,1),(2583725,19,1,11,0,1,0)],
  [(497263,24,1,55,0,1,0),(522362,19,0,11,0,8,0),(896159,29,0,11,1,11,1),(1080692,24,1,55,0,1,0),(1081520,24,1,4975,0,1,0),(1603286,54,0,17711,0,1,0),(1970878,24,1,55,0,1,0),(2282522,29,0,11,1,11,1),(2340979,34,0,6391,0,1,0),(2491932,59,0,64,0,93,1),(2831955,19,0,11,0,8,0),(3264313,19,1,32,0,32,0)],
  [(30366,59,1,8,0,8,0),(341405,49,1,415,0,415,1),(649759,24,1,55,0,1,0),(727381,34,0,917,0,1,0),(979535,49,1,134,0,67,0),(1365450,89,1,27,0,27,0),(1409290,19,1,944,0,944,0),(1500837,19,1,49379,0,1,0),(1932201,34,1,2627,0,37,0),(2282046,19,0,11,0,8,0),(2963975,29,1,222,0,1,0),(2990149,19,0,968,0,1,0),(3111809,19,0,11,0,8,0),(3294847,34,1,9779,0,11,0),(3322391,34,0,6391,0,1,0),(3473682,19,1,1648,0,8,0),(3557398,19,1,139,0,139,0)],
  [(56836,49,1,158,0,1,0),(156971,19,1,64,0,16,0),(396141,9,1,661162,0,274,0),(691106,49,1,358,0,179,1),(829181,19,1,2192,0,16,0),(1469537,24,1,1375,0,1,0),(1486606,14,1,173,0,173,0),(1568331,19,1,64,0,16,0),(2180694,24,1,31,0,1,0),(2544551,19,1,32,0,32,0)],
  [(23596,29,1,197,0,1,0),(656456,44,0,69651,0,1,0),(846101,19,0,11,0,8,0),(1141801,19,1,79928,0,8,0),(1340749,19,0,11,0,8,0),(1463710,19,1,128,0,8,0),(1751162,19,1,6112,0,32,0),(2041716,19,1,2192,0,16,0),(2197608,24,1,55,0,1,0),(2408310,19,0,664,0,1,0),(2527936,39,1,2332,0,1,0),(3194192,64,1,871,0,1,0),(3369059,44,1,31,0,1,0),(3628029,74,0,1,1,5,1)],
  [(180965,59,0,1488,0,1,1),(457858,19,0,11,0,8,0),(651929,74,0,249,0,47,0),(764539,49,1,163,0,163,0),(1076504,19,1,976,0,16,0),(1076762,19,0,11,0,8,0),(1487755,19,0,14344,0,1,0),(1531745,39,0,2222,0,1,0),(1794732,19,0,11,0,8,0),(2128349,49,1,134,0,67,0),(2536826,19,0,193,0,16,0),(2637313,24,0,1199,0,1,0),(2846492,29,1,341,0,11,0),(3093772,29,1,22,0,11,0),(3541893,24,1,31,0,1,0)],
  [(79354,4,0,151,0,1,0),(344927,59,1,64,0,1,0),(643347,19,0,11,0,8,0),(985755,19,0,11,0,8,0),(1418659,44,1,11211,0,1,0),(1618453,14,0,489,0,1,0),(1941974,19,0,11,0,8,0),(2014014,29,1,131,0,131,0),(2175337,34,0,917,0,1,0),(2470596,19,1,32,0,32,0),(2599675,19,0,11,0,8,0)],
  [(498544,49,1,226,0,2,0),(659590,14,1,3973,0,1,0),(692919,4,0,151,0,1,0),(1485346,19,1,32,0,32,0),(1716362,19,1,1888,0,16,0),(1731655,74,0,5,0,31,1),(1858177,14,0,447,0,1,0),(2554174,19,0,512,0,1,0),(3273618,19,0,968,0,1,0),(3357571,24,0,24335,0,1,0),(3470590,19,0,512,0,1,0)],
  [(572053,4,0,199,0,1,0),(698334,19,0,11,0,8,0),(971412,24,1,319,0,1,0),(1324114,64,1,559,0,1,0),(2678428,29,0,1826,0,1,0),(2765125,19,1,32,0,32,0),(2870251,19,0,11,0,8,0),(3061366,29,0,111,0,1,1),(3076622,19,0,11,0,8,0),(3230655,19,0,11,0,8,0),(3329328,24,1,319,0,1,0),(3596716,14,1,193,0,1,0)],
  [(733866,19,1,368,0,184,0),(894321,59,0,8,0,93,1),(903726,19,1,368,0,184,0),(1109868,19,1,736,0,16,0),(1113078,19,1,368,0,184,0),(1301149,9,1,131,0,131,0),(1325159,19,0,11,0,8,0),(1349567,89,0,318,0,1,1),(1483480,19,0,44896,0,1,0),(1822261,49,1,2675,0,25,1),(1938210,19,1,368,0,184,0),(2129345,59,1,444,0,1,0),(2558480,19,0,2944,0,1,0),(2631397,59,1,1264,0,632,1),(3105369,19,1,10856,0,184,0),(3347664,19,0,2944,0,1,0),(3554546,19,1,368,0,184,0)],
  [(177773,19,1,368,0,184,0),(256590,19,0,664,0,1,0),(403618,19,1,11224,0,92,0),(611184,19,1,4232,0,92,0),(779078,19,0,11,0,8,0),(970132,29,0,66,0,1,1),(1374957,19,1,368,0,184,0),(1431995,19,0,2944,0,1,0),(1665984,44,0,111,0,1,1),(1865331,19,1,1472,0,8,0),(2006943,19,1,736,0,16,0),(3582599,19,1,736,0,16,0)],
  [(81979,29,1,197,0,1,1),(414162,19,0,16928,0,1,0),(472578,19,1,736,0,16,0),(485577,19,1,4232,0,92,0),(550636,19,1,368,0,184,0),(846891,54,0,149,1,149,1),(898904,19,0,11,0,8,0),(1042240,19,1,368,0,184,0),(1191089,24,1,55,0,1,0),(1211159,14,0,447,0,1,0),(1507301,4,0,263,0,1,0),(1629600,9,1,274,0,274,0),(1892823,24,1,583,0,1,0),(1999259,19,1,262,0,1,0),(2391390,19,1,1472,0,8,0),(2499381,14,0,489,0,1,0),(2544425,4,0,151,0,1,0),(2826422,19,0,512,0,1,0),(3126151,19,0,11,0,8,0),(3456154,19,1,736,0,16,0)],
  [(46438,59,0,2,1,16,1),(299493,19,1,736,0,16,0),(351768,74,0,15,1,2505,1),(498029,19,1,736,0,16,0),(559736,24,1,5335,0,1,0),(747971,19,1,21712,0,16,0),(817686,9,0,274,0,167,0),(821389,19,1,736,0,16,0),(918915,19,0,398,0,1,0),(1150956,49,1,415,0,415,1),(1345002,64,0,1,0,67,1),(1539018,49,0,635,0,2,0),(1637337,19,0,86848,0,1,0),(2173719,19,0,968,0,1,0),(2673510,59,0,8,0,1,1),(2822346,94,0,11,1,11,1),(3377375,19,1,368,0,184,0)],
  [(206911,9,0,278,0,1,0),(250239,19,0,11,0,8,0),(608526,29,1,22,0,11,0),(1413649,19,1,1472,0,8,0),(1757572,24,1,5335,0,1,0),(2203838,4,0,191,0,1,0),(2586409,19,0,2944,0,1,0),(2693180,4,0,191,0,1,0),(2825769,19,0,2944,0,1,0),(3335706,19,0,11,0,8,0),(3608856,29,0,166,0,1,1)],
  [(115958,9,1,151,0,1,0),(133542,19,1,32936,0,8,0),(517160,29,0,62,1,62,1),(531357,19,1,368,0,184,0),(728955,19,0,2944,0,1,0),(997787,19,0,512,0,1,0),(1045962,4,0,139,0,1,0),(1539227,19,0,512,0,1,0),(2645992,29,0,62,1,62,1),(2994956,24,1,172135,0,1,0),(3041205,19,1,368,0,184,0),(3195673,19,1,21712,0,16,0),(3218291,19,1,1472,0,8,0),(3266309,19,1,8464,0,8,0),(3629677,19,0,3058,0,1,0)],
  [(286231,19,1,368,0,184,0),(425657,19,1,1472,0,8,0),(540089,19,1,1472,0,8,0),(614526,44,1,167,0,1,1),(652754,19,1,11224,0,92,0),(730980,49,1,8150,0,163,0),(847195,19,1,368,0,184,0),(1097768,9,1,149,0,149,0),(1182973,19,1,736,0,16,0),(1320683,19,1,368,0,184,0),(1634611,19,1,368,0,184,0),(1954789,19,1,43424,0,8,0),(2596794,19,0,1177,0,1,0),(3195043,14,0,167,0,1,0),(3237278,24,1,39895,0,1,0),(3257488,94,1,11,0,11,0),(3457553,19,0,2944,0,1,0)],
  [(155799,59,0,1,1,32,1),(471915,59,0,2,1,64,1),(561127,29,0,894,0,1,1),(845529,29,0,111,0,1,1),(1003941,34,1,1043,0,149,0),(1031848,19,0,193,0,16,0),(1537111,19,1,4232,0,92,0),(1641601,19,0,14344,0,1,0),(2142624,19,1,736,0,16,0),(2163981,59,0,321,0,2,1),(2267755,24,1,28855,0,1,0),(2268299,19,1,11224,0,92,0),(2532835,24,1,46255,0,1,0),(2694443,59,1,9664,0,1,1),(3360299,24,1,319,0,1,0)],
  [(484592,19,1,21712,0,16,1),(534158,19,1,736,0,16,1),(1227361,4,0,191,0,1,0),(1515796,19,1,368,0,184,1),(2686885,9,1,382,0,382,0),(2904223,24,1,103,0,1,0),(3423690,19,0,2944,0,1,0)]
]
private def certChunk10 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(519650,64,0,35711,0,1,0),(878791,19,1,368,0,184,1),(1522953,19,0,151,0,1,0),(1644929,19,0,1576,0,1,0),(1675763,19,1,368,0,184,1),(2282621,19,1,11,0,1,0),(2480679,19,1,70288,0,184,1),(2505295,19,1,368,0,184,1),(2582546,54,1,671,0,671,0),(2636640,29,0,1507,0,1,0),(2796214,19,1,10856,0,184,1),(2969258,14,0,167,0,1,0),(3185708,44,1,543,0,181,0),(3277813,14,1,471,0,471,0),(3633636,29,0,66,0,1,1)],
  [(45520,19,0,2944,0,1,0),(342729,59,1,3144,0,1,0),(383051,74,1,187625,0,1,0),(541179,19,1,334,0,1,0),(562423,29,1,2573,0,1,0),(594838,19,1,368,0,184,1),(628279,19,1,11,0,1,0),(1284363,19,0,968,0,1,0),(1894047,19,0,664,0,1,0),(2865484,4,0,179,0,1,0),(2868556,19,1,736,0,16,1),(3122428,19,1,736,0,16,1),(3499301,19,1,11,0,1,0),(3557310,19,1,22448,0,8,1)],
  [(408288,49,0,1,0,41,1),(543541,19,1,368,0,184,1),(655915,19,0,2944,0,1,0),(1021168,19,1,17848,0,184,1),(1282496,19,1,11,0,1,0),(1481674,59,0,3,0,32,1),(1536621,19,1,368,0,184,1),(1828105,19,1,368,0,184,1),(1951786,19,1,17848,0,184,1),(2198348,24,1,55,0,1,0),(2543084,19,1,11224,0,92,1),(2651444,29,1,139,0,1,0),(2876317,19,1,368,0,184,1),(3019496,9,1,131,0,131,0),(3093380,9,1,131,0,131,0),(3207606,19,1,11,0,1,0),(3208448,14,0,167,0,1,0),(3297476,19,1,11,0,1,0)],
  [(97478,54,0,59,1,59,1),(203671,19,1,736,0,16,1),(244735,19,1,736,0,16,1),(921704,29,1,242,0,1,0),(942838,44,1,81,0,27,0),(1431826,24,0,191,0,1,0),(1565083,19,1,1472,0,8,1),(1646439,19,1,736,0,16,1),(2175908,19,1,10856,0,184,1),(2178721,9,0,278,0,1,0),(2210457,9,0,197,0,1,0),(2317054,29,1,22,0,11,0),(2411849,19,0,499376,0,1,0),(2573721,19,1,368,0,184,1),(3284190,19,1,11,0,1,0)],
  [(138550,39,1,1903,0,1,0),(667362,24,1,895,0,1,0),(1481688,29,1,22,0,1,0),(1807285,19,0,2944,0,1,0),(1827330,29,1,22,0,1,0),(1894559,19,1,368,0,184,1),(2111520,19,1,11,0,1,0),(2170687,19,1,368,0,184,1),(2184811,19,1,368,0,184,1),(2380196,59,0,8,1,64,1),(2479273,19,1,736,0,16,1),(2635819,19,1,368,0,184,1),(2916391,19,1,368,0,184,1),(3120512,29,1,22,0,1,0),(3219199,19,1,368,0,184,1),(3466349,14,1,597,0,597,0)],
  [(299880,14,1,3799,0,131,0),(610145,19,1,35696,0,16,1),(1529207,4,0,163,0,1,0),(2240169,19,1,368,0,184,1),(2401162,24,1,151,0,1,0),(3160188,4,0,199,0,1,0),(3220395,19,0,664,0,1,0),(3435673,19,1,11,0,1,0),(3524397,19,1,368,0,184,1)],
  [(1044741,24,0,4895,0,1,0),(1275909,9,0,179,0,1,0),(1632147,19,1,17848,0,184,1),(1755920,19,1,368,0,184,1),(1790559,29,1,186,0,186,0),(2026153,9,0,197,0,1,0),(2257830,19,0,2944,0,1,0),(2275713,44,1,31,0,1,0),(2599214,19,1,11,0,1,0),(2627465,24,1,319,0,1,0),(2828622,19,1,1472,0,8,1),(2837340,19,1,368,0,184,1),(2862190,19,1,1472,0,8,1),(3239777,19,1,11,0,1,0),(3529109,59,0,32,0,93,1),(3542407,9,0,179,0,1,0)],
  [(666436,29,0,869,0,1,0),(1048194,24,0,191,0,1,0),(1442656,19,0,512,0,1,0),(1501166,14,1,131,0,131,0),(1762822,19,0,11,0,8,0),(1806810,9,0,314,0,1,0),(2342236,19,0,11,0,8,0),(2554308,14,1,151,0,1,0),(2893578,19,0,11,0,8,0),(3052597,24,1,55,0,1,0),(3260918,29,0,66,0,1,1),(3421966,24,1,10615,0,1,0)],
  [(193508,24,1,2575,0,1,0),(414930,4,0,131,0,1,0),(874028,9,1,151,0,1,0),(1368311,64,1,151,0,1,0),(2233873,14,1,193,0,1,0),(2409829,74,1,795,0,1,0),(2450666,19,0,11,0,8,0),(2687964,19,0,163,0,8,0),(2848482,9,1,346,0,346,0),(2920378,24,1,775,0,1,0),(3195837,54,1,6431,0,59,0),(3303838,14,0,139,0,1,0)],
  [(37352,9,1,274,0,274,0),(408849,19,1,3454,0,1,0),(482610,24,0,191,0,1,0),(1010731,4,0,151,0,1,0),(1219093,54,1,139,0,139,1),(1982988,34,0,917,0,1,0),(2049959,19,1,824,0,412,0),(2061995,14,1,131,0,131,0),(2292509,9,1,274,0,274,0),(2363687,59,1,16,0,8,0),(2426951,34,0,407,0,1,0),(2805191,24,1,583,0,1,0),(2861938,49,1,20414,0,2,0),(3039862,19,0,512,0,1,0),(3400288,19,0,11,0,8,0),(3516270,19,1,3904,0,8,0)],
  [(346781,29,1,66,0,1,0),(481256,29,1,66,0,1,0),(524557,19,0,664,0,1,0),(1441561,19,0,1177,0,1,0),(1537217,19,0,11,0,8,0),(1640436,9,1,274,0,274,0),(2219239,19,0,11,0,8,0),(3281716,24,1,49375,0,1,0),(3327003,19,1,64,0,32,0),(3558675,19,1,128,0,16,0)],
  [(332569,24,1,55,0,1,0),(542742,19,1,64,0,32,0),(609775,34,0,781,0,1,0),(797614,19,1,256,0,8,0),(902867,29,1,242,0,1,0),(939886,19,0,17536,0,1,0),(1304472,19,1,278,0,139,0),(1486579,4,0,139,0,1,0),(1717555,74,1,123,0,41,0),(2611472,24,1,4975,0,1,0),(2660187,59,0,8,0,1,1),(2761378,14,1,137,0,1,0),(2785136,14,0,643,0,1,0),(3061779,24,1,55,0,1,0),(3499860,49,1,226,0,2,0)],
  [(31121,24,1,55,0,1,0),(157401,19,1,824,0,412,0),(182212,14,1,151,0,1,0),(905124,44,0,3512079,0,1,0),(1282239,24,1,55,0,1,0),(2326203,4,0,199,0,1,0),(2940916,44,0,20679,0,1,0),(3019062,24,0,671,0,1,0),(3221523,14,1,137,0,1,0)],
  [(31444,59,0,12,1,24,1),(268722,19,1,1952,0,16,0),(964363,4,0,163,0,1,0),(1160800,89,1,4818,0,22,0),(1570027,24,1,55,0,1,0),(2515769,9,0,278,0,1,0),(3038439,24,1,55,0,1,0),(3051635,24,1,1975,0,1,0),(3213471,24,1,55,0,1,0)],
  [(363820,19,0,664,0,1,0),(622619,19,0,968,0,1,0),(948063,29,1,597,0,597,0),(987965,24,1,319,0,1,0),(1066423,29,1,186,0,186,0),(1405561,19,1,64,0,32,0),(1630196,59,0,3,0,16,1),(2421768,19,0,968,0,1,0),(2610572,19,0,11,0,8,0),(3063672,14,1,151,0,1,0),(3190140,19,0,11,0,8,0),(3240837,64,1,39689,0,923,1),(3302951,29,0,3,0,11,1)],
  [(13800,24,0,4895,0,1,0),(63594,19,0,11,0,8,0),(475976,24,1,55,0,1,0),(1052536,19,0,1576,0,1,0),(1278544,19,0,968,0,1,0),(1287930,24,1,55,0,1,0),(1624225,19,1,4384,0,16,0),(1798591,19,0,11,0,8,0),(2024449,29,0,11,1,11,1),(2094302,19,0,664,0,1,0),(2960579,24,1,151,0,1,0),(3383815,24,1,55,0,1,0),(3558388,4,0,131,0,1,0)],
  [(88010,9,0,179,0,1,0),(123324,24,1,55,0,1,0),(183314,19,1,812509,0,812509,0),(402851,29,1,537,0,179,0),(2350050,49,1,226,0,2,0),(2462485,24,0,4895,0,1,0),(2695869,19,1,11,0,1,0),(3087028,24,1,775,0,1,0),(3143198,24,1,1375,0,1,0),(3339599,19,1,128,0,16,1),(3428351,4,0,139,0,1,0),(3600639,19,1,256,0,8,1),(3612832,24,1,55,0,1,0)],
  [(26657,59,0,393,0,64,1),(129891,14,0,573,0,1,0),(184600,29,1,222,0,1,0),(240953,14,0,139,0,1,0),(552215,54,1,193,0,193,0),(839028,19,1,11,0,1,0),(866006,29,0,66,0,1,1),(1017979,24,1,2575,0,1,0),(1476242,19,1,64,0,32,1),(1887152,19,0,151,0,1,0),(2031489,29,0,66,0,1,1),(2411786,19,0,6592,0,1,0),(2425960,29,0,66,0,1,1),(2516685,24,1,55,0,1,0),(3117701,29,1,222,0,1,0),(3140689,74,1,95,0,95,0)],
  [(491432,59,0,4,1,96,1),(1682154,74,1,19,0,1,0),(1708700,24,1,1975,0,1,0),(2065298,29,1,358,0,179,0),(2161507,19,1,212624,0,16,1),(2256281,29,1,222,0,111,0),(2377038,44,1,519,0,1,1),(2440772,24,0,2759,0,1,0),(3515400,24,1,40975,0,1,0)],
  [(211628,9,0,278,0,1,0),(517081,29,1,139,0,1,0),(659702,9,1,131,0,131,0),(1345733,34,1,10619,0,259,0),(2842705,49,0,685,0,1,0),(2894778,44,1,31,0,1,0),(3307179,74,1,57,0,1,0)]
]
private def certChunk11 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(56592,9,1,382,0,382,0),(552352,59,0,96,0,1,1),(597102,24,1,55,0,1,0),(965605,19,1,64,0,32,1),(1214906,24,1,55,0,1,0),(1301551,44,0,9,0,139,1),(1701967,29,1,66,0,1,0),(1934545,19,1,11,0,1,0),(2464176,24,1,535,0,1,0),(2952794,29,1,3658,0,2,0),(3389832,29,1,62,0,2,0),(3491989,19,1,64,0,32,1),(3599643,29,1,66,0,1,0)],
  [(337678,19,1,11,0,1,0),(387816,19,1,11,0,1,0),(511366,19,1,976,0,488,1),(521213,19,1,11,0,1,0),(903639,19,1,11,0,1,0),(1153920,4,0,151,0,1,0),(1578294,24,1,55,0,1,0),(1780285,39,1,18868,0,1,0),(2391642,19,1,11,0,1,0),(2453218,34,0,407,0,1,0),(2503955,24,1,55,0,1,0),(2868481,14,1,151,0,1,0),(3126316,29,1,22,0,11,0),(3170814,4,0,167,0,1,0),(3270366,19,1,11,0,1,0),(3288684,24,1,55,0,1,0)],
  [(70817,24,1,5767,0,1,0),(182258,19,1,64,0,32,1),(540459,19,1,11,0,1,0),(752782,59,1,939858,0,1,1),(784946,19,1,64,0,32,1),(1120443,24,1,31,0,1,0),(1336616,19,0,664,0,1,0),(1344700,29,0,1,0,111,1),(1547233,49,0,1510,1,1510,1),(1589650,19,1,11,0,1,0),(1591694,99,1,4805,0,155,0),(3013317,9,1,151,0,1,0),(3253290,19,1,11,0,1,0),(3491435,19,0,824,0,107,0),(3539197,29,1,22,0,1,0)],
  [(165783,4,0,131,0,1,0),(2073387,34,1,163,0,1,0),(2773389,59,0,2,1,16,1)],
  [(668660,29,0,158,1,158,1),(884766,34,0,407,0,1,0),(1230089,64,0,7267,0,1,1),(1547997,29,0,3,0,11,1),(1666104,29,0,3,0,11,1),(1737840,19,1,11,0,1,0),(1786250,59,1,64,0,1,0),(2198815,19,1,1952,0,16,1),(2254887,24,0,7535,0,1,0),(2466490,59,0,32,1,64,1),(2898016,29,0,3,0,11,1)],
  [(375173,14,1,173,0,173,0),(701349,14,0,181,0,1,0),(1064616,4,0,163,0,1,0),(1468386,99,0,2075,0,4,0),(2601539,34,0,1529,0,1,0),(2935565,19,1,32,0,32,0),(3150803,19,1,976,0,16,0)],
  [(376958,19,0,256,0,1,1),(469259,24,1,583,0,1,0),(899202,19,0,11,0,8,0),(899632,4,0,179,0,1,0),(1109616,29,1,66,0,1,0),(1224970,19,1,32,0,32,0),(1741627,74,1,14325,0,1,0),(2178307,24,1,55,0,1,0),(2303958,19,1,64,0,16,0),(2916237,14,0,167,0,1,0),(2917196,19,0,3058,0,1,0),(2926967,9,1,5206,0,274,0)],
  [(80319,14,0,181,0,1,0),(85021,19,1,32,0,32,0),(97693,19,1,32,0,32,0),(364177,4,0,167,0,1,0),(389405,19,0,664,0,1,0),(475692,29,1,474,0,1,0),(543752,64,0,13,1,871,1),(1095521,19,1,64,0,16,0),(1409839,24,1,583,0,1,0),(2108588,24,1,31,0,1,0),(2230893,19,1,32,0,32,0),(2765431,74,0,1,1,5,1),(2793161,19,0,256,0,1,1),(2924253,19,1,32,0,32,0),(3011601,19,0,11,0,8,0),(3163063,19,1,139,0,139,0)],
  [(558762,19,0,664,0,1,0),(699480,29,1,22,0,1,0),(838196,14,0,139,0,1,0),(859497,29,1,22,0,1,0),(875472,29,0,1,0,111,1),(965177,9,1,2869,0,1,0),(1006758,24,1,31,0,1,0),(1384054,29,1,22,0,1,0),(1430265,14,0,167,0,1,0),(1583968,29,1,22,0,1,0),(1639804,24,1,103,0,1,0),(1730590,19,1,488,0,488,0),(1897460,59,0,222,1,1776,1),(2210455,19,1,1888,0,16,0),(2488366,24,0,167,0,1,0),(2630376,29,1,22,0,1,0),(2855953,19,0,664,0,1,0),(3277129,4,0,167,0,1,0),(3290211,19,1,64,0,16,0),(3331190,59,0,4,1,32,1)],
  [(124456,14,1,3799,0,131,0),(162053,14,1,3799,0,131,0),(581174,74,0,141,0,1,1),(588962,9,0,386,0,1,0),(714352,19,0,11,0,8,0),(726631,24,1,55,0,1,0),(735099,39,0,73,0,44,0),(854502,19,0,151,0,1,0),(856834,49,0,1,0,41,1),(1205984,29,0,173,0,1,0),(1516483,14,0,167,0,1,0),(2095306,24,1,583,0,1,0),(3005974,19,0,664,0,1,0),(3111724,19,1,824,0,206,0),(3136551,59,0,31,0,8,1),(3523637,19,1,32,0,32,0),(3529758,19,0,11,0,8,0)],
  [(96453,59,0,16539,0,2,1),(721715,59,1,10112,0,79,1),(820107,29,0,6,0,109,1),(847414,24,1,319,0,1,0),(1292305,29,0,173,0,1,0),(1297938,19,0,11,0,8,0),(2494370,29,0,3,0,11,1),(2807742,29,0,191,0,186,0),(2949082,4,0,139,0,1,0),(3393144,19,1,32,0,32,0),(3415129,14,0,167,0,1,0),(3586145,19,1,1192,0,8,0)],
  [(36179,54,0,67,1,67,1),(49169,19,0,11,0,8,0),(318114,19,1,944,0,944,0),(412013,14,0,139,0,1,0),(485991,29,1,249,0,1,0),(712010,24,0,695,0,1,0),(1031332,19,1,32,0,32,0),(2488560,19,0,512,0,1,0),(2533287,54,1,121,0,121,0),(2722274,24,1,26815,0,1,0)],
  [(21871,19,1,32,0,32,0),(247822,89,0,2,0,1971,1),(273527,19,1,32,0,32,0),(286569,29,0,66,0,1,1),(676622,29,1,186,0,62,0),(813521,24,1,55,0,1,0),(871542,19,0,1576,0,1,0),(916863,19,0,11,0,8,0),(927140,14,1,151,0,1,0),(1262181,29,0,29202,0,1,0),(1426307,19,1,64,0,16,0),(1489287,19,0,664,0,1,0),(1548071,9,1,2489,0,131,0),(1990001,19,0,11,0,8,0),(2364142,4,0,163,0,1,0),(2463956,14,1,597,0,597,0),(3220702,54,0,59,1,59,1),(3603600,74,0,1,1,5,1)],
  [(441045,29,0,1826,0,1,0),(833924,89,1,254,0,1,0),(973071,9,1,6574,0,346,0),(1373464,19,0,1576,0,1,0),(1739202,9,0,314,0,1,0),(1846358,9,0,278,0,1,0),(1897561,59,0,96,0,1,1),(1905354,19,1,32,0,32,0),(2716850,19,1,32,0,32,0),(2913361,89,1,106,0,1,0),(2959347,59,0,2,1,48,1),(3259458,19,1,32,0,32,0)],
  [(356920,74,0,1,0,41,1),(1460000,64,1,24037,0,559,0),(1779414,54,1,61,0,1,0),(2090647,49,1,131,0,131,0),(2842543,19,0,4,0,11,1),(2851459,19,0,398,0,1,0),(2871740,14,0,447,0,1,0),(3419582,9,1,3173,0,167,0)],
  [(503543,19,0,4,0,11,1),(604368,49,0,1,0,41,1),(1675206,24,0,11663,0,1,0),(1729449,9,1,7258,0,382,0),(1823101,29,0,1,0,111,1),(1991942,19,0,4,0,11,1),(3375599,19,0,4,0,11,1),(3567219,9,1,2831,0,149,0)],
  [(423490,69,0,2,0,889,1),(567733,49,1,158,0,1,0),(677074,19,0,151,0,1,0),(754196,89,0,27,0,1,1),(755249,34,1,583,0,53,0),(884345,44,1,339,0,1,0),(906260,34,1,197,0,1,0),(1343488,34,1,15089,0,1,0),(1399857,4,0,163,0,1,0),(1516978,74,0,1,1,5,1),(1578665,69,0,1,1,94,1),(1989055,19,0,4,0,11,1),(2788456,74,0,591,0,1,0),(2878360,44,0,131,0,1,0),(3186855,99,1,10375,0,1,0),(3209871,19,0,332,0,1,1)],
  [(393195,29,0,3,0,11,1),(397237,19,0,103,0,11,0),(912277,29,0,111,0,1,1),(1077753,74,1,393,0,393,0),(1296314,4,0,199,0,1,0),(1296873,49,1,158,0,1,0),(1393803,69,0,7,0,41,1),(2119989,64,0,871,0,1,1),(2395046,19,0,274,0,11,0),(2464495,29,0,3,0,11,1),(2667723,74,1,249,0,83,0),(2669241,49,0,1,0,41,1),(3298809,74,1,265,0,53,1),(3588222,29,0,3,0,11,1)],
  [(14209,44,1,603,0,1,0),(243787,29,0,11,1,11,1),(824019,54,0,70829,0,1,1),(857859,54,1,3149,0,47,1),(1430156,59,1,316,0,316,0),(1456688,74,1,141,0,3,0),(1501269,39,0,2222,0,1,0),(1548794,29,0,11,1,11,1),(1743216,14,0,181,0,1,0),(1970614,64,0,13,1,559,1),(2189264,9,1,14117,0,743,0),(2223936,74,0,1,0,37599,1),(2460383,44,1,4077,0,27,1),(2884004,14,0,167,0,1,0),(2918012,24,0,2759,0,1,0)],
  [(36814,29,0,66,0,1,1),(903317,29,0,66,0,1,1),(1309429,29,1,186,0,62,0),(1328175,9,1,2831,0,149,0),(1688230,29,1,139,0,1,1),(1715972,34,0,917,0,1,0),(2423423,19,0,4,0,11,1),(2631230,29,0,66,0,1,1),(3004573,69,1,1022,0,1022,0),(3373868,29,0,219,0,2,1)]
]
private def certChunk12 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(131981,34,1,601447,0,11,0),(216106,29,1,130262,0,1,1),(247726,14,0,447,0,1,0),(477713,14,1,193,0,1,0),(516972,19,0,4,0,11,1),(582590,4,0,131,0,1,0),(713804,49,1,415,0,415,1),(1039065,14,0,447,0,1,0),(1384287,54,1,193,0,193,0),(2092370,19,0,4,0,11,1),(2173578,14,1,131,0,131,0),(2340145,19,0,4,0,11,1),(2623988,4,0,307,0,1,0),(2729009,9,1,6574,0,346,0),(2975418,49,0,635,0,2,0),(3457385,4,0,131,0,1,0),(3575367,4,0,163,0,1,0)],
  [(38852,49,1,131,0,131,0),(211346,64,0,1673087,0,1,0),(235769,44,1,81,0,27,0),(639668,49,0,202,0,1,1),(1133381,44,0,2727,0,1,0),(1454460,29,1,40587,0,83,0),(1640106,49,1,24125,0,965,1),(1748552,29,1,242,0,11,0),(1850384,19,0,4,0,11,1),(2149785,4,0,167,0,1,0),(2199805,9,0,314,0,1,0),(2477140,74,0,5,0,113,1),(2781958,4,0,131,0,1,0),(2945444,19,0,332,0,1,1),(2997497,19,0,4,0,11,1),(3552876,9,0,386,0,1,0)],
  [(32600,54,1,125257,0,193,0),(97504,44,0,1,0,1359,1),(140687,64,0,13,0,67,1),(342529,29,1,474,0,1,0),(773593,14,1,179,0,1,0),(1430601,59,1,29829,0,489,1),(1813521,34,1,3157,0,287,0),(2732931,4,0,139,0,1,0),(2794260,54,0,121,1,121,1),(2811795,29,1,906,0,453,0),(2899696,44,0,327,0,1,1),(3066665,49,1,134,0,67,0),(3094713,19,0,4,0,67,1),(3118365,59,0,852,0,1,1),(3204254,49,0,1,0,41,1)],
  [(368359,19,1,32332,0,1,0),(828167,29,1,22,0,1,0),(1039427,69,0,74,1,74,1),(1237040,34,1,8393,0,763,0),(1723468,29,1,22,0,1,0),(2362914,34,0,553,0,59,0),(2520149,4,0,179,0,1,0),(2572847,29,0,249,0,2,1),(3154143,34,1,6401,0,37,0),(3318138,19,0,122,0,1,1),(3435720,44,1,81,0,27,0),(3567439,69,0,1,1,94,1)],
  [(279716,44,1,1791,0,1,0),(862332,39,0,8384,0,1,0),(972125,19,0,4,0,67,1),(1012020,9,1,151,0,1,0),(1215439,4,0,151,0,1,0),(1548670,69,0,994,1,994,1),(1604997,9,1,151,0,1,0),(2094067,44,0,639,0,1,1),(2096652,44,1,31,0,1,0),(3009886,19,0,122,0,1,1),(3561360,34,1,1043,0,149,0)],
  [(52868,74,1,55,0,1,0),(1004600,34,0,31313,0,1,0),(1107659,54,1,5429,0,89,0),(1294936,49,0,1,0,41,1),(2001904,29,0,894,0,1,1),(2050477,34,1,583,0,53,0),(2196279,29,0,3,0,11,1),(2290975,24,0,671,0,1,0),(2842425,39,0,3938,0,1,0),(3288178,69,1,36418,0,1,1),(3289668,14,1,137,0,1,0),(3489978,4,0,151,0,1,0)],
  [(202157,74,1,265,0,53,1),(217830,34,1,197,0,1,0),(285170,89,0,1,0,618,1),(798676,9,1,167,0,167,0),(830000,34,0,3127,0,1,0),(1125682,14,0,181,0,1,0),(1857655,74,1,155,0,1,0),(2259485,34,1,1043,0,149,0),(2498413,19,0,692,0,1,1),(2675756,9,1,167,0,167,0),(2857772,34,1,3157,0,287,0),(3265993,44,0,111,0,1,1),(3302801,59,1,158,0,79,0),(3427858,54,0,89,0,1,1)],
  [(178604,44,1,603,0,1,0),(186482,9,1,149,0,149,0),(1370829,74,1,20049,0,3,1),(1909913,29,1,9966,0,1,0),(2038998,29,0,66,0,1,1),(2667153,19,0,4,0,67,1),(2709826,14,1,151,0,1,0),(2886309,49,1,163,0,163,0),(3202707,74,0,3,1,15,1),(3289552,29,1,222,0,1,0),(3499102,19,0,236,0,1,1),(3523947,29,1,222,0,1,0),(3599340,24,0,815,0,1,0)],
  [(170008,69,0,1582,1,1582,1),(295174,49,0,1,0,139,1),(321813,14,1,137,0,1,0),(416616,64,0,1,1,1027,1),(579327,29,0,453,0,1,1),(1436889,19,1,262,0,1,1),(1727375,64,0,1,0,559,1),(1922074,34,1,1177,0,11,0),(1990158,74,0,25159,0,1,0)],
  [(48647,34,1,10619,0,259,0),(167791,19,0,4,0,181,1),(585486,9,1,167,0,167,0),(907002,84,1,817,0,19,0),(1124335,9,0,197,0,1,0),(1745431,64,0,1,1,67,1),(1781433,69,0,7,0,41,1),(2092084,34,0,917,0,1,0),(2623390,64,1,179,0,1,1),(2686568,49,1,3175,0,1,1),(2697395,64,0,1,1,1027,1),(2783653,34,1,197,0,1,0),(3188840,59,1,37,0,1,0),(3247890,24,0,671,0,1,0),(3379183,9,0,179,0,1,0)],
  [(215811,29,1,25066,0,1,0),(640859,29,1,22,0,11,0),(952016,14,1,131,0,131,0),(1218829,34,1,32431,0,287,0),(1288160,79,0,464,0,89,0),(1379470,14,1,173,0,173,0),(1682028,79,1,3058,0,11,0),(1721906,29,1,22,0,11,0),(2176915,9,0,197,0,1,0),(2314446,59,0,716,0,1,1),(2536427,4,0,199,0,1,0),(2777194,44,0,243,0,1,1),(2992410,9,1,131,0,131,0),(3075002,14,1,131,0,131,0)],
  [(39711,49,1,134,0,67,0),(309290,19,1,167,0,1,0),(466032,14,0,139,0,1,0),(1562616,29,1,109,0,1,0),(1693437,24,0,695,0,1,0),(2479720,54,0,71,0,1,1),(2505019,19,1,3454,0,1,0),(2958310,29,1,73,0,73,0),(3220031,74,1,393,0,1,0),(3295969,29,0,579,0,1,0),(3476528,29,0,173,0,1,0),(3641001,34,0,10981,0,1,0)],
  [(130736,49,0,1910,0,1,0),(263883,9,0,382,0,131,0),(1133680,49,0,129310,0,1,0),(1220184,54,0,1,0,89,1),(1846670,29,1,121,0,11,0),(2365744,89,0,1,0,291,1),(2663283,54,0,67,1,67,1),(2727764,74,0,3,0,11,1),(2932026,29,0,942,0,1,1),(3332492,69,0,7,0,41,1),(3415417,14,0,489,0,1,0),(3462431,49,0,302,0,41,0),(3496406,39,0,584,0,1,0)],
  [(1878038,29,0,894,0,1,1),(2470939,29,0,158,1,158,1),(2553471,9,1,274,0,274,0),(2997017,44,0,1,1,591,1),(3446695,29,0,219,1,219,1)],
  [(32264,59,0,426,0,1,1),(80171,49,0,1,0,41,1),(230552,49,1,158,0,1,0),(1034083,49,1,134,0,67,0),(1072051,74,0,123,0,1,1),(1116083,34,1,9779,0,11,0),(1148214,34,1,9779,0,11,0),(1565226,19,0,236,0,11,0),(1716386,34,1,3869,0,1,0),(1746889,34,0,781,0,1,0),(2962210,29,0,11,1,11,1),(2995237,4,0,163,0,1,0),(3151382,19,0,236,0,11,0),(3373735,14,1,471,0,471,0),(3441637,29,0,579,0,1,0),(3505646,34,1,197,0,1,0)],
  [(14749,69,0,7,0,41,1),(319764,64,1,3139,0,73,0),(451526,24,0,1199,0,1,0),(963956,29,1,222,0,1,0),(995164,29,1,186,0,62,0),(1104627,4,0,179,0,1,0),(1174355,9,1,346,0,346,0),(1387137,34,0,11627,0,1,0),(1563893,29,0,66,0,1,1),(1574468,49,1,134,0,67,0),(1950867,54,1,67,0,67,0),(1978948,34,0,407,0,1,0),(2371832,29,0,66,0,1,1),(2465722,49,1,226,0,2,0),(2598162,64,1,43,0,1,0),(2642825,19,0,26827,0,1,0),(3066454,69,0,2,0,199,1),(3109646,29,0,66,0,1,1),(3188036,34,1,163,0,1,0),(3270304,29,0,219,0,2,1)],
  [(273832,74,1,165,0,1,0),(513589,14,0,447,0,1,0),(832149,29,1,79,0,1,0),(1522607,54,1,193,0,193,0),(1864006,44,0,1,0,303,1),(1902899,34,1,163,0,1,0),(2226410,29,1,222,0,111,0),(2590730,9,0,386,0,1,0),(2798366,64,0,13,0,67,1),(3220708,74,0,3,0,47,1),(3387864,34,0,1903,0,1,0),(3427894,9,1,149,0,149,0)],
  [(310135,59,1,372,0,93,0),(548087,49,1,8150,0,163,0),(571507,39,0,584,0,1,0),(595770,59,0,1,0,398,1),(658206,49,0,685,0,1,0),(1107074,44,0,1,0,183,1),(1192567,34,1,197,0,1,0),(1233206,44,1,327,0,1,0),(1439559,49,0,1,0,139,1),(1607830,69,0,994,1,994,1),(1786753,49,0,635,0,2,0),(2524218,74,0,5,0,67,1),(2894496,49,0,5,0,107,1),(3002237,39,0,346,0,83,0),(3098341,69,0,362,0,1,1),(3400880,44,1,1791,0,1,0)],
  [(391816,29,1,22,0,11,0),(467983,44,1,31,0,1,0),(643995,54,0,1,0,71,1),(695559,29,1,22,0,11,0),(1378850,69,0,7,0,179,1),(1993191,54,1,67,0,67,0),(2032485,74,0,3477,0,1,0),(2282730,74,0,3,0,95,1),(2438347,29,0,73,1,73,1),(2512049,19,1,11,0,1,0),(2570512,29,0,218,1,218,1)],
  [(281257,9,0,386,0,1,0),(378430,19,1,10043,0,1,0),(562265,9,0,386,0,1,0),(633892,44,1,909,0,303,0),(1382274,4,0,131,0,1,0),(1535438,14,1,137,0,1,0),(1785604,14,0,447,0,1,0),(1941423,39,1,4192,0,16,0),(2397662,29,1,22,0,1,0),(2639412,9,1,131,0,131,0),(2708041,29,1,834,0,1,0),(2881932,9,0,386,0,1,0),(3108292,49,0,1,0,139,1),(3333913,74,1,2945,0,1,1),(3493420,19,1,83,0,83,0)]
]
private def certChunk13 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(429851,29,0,222,1,222,1),(476851,19,1,596,0,298,1),(725046,19,1,6908,0,1,0),(777233,24,0,4895,0,1,0),(1669055,19,1,11,0,1,0),(1736563,29,0,2,0,489,1),(2016258,74,0,3,1,57,1),(2261681,4,0,179,0,1,0),(2333706,14,0,489,0,1,0),(2663279,19,1,1474,0,1,0),(2824207,29,1,158,0,2,0),(2852666,9,1,274,0,274,0)],
  [(432909,19,0,151,0,1,0),(477761,39,0,584,0,1,0),(1003249,9,1,131,0,131,0),(1068406,74,0,123,0,1,1),(1100658,9,1,274,0,274,0),(1129036,19,1,107,0,107,0),(1312881,24,0,4895,0,1,0),(1640536,49,1,131,0,131,0),(2537030,29,0,3,0,11,1),(2682103,19,1,11,0,1,0),(3115194,29,0,13861,0,1,0),(3472066,9,0,386,0,1,0),(3547055,19,1,11,0,1,0)],
  [(282898,19,0,151,0,1,0),(603767,49,1,415,0,415,1),(1171121,9,0,314,0,1,0),(1468451,29,1,7502,0,11,0),(2573313,29,0,11,1,11,1),(2809828,49,0,202,0,1,1),(2902136,29,0,11,1,11,1),(3282686,9,0,197,0,1,0)],
  [(261641,39,0,17978,0,1,0),(478823,29,1,186,0,62,0),(602600,29,0,66,0,1,1),(796479,29,0,298,0,1,1),(965449,89,1,6534,0,1,0),(1379008,39,1,2332,0,1,0),(1418657,29,0,66,0,1,1),(1449120,9,1,167,0,167,0),(1597522,9,1,43942,0,346,0),(1775547,29,1,13098,0,1,0),(2520388,4,0,131,0,1,0),(2817565,19,1,11,0,1,0),(3154278,29,1,3441,0,1,0),(3536579,34,0,287,0,53,0),(3619086,29,0,66,0,1,1)],
  [(172041,49,1,415,0,415,1),(354920,59,1,444,0,1,0),(799709,29,1,79,0,1,0),(1057208,24,0,1199,0,1,0),(1093387,69,1,139573,0,1,1),(1398226,49,1,358,0,179,1),(1555585,54,0,1,1,61,1),(1982460,64,0,1,0,559,1),(2595796,69,0,707,0,1,1),(2605079,14,1,179,0,1,0),(2767081,69,0,1582,1,1582,1),(2971831,54,1,517,0,517,1),(3136736,79,1,176,0,1,0),(3181481,19,1,11,0,1,0),(3585228,19,1,107,0,107,0)],
  [(110118,9,0,278,0,1,0),(312547,69,0,2,0,199,1),(599735,74,0,57,0,25,1),(810686,14,0,181,0,1,0),(843072,19,1,596,0,298,1),(1607438,44,0,12231,0,1,0),(1980306,19,1,11,0,1,0),(2015347,14,0,573,0,1,0),(2451315,19,1,11,0,1,0),(2966261,9,1,131,0,131,0),(3198922,74,0,201,0,1,1)],
  [(62290,29,1,22,0,1,0),(271229,19,0,3058,0,1,0),(754171,24,0,43055,0,1,0),(919088,24,0,1199,0,1,0),(1111377,39,0,102608,0,1,0),(1269424,19,0,46,0,11,0),(2162281,44,1,603,0,1,0),(2330006,4,0,199,0,1,0),(2411739,19,1,5612,0,2806,0),(2546013,29,1,22,0,1,0),(2606353,4,0,179,0,1,0),(3560062,34,0,6391,0,1,0)],
  [(311858,19,0,46,0,11,0),(752429,4,0,167,0,1,0),(780395,74,0,1,1,15,1),(794112,19,1,124844,0,92,0),(955324,59,0,2,0,111,1),(1725870,29,1,121,0,11,0),(2577408,4,0,151,0,1,0),(3127025,19,1,2116,0,1058,0),(3264924,79,1,54784,0,107,0),(3351036,79,0,128,1,49408,1)],
  [(298862,19,0,30038,0,1,0),(414833,74,0,3,1,237,1),(1049071,44,0,3,0,61,1),(1179877,29,0,3,0,11,1),(1344063,9,0,278,0,1,0),(1704453,14,1,173,0,173,0),(1843040,9,1,167,0,167,0),(2015485,4,0,139,0,1,0),(2320824,19,0,46,0,11,0),(2391978,29,0,3,0,11,1),(2454081,14,1,137,0,1,0),(2461102,19,0,1058,0,139,0),(2524787,74,0,3,1,15,1),(2539513,9,0,179,0,1,0),(2568731,19,0,46,0,11,0),(2796775,4,0,163,0,1,0),(3013812,69,1,259,0,259,0),(3493339,74,1,2685,0,179,1),(3568216,19,1,16468,0,92,0)],
  [(69286,19,0,578036,0,1,0),(1176667,49,1,415,0,415,1),(1540594,29,0,11,1,11,1),(2349254,59,0,3,1,444,1),(2405507,19,0,46,0,11,0),(2480038,29,0,11,1,649,1),(2536648,4,0,347,0,1,0),(2689592,19,1,167,0,1,0),(2762138,19,0,46,0,11,0),(3533325,9,1,16459,0,1,0),(3540592,19,1,9476,0,92,0)],
  [(1148485,19,0,46,0,11,0),(1345738,89,1,2889,0,1,0),(1905555,24,0,191,0,1,0),(2005072,29,0,66,0,1,1),(2175330,29,0,66,0,1,1),(2354017,44,0,111,0,1,1),(2378054,19,0,46,0,11,0),(2402121,59,0,2,1,852,1),(2760610,44,1,31,0,1,0),(2815040,19,0,46,0,11,0),(2917305,19,1,13708,0,46,0)],
  [(59964,29,0,186,1,186,1),(338022,19,0,151,0,1,0),(571196,64,1,10349,0,79,0),(670053,24,0,28055,0,1,0),(1261791,74,0,25,0,141,1),(1590612,54,1,139,0,139,0),(1857521,29,0,869,0,1,0),(2456554,69,0,7,1,658,1),(2493941,29,1,222,0,111,0),(2558413,19,0,5566,0,1,0),(2799499,34,0,2471357,0,1,0),(2875147,19,1,737,0,1,0),(2979738,59,0,1,1,31,1),(3080386,54,1,4087,0,61,1),(3572204,74,0,1,1,5,1)],
  [(211610,19,0,46,0,11,0),(489602,19,0,46,0,11,0),(620181,14,0,181,0,1,0),(861554,74,0,3,1,15,1),(947597,69,1,82,0,1,0),(1080250,44,1,183,0,1,0),(1202456,14,0,573,0,1,0),(1432784,89,1,33,0,11,0),(1548879,34,0,917,0,1,0),(1747073,9,1,151,0,1,0),(2255397,74,0,15,1,75,1),(2302656,74,1,465,0,31,1),(2549133,44,1,80907,0,1,1),(2592165,49,0,635,0,2,0),(2861345,19,0,8492,0,1,0),(3193763,59,0,1,0,786,1),(3347342,19,0,3818,0,1,0),(3553288,54,1,151,0,1,0),(3601360,64,1,923,0,1,0)],
  [(179337,49,0,1,0,41,1),(626104,9,0,314,0,1,0),(1600993,44,1,183,0,1,0),(2316035,44,0,61,0,27,0),(2690451,54,1,121,0,121,0),(3539486,54,0,1903,1,1903,1)],
  [(55988,29,1,22,0,11,0),(238813,19,1,11,0,1,0),(391029,34,0,407,0,1,0),(433270,74,0,3,1,57,1),(783022,29,1,22,0,11,0),(892049,29,1,358,0,1,0),(1456325,74,1,1767,0,1,0),(1576028,9,0,179,0,1,0),(2544159,9,1,274,0,274,0),(2984436,44,0,131,0,1,0),(3296329,19,1,11,0,1,0),(3487430,34,1,110011,0,11,0)],
  [(283310,29,1,22,0,1,0),(415189,19,0,92852,0,1,0),(536140,34,1,1099,0,157,0),(816356,9,1,151,0,1,0),(901694,64,1,403,0,1,0),(1291916,19,1,11,0,1,0),(2868533,59,1,978,0,489,1),(3305092,19,1,11,0,1,0)],
  [(182498,49,1,134,0,67,0),(1038499,19,1,2116,0,1058,1),(1168846,69,0,137,0,1,0),(1170438,19,1,11,0,1,0),(1497665,29,0,942,0,1,1),(1822436,74,0,591,0,1,0),(3129365,44,1,183,0,1,0),(3592597,49,1,134,0,67,0)],
  [(181927,14,0,139,0,1,0),(540502,34,0,1903,0,1,0),(702752,29,0,6,0,109,1),(818499,34,1,8897,0,217,0),(1060440,19,1,5612,0,2806,1),(1455352,9,1,149,0,149,0),(1627974,54,0,2123,0,1,1),(2594766,34,0,1393,0,1,0),(2595173,74,1,36613,0,1,0),(3382870,14,1,193,0,1,0),(3446974,29,0,3,0,11,1)],
  [(55102,49,1,905,0,905,1),(248344,9,0,278,0,1,0),(426462,14,1,151,0,1,0),(467816,29,0,11,1,11,1),(655781,44,1,183,0,1,0),(1274594,19,1,11,0,1,0),(2257695,34,1,2101,0,1,0),(2281270,19,1,11,0,1,0),(2434994,14,1,179,0,1,0),(2545881,29,0,11,1,11,1),(3067386,24,0,695,0,1,0),(3169134,24,0,695,0,1,0)],
  [(21887,54,1,67,0,67,0),(397628,29,0,66,0,1,1),(749940,49,1,131,0,131,0),(817360,9,1,27886,0,382,0),(1207814,24,0,167,0,1,0),(1743119,29,1,3441,0,1,0),(1816350,74,0,3477,0,1,0),(1912559,29,0,66,0,1,1),(2146502,74,0,15,0,19,1),(2160133,69,0,100394,0,1,0),(2166431,49,0,15875,0,1,0),(2314890,34,1,1099,0,157,0),(2568162,19,0,2116,0,107,0),(2764271,49,1,134,0,67,0)]
]
private def certChunk14 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(127728,29,1,1146,0,191,1),(502953,29,1,166,0,1,0),(517748,29,1,139,0,1,1),(747258,29,1,978,0,1,0),(984833,19,1,13708,0,46,1),(1092949,24,0,191,0,1,0),(1138379,34,1,163,0,1,0),(1576355,24,0,815,0,1,0),(1588018,19,1,334,0,1,0),(1748382,9,1,274,0,274,0),(1765541,19,1,11,0,1,0),(2119816,29,0,186,1,186,1),(3100543,49,1,158,0,1,0),(3137867,14,0,167,0,1,0),(3384686,19,1,11,0,1,0),(3483040,19,0,3818,0,1,0),(3567671,19,1,11,0,1,0),(3581123,74,0,3,0,19,1)],
  [(53774,44,0,183,0,1,1),(172788,19,1,11,0,1,0),(430230,9,0,386,0,1,0),(884016,59,0,1,0,1524,1),(925370,59,0,79,1,158,1),(981089,74,0,3,0,95,1),(1371241,74,1,95,0,1,0),(1476958,14,0,447,0,1,0),(1927533,64,0,1,0,559,1),(1930930,39,0,171872,0,1,0),(2054240,74,1,57,0,3,0),(3130897,19,1,11,0,1,0),(3548155,74,1,19,0,19,0),(3632998,9,1,346,0,346,0)],
  [(107614,9,1,2831,0,149,0),(163228,29,0,1,0,111,1),(639063,19,1,5612,0,92,0),(1183135,9,1,6574,0,346,0),(1391092,44,0,3,1,981,1),(1599660,59,0,1,0,93,1),(1944493,64,0,559,0,1,1),(2317302,19,0,46,0,11,0),(2562097,9,1,5206,0,274,0),(2564505,19,0,46,0,11,0),(2628231,24,0,1199,0,1,0),(2820742,24,0,671,0,1,0),(3042927,54,0,11,0,61,1),(3393301,79,1,212,0,53,0),(3545684,64,1,43,0,1,0)],
  [(135315,19,0,46,0,11,0),(157288,79,1,376,0,47,0),(186169,34,0,917,0,1,0),(201525,79,1,496,0,124,0),(366898,19,0,46,0,11,0),(384413,34,0,37,0,31,0),(1109800,49,0,1510,1,1510,1),(1556551,79,1,33616,0,1,0),(1598723,4,0,179,0,1,0),(1643982,64,0,3007,0,1,0),(2037878,39,0,584,0,1,0),(2368216,19,0,46,0,11,0),(2606479,74,0,3,1,15,1),(2828319,29,1,803,0,803,1),(2865053,19,0,3818,0,1,0),(2922861,69,0,7,1,658,1),(3501200,19,1,131,0,1,0),(3642126,14,1,17313,0,597,0)],
  [(32840,9,1,6574,0,346,0),(450084,49,0,1,0,41,1),(845605,4,0,163,0,1,0),(1247911,14,0,573,0,1,0),(1455745,34,0,781,0,1,0),(2164772,34,1,4543,0,11,0),(2221270,19,0,46,0,11,0),(2415118,29,0,3,0,11,1),(2545395,19,0,8924,0,107,1),(2562862,64,1,87971,0,1,0),(2642470,69,1,1337,0,1337,1),(3377395,29,0,5766,0,1,1),(3468791,19,0,46,0,11,0),(3498976,49,1,905,0,905,1),(3601754,19,1,12604,0,92,0)],
  [(71298,14,0,573,0,1,0),(130918,19,1,9476,0,46,0),(223597,19,1,366068,0,46,0),(497947,79,0,310738,0,127,0),(904567,34,1,8897,0,217,0),(1101858,19,1,12604,0,92,0),(1270697,34,0,869,0,287,0),(1898489,34,0,8897,0,11,0),(2093709,69,1,109,0,109,0),(2638687,29,1,2398,0,11,0),(2924621,29,1,1441,0,11,0),(3084344,64,1,43,0,1,0),(3236872,19,0,46,0,11,0)],
  [(206029,29,0,66,0,1,1),(260358,29,0,66,0,1,1),(642828,29,0,66,0,1,1),(712342,19,0,5566,0,1,0),(811992,19,0,163,0,46,0),(1484105,4,0,199,0,1,0),(1593968,44,1,603,0,1,0),(1677548,19,0,46,0,11,0),(2130825,19,0,1177,0,1,0),(2312801,49,0,1510,1,1510,1),(2678837,14,1,471,0,471,0),(2932217,24,0,815,0,1,0),(3036203,39,0,2222,0,1,0),(3148334,29,1,314,0,2,0),(3154656,29,0,66,0,1,1),(3453245,19,0,3818,0,1,0),(3562915,19,0,46,0,11,0)],
  [(597901,19,0,151,0,1,0),(870295,24,0,167,0,1,0),(2044985,19,1,8924,0,8924,0),(2248241,29,0,186,1,186,1),(2677221,54,1,61,0,1,0),(2796174,19,0,46,0,11,0),(3187409,29,1,358,0,179,0),(3220002,14,1,179,0,1,0),(3540654,19,0,46,0,11,0)],
  [(642867,49,0,1,0,41,1),(651233,74,0,1,1,5,1),(998799,9,0,278,0,1,0),(1141461,74,0,3,1,15,1),(1148771,19,1,9476,0,46,0),(1253404,19,1,5612,0,92,0),(1610904,34,0,3127,0,1,0),(1844210,49,1,358,0,179,1),(2040582,49,0,202,0,1,1),(2107886,74,0,5,1,75,1),(2246466,49,1,415,0,415,1),(2332318,19,0,46,0,11,0),(2714392,19,0,46,0,11,0),(2902710,64,0,1,0,1391,1),(3066282,19,0,46,0,11,0)],
  [(61421,29,1,22,0,11,0),(768815,19,1,2116,0,92,0),(907475,29,1,22,0,11,0),(1033307,24,0,815,0,1,0),(1110364,9,0,278,0,1,0),(1254476,29,0,543,0,1,1),(1920770,19,1,2116,0,92,0),(2507496,19,0,46,0,11,0),(2877778,19,0,46,0,11,0),(3050943,9,0,278,0,1,0)],
  [(236889,9,1,3173,0,167,0),(253902,49,0,1,0,41,1),(256387,74,0,5,1,25,1),(281049,14,1,131,0,131,0),(409180,29,0,1,0,111,1),(492136,29,1,109,0,1,0),(672297,34,1,1829,0,1,0),(774245,89,1,11,0,11,0),(1469129,9,1,5206,0,274,0),(1654446,14,0,573,0,1,0),(1920028,14,1,313,0,313,0),(2338963,44,0,15531,0,1,0),(3253953,34,1,803,0,11,0),(3402850,29,1,30414,0,1,0),(3549800,19,0,4,0,11,1),(3625016,74,0,1,1,15,1)],
  [(57735,19,0,1177,0,1,0),(303509,19,0,4,0,163,1),(313463,19,0,4,0,11,1),(889709,19,0,388,0,11,0),(1515445,59,1,111,0,3,0),(1572969,29,0,222,1,222,1),(1852197,19,0,398,0,1,0),(2027200,29,1,906,0,302,0),(2094285,34,1,3869,0,1,0),(2184542,29,0,16761,0,1,0),(2366756,19,0,4,0,11,1),(2409673,89,1,201,0,1,0),(2639378,14,0,489,0,1,0),(2813032,79,1,40016,0,41,1),(2874027,29,1,121,0,11,0),(3088203,64,0,559,0,137,1),(3315050,39,1,382,0,1,0),(3380288,89,1,1002,0,2,0),(3560155,69,1,262,0,1,0)],
  [(105663,29,0,158,1,158,1),(496746,59,1,267,0,267,0),(515150,74,0,3,0,47,1),(857898,19,1,412,0,412,0),(1797851,39,1,2332,0,1,0),(1900461,24,0,671,0,1,0),(2148980,9,0,314,0,1,0),(2393745,19,0,19588,0,1,0),(2850061,29,0,3,0,11,1),(2917254,19,0,484,0,1,1),(3320594,19,0,4,0,163,1),(3507391,19,1,716,0,716,0)],
  [(429191,14,1,151,0,1,0),(559429,14,0,181,0,1,0),(775375,99,1,6250,0,625,0),(1354951,14,0,573,0,1,0),(1396563,34,0,1393,0,1,0),(1605317,14,1,179,0,1,0),(2208618,29,1,191,0,1,0),(2633185,19,1,14396,0,14396,0),(2977842,29,0,11,1,11,1),(3139482,74,0,1,1,15,1),(3489777,39,0,19928,0,1,0)],
  [(25236,29,0,1826,0,1,0),(524376,4,0,191,0,1,0),(780785,29,1,249,0,83,0),(783164,19,0,332,0,1,1),(916937,44,0,1,1,591,1),(1224302,29,0,66,0,1,1),(1405521,19,0,4,0,11,1),(1434270,29,0,66,0,1,1),(1632190,4,0,163,0,1,0),(2188997,64,0,1,0,559,1),(2193254,64,0,13,0,43,1),(2195327,29,0,66,0,1,1),(2592002,14,1,179,0,1,0),(2604128,29,1,222,0,1,0),(3105423,19,0,46492,0,1,0),(3267222,4,0,139,0,1,0),(3478008,19,0,19588,0,1,0),(3593017,54,0,1,1,61,1)],
  [(259267,29,1,222,0,111,0),(753180,19,0,4,0,11,1),(1517614,14,1,193,0,1,0),(1571435,19,0,332,0,1,1),(1812442,9,0,314,0,1,0),(1829470,49,0,1,0,139,1),(1982021,99,0,692,0,1,0),(2023224,49,0,1,0,41,1),(2071957,84,1,5611,0,1,0),(2079214,4,0,179,0,1,0),(2081329,34,0,1043,0,11,0),(2595612,34,1,3157,0,287,0),(2827152,49,0,1,0,41,1),(2903008,49,1,134,0,67,0),(2942784,29,0,186,1,186,1),(3306550,19,0,332,0,1,1),(3551757,89,0,978,0,1,0),(3556980,74,0,417,0,1,1)],
  [(38588,74,0,591,0,1,0),(399983,4,0,163,0,1,0),(480458,14,1,151,0,1,0),(1185049,54,0,157,1,157,1),(1262126,64,1,43,0,1,0),(1610851,49,1,8150,0,163,0),(1775661,74,1,1005,0,1,0),(1798249,14,0,447,0,1,0),(2255684,19,0,484,0,1,1),(2423641,34,0,407,0,1,0),(2561441,9,1,2831,0,149,0),(2766233,14,1,597,0,597,0),(2829073,24,0,1199,0,1,0),(3107868,19,0,332,0,1,1),(3361458,79,1,248,0,248,0)],
  [(630960,69,1,7511,0,29,0),(1937748,89,0,33,0,1,1),(2035510,14,0,573,0,1,0),(2216469,44,0,20679,0,1,0),(2889999,64,1,57577,0,1339,1),(3392784,19,0,7442,0,139,0),(3429031,19,0,4,0,11,1),(3568690,69,1,1682,0,1682,0)],
  [(102206,9,1,2831,0,149,0),(480369,29,1,22,0,11,0),(1490474,79,0,638,0,1,1),(1829109,29,0,166,0,1,1),(1943704,19,0,332,0,1,1),(1953822,14,1,151,0,1,0),(2717733,39,1,104668,0,1,0),(2799617,4,0,151,0,1,0),(3043399,29,1,15438,0,1,0),(3169840,54,0,1133,0,1,0),(3179522,54,1,103,0,103,0)],
  [(892,49,1,42745,0,83,1),(75470,49,1,134,0,67,0),(261694,9,0,197,0,1,0),(404862,59,1,1788,0,447,0),(1781151,49,0,202,0,1,1),(1833797,44,1,303,0,1,0),(1888063,19,0,4,0,67,1),(2359298,29,0,1,0,111,1),(3345781,59,1,327,0,3,0)]
]
private def certChunk15 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(82903,69,0,994,0,41,0),(150814,14,0,489,0,1,0),(573137,14,0,447,0,1,0),(1116098,74,0,1,1,5,1),(1169699,19,0,151,0,1,0),(1501129,74,0,15,0,53,1),(1929839,49,1,158,0,1,0),(2548636,49,0,202,0,1,1),(2834736,44,1,33777,0,27,0),(3121417,49,1,134,0,67,0),(3150557,54,0,1133,0,1,0),(3173747,39,0,584,0,1,0),(3574773,29,0,2,0,83,1),(3629570,19,0,274,0,1,1)],
  [(111314,49,1,173,0,173,1),(204258,19,0,236,0,1,1),(566813,19,0,236,0,1,1),(607340,19,0,122,0,1,1),(647737,29,0,3,0,11,1),(687781,19,0,4,0,67,1),(1136948,19,1,278,0,139,1),(1625916,49,0,1,0,139,1),(1637979,29,0,3,0,11,1),(2030585,74,1,3685,0,1,1),(2184745,29,0,3,0,11,1),(2930564,49,1,134,0,67,0)],
  [(275755,29,0,4378,0,1,0),(401991,29,0,11,1,11,1),(1097774,29,1,242,0,11,1),(1936693,14,1,179,0,1,0),(2101282,19,0,4,0,67,1),(2287725,39,0,8384,0,1,0),(2351150,9,1,23711,0,131,0),(3101743,29,1,803,0,11,0),(3415127,19,1,412,0,1,0),(3466762,14,0,489,0,1,0)],
  [(221990,29,0,173,0,1,0),(394353,19,0,4,0,67,1),(456411,29,0,66,0,1,1),(472292,54,0,67,1,67,1),(739469,29,1,186,0,62,0),(1103948,29,0,66,0,1,1),(1302898,44,0,1891,0,1,0),(1450001,74,1,465,0,1,0),(1857968,19,0,4,0,67,1),(1982185,19,0,122,0,1,1),(2068384,29,0,869,0,1,0),(2315444,9,0,314,0,1,0),(2481629,49,1,134,0,67,0),(2547599,19,0,4,0,67,1),(3288597,69,0,49679,0,1,0)],
  [(43565,19,0,122,0,1,1),(612955,34,0,1393,0,1,0),(659029,9,0,314,0,1,0),(721374,64,0,1391,0,1,1),(959026,14,1,471,0,471,0),(1034428,14,1,179,0,1,0),(1299179,4,0,179,0,1,0),(1879665,19,0,122,0,1,1),(1883848,79,0,1016,0,11,0),(1887635,74,1,2355,0,471,0),(2343941,4,0,191,0,1,0),(2800811,19,0,151,0,1,0),(3112573,9,1,149,0,149,0),(3152308,19,0,122,0,1,1),(3348815,14,1,597,0,597,0)],
  [(235691,29,0,5973,0,1,0),(1284877,24,0,815,0,1,0),(1565551,69,1,71722,0,763,0),(2592617,44,1,327,0,1,0),(2598950,19,0,151,0,1,0),(2742247,9,1,274,0,274,0),(3064862,14,1,179,0,1,0),(3322703,24,0,815,0,1,0),(3617468,34,1,803,0,11,0),(3641129,54,0,197,0,1,1)],
  [(328149,49,0,685,0,1,0),(455495,39,0,7526,0,1,0),(569823,19,0,1,0,107,1),(627364,59,0,1002,0,1,0),(932555,54,1,59,0,59,0),(1093289,39,0,1793,0,1,0),(1571336,14,0,139,0,1,0),(1720100,9,1,167,0,167,0),(2095376,39,1,772,0,1,0),(2299163,9,1,346,0,346,0),(3028805,24,0,156215,0,1,0),(3104336,29,1,66,0,1,0),(3115121,14,1,151,0,1,0)],
  [(160182,14,1,173,0,173,0),(277400,19,1,1837,0,1,0),(457403,54,1,121,0,121,0),(470486,4,0,163,0,1,0),(1397555,54,0,1,0,179,1),(1548152,9,0,278,0,1,0),(1618075,29,1,13002,0,1,0),(1673653,44,0,2727,0,1,0),(1740104,19,0,122,0,1,1),(1797122,19,0,236,0,1,1),(2280798,74,0,5,1,75,1),(2303909,29,0,73,1,73,1),(2454435,19,0,4,0,67,1),(2515428,94,1,11,0,11,0),(2889895,4,0,163,0,1,0),(3183705,29,1,22,0,11,0)],
  [(252051,64,1,5363,0,1,1),(501109,14,1,193,0,1,0),(1208867,29,1,341,0,1,0),(1321859,9,0,386,0,1,0),(1325159,29,1,22,0,1,0),(1531230,34,0,917,0,1,0),(1940719,9,1,274,0,274,0),(2373869,79,1,53,0,1,0),(2473519,29,0,1,0,111,1),(2703377,29,0,62,1,62,1),(2721199,44,0,1,0,303,1),(2816743,64,0,1,1,403,1),(3375801,29,1,22,0,1,0),(3417598,64,1,43,0,1,0),(3592603,34,1,70543,0,1,0)],
  [(254928,69,1,181,0,181,0),(388070,74,1,235,0,1,0),(539773,14,1,17313,0,597,0),(635220,64,0,1,0,871,1),(912756,29,0,11222,0,1,0),(2487254,54,0,89,0,1,1),(2557275,24,0,191,0,1,0),(2901227,14,1,26941,0,929,0),(3020643,39,0,584,0,1,0),(3038685,29,0,222,1,222,1),(3207974,19,0,236,0,11,0),(3254932,4,0,151,0,1,0)],
  [(192138,44,1,909,0,303,0),(245587,19,0,14857,0,1,0),(250032,49,1,358,0,179,1),(677206,29,0,393,1,393,1),(925648,29,0,3,0,11,1),(2623487,9,1,131,0,131,0),(2811675,14,0,181,0,1,0),(3208222,79,0,98512,0,1,0),(3263057,49,1,226,0,2,0),(3285945,29,1,139,0,1,1),(3481998,19,0,388,0,11,0),(3498729,14,0,489,0,1,0)],
  [(174724,49,1,34225,0,34225,1),(183241,29,0,4378,0,1,0),(439667,9,1,131,0,131,0),(875498,14,0,447,0,1,0),(990196,4,0,199,0,1,0),(1125017,9,0,197,0,1,0),(1198612,14,1,131,0,131,0),(1622382,29,0,11,1,11,1),(1630724,74,0,3551,0,1,0),(2087422,24,0,24335,0,1,0)],
  [(24266,34,0,5609,0,1,0),(417416,14,0,489,0,1,0),(898046,29,0,66,0,1,1),(1595377,44,1,56547,0,1,0),(2089858,44,0,303,0,1,1),(2339118,9,0,314,0,1,0),(2777963,24,0,2759,0,1,0),(2943812,14,1,151,0,1,0)],
  [(1136886,74,0,3,0,55,1),(1958576,29,1,1146,0,191,1),(2365431,9,0,278,0,1,0),(2368127,9,0,303686,0,1,0),(2543696,74,0,66155,0,1,0),(2547587,29,1,803,0,803,1),(2712967,59,1,556,0,278,0),(2816554,74,0,249,1,1245,1),(2972836,29,1,1199,0,11,1),(3144771,49,0,202,0,1,1),(3235387,74,1,2325,0,31,0),(3626277,74,1,4175,0,835,1)],
  [(83319,34,1,1337,0,191,0),(121474,49,0,635,0,2,0),(1291761,34,0,824839,0,1,0),(1292350,74,0,1,1,785,1),(1379805,74,1,465,0,1,0),(1450927,14,1,151,0,1,0),(1731186,59,0,244,0,1,1),(2012151,24,0,1991,0,1,0),(2185731,4,0,131,0,1,0),(2476120,59,1,72861,0,3,1),(2823085,24,0,167,0,1,0)],
  [(139067,4,0,139,0,1,0),(322359,49,0,685,0,1,0),(569770,4,0,167,0,1,0),(969623,74,1,339,0,3,0),(1097302,74,1,1005,0,201,1),(1181602,14,0,139,0,1,0),(1290473,19,0,24053,0,1,0),(1512360,34,1,197,0,1,0),(1954882,29,0,249,1,249,1),(2155466,29,0,173,0,1,0)],
  [(7916,9,1,167,0,167,0),(199290,29,1,22,0,11,0),(534171,74,0,15,1,11175,1),(2112888,14,1,137,0,1,0),(2208864,79,1,496,0,1,0),(2852925,79,0,1,0,116,1),(3211237,89,0,61,1,122,1),(3304620,59,0,3,0,109,1),(3332310,29,0,10758,0,1,0),(3394179,74,1,55,0,55,0)],
  [(111970,14,1,12283,0,173,0),(380998,19,1,11,0,1,0),(660465,54,0,1,0,89,1),(988760,49,0,1510,1,1510,1),(2255723,29,1,22,0,1,0),(2789514,19,1,11,0,1,0),(2904621,69,0,137,0,1,0),(3013598,39,0,584,0,1,0),(3516738,29,1,537,0,537,0)],
  [(235362,49,1,226,0,2,0),(531672,29,0,16761,0,1,0),(558203,19,1,236599,0,1,0),(585109,19,1,11,0,1,0),(765025,19,1,11,0,1,0),(781072,34,1,4543,0,11,0),(838965,34,0,407,0,1,0),(1530727,64,0,559,0,1,1),(1656200,54,0,1,0,89,1),(1796462,19,1,6908,0,1,0),(2013616,19,1,20437,0,107,0),(3090194,19,1,11,0,1,0),(3375555,24,0,3503,0,1,0),(3522294,9,0,278,0,1,0)],
  [(708574,14,1,471,0,471,0),(733547,29,0,6,0,109,1),(1710459,29,1,186,0,186,0),(1829100,14,1,42387,0,597,0),(2109812,74,1,19,0,1,0),(2600993,54,1,517,0,517,0),(3028123,49,1,9983,0,67,0),(3049033,39,1,34768,0,16,0),(3088150,74,0,271707,0,95,0),(3422301,34,0,581,0,31,0),(3606129,14,0,167,0,1,0)]
]
private def certChunk16 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(55710,19,1,83,0,83,0),(62601,29,0,11,1,11,1),(536365,19,1,11,0,1,0),(578672,14,0,181,0,1,0),(838406,14,1,347,0,1,0),(1187005,74,1,57,0,3,0),(1382032,69,1,262,0,1,0),(1548327,14,0,447,0,1,0),(1649571,9,1,11023,0,1,0),(1796006,49,1,6550,0,131,0),(1948722,19,1,107,0,107,0),(2095167,14,0,139,0,1,0),(2508116,29,1,597,0,1,0),(3134796,19,1,11,0,1,0)],
  [(90775,29,0,66,0,1,1),(415154,4,0,139,0,1,0),(450864,29,0,298,0,1,1),(625394,54,1,67,0,67,0),(635993,74,1,857375,0,1,0),(653418,9,0,179,0,1,0),(921047,34,0,6391,0,1,0),(1377621,29,0,66,0,1,1),(1452821,64,0,40807,0,1,1),(1643320,4,0,199,0,1,0),(1802031,39,0,179,0,16,0),(1922423,19,1,2101,0,1,0),(1980817,29,0,66,0,1,1),(2539742,9,1,151,0,1,0),(2683336,19,1,107,0,107,0)],
  [(152978,24,0,167,0,1,0),(395328,24,0,815,0,1,0),(549054,19,1,11,0,1,0),(1367257,4,0,167,0,1,0),(1368868,14,0,181,0,1,0),(1429340,19,1,2101,0,1,0),(1575332,19,1,1474,0,1,0),(1589553,44,1,31,0,1,0),(1805241,44,1,603,0,1,0),(2235038,74,0,3477,0,1,0),(2383618,29,0,869,0,1,0),(2485759,29,0,186,1,186,1),(2612184,64,1,1591,0,37,1),(2702678,19,1,11,0,1,0),(3593238,19,1,1474,0,1,0),(3619727,74,0,3,0,19,1)],
  [(402547,9,0,197,0,1,0),(561067,49,0,1,0,41,1),(936708,19,1,11,0,1,0),(1100387,64,0,40807,0,1,1),(1122023,34,0,22201,0,1,0),(1378237,4,0,139,0,1,0),(1496631,34,0,371,0,139,0),(1702397,59,1,37,0,1,0),(1751201,14,0,769,0,1,0),(1837750,54,0,59,1,59,1),(1885480,9,1,346,0,346,0),(2970251,9,1,274,0,274,0),(3221114,79,0,11,0,64,1),(3469413,14,1,193,0,1,0)],
  [(2663,54,1,167,0,167,0),(89378,19,1,11,0,1,0),(326482,69,1,5858,0,2,0),(852424,49,1,173,0,173,1),(973172,29,0,249,1,249,1),(1047047,9,1,167,0,167,0),(1073846,34,1,7831,0,191,0),(1108043,29,1,37,0,1,0),(1147576,14,1,1059,0,1059,0),(1229548,49,1,226,0,2,0),(1332123,9,1,14279,0,131,0),(1389240,39,0,584,0,1,0),(1667263,19,1,163,0,1,0),(1739357,14,0,181,0,1,0),(1905982,34,1,3157,0,287,0),(1910272,64,0,533,0,43,0),(2199426,29,1,66,0,1,0),(2301228,44,1,447,0,1,0),(2634473,49,0,5558510,0,1,0),(2684669,29,1,3894,0,1,0),(3086480,74,0,591,0,1,0),(3275157,74,0,95,0,3,1),(3378345,14,1,137,0,1,0),(3402038,39,1,382,0,1,0)],
  [(5864,29,1,22,0,11,0),(55631,74,1,19,0,1,0),(789840,29,1,474,0,1,0),(1138633,19,1,107,0,107,0),(1207413,19,1,524,0,1,0),(1267699,4,0,151,0,1,0),(1273031,29,1,22,0,11,0),(1501604,69,1,262,0,1,0),(2265501,74,1,2869,0,1,0),(2662705,29,1,22,0,11,0),(2695502,44,0,3,1,981,1),(2710508,74,1,95,0,1,0),(3461564,39,0,2222,0,1,0)],
  [(1108613,34,0,1991,0,287,0),(1151452,49,1,38645,0,131,0),(1405042,39,0,584,0,1,0),(2305374,64,1,179,0,1,0),(2430246,44,0,2727,0,1,0),(2658548,34,0,1393,0,1,0),(3329636,59,0,471,0,1,0),(3419549,99,1,13250,0,125,0),(3474969,14,0,167,0,1,0),(3611987,19,1,99532,0,1,0)],
  [(165456,14,1,193,0,1,0),(1040842,29,0,66,0,1,1),(1361847,34,0,1903,0,1,0),(1699426,9,0,314,0,1,0),(1736325,29,0,83,0,62,0),(1931340,59,0,109,1,218,1),(2151798,19,1,262,0,1,1),(3346115,9,0,278,0,1,0),(3591398,14,0,139,0,1,0),(3591698,29,0,66,0,1,1)],
  [(235219,14,0,139,0,1,0),(1231787,29,1,222,0,111,0),(1503472,19,0,1,0,122,1),(1994924,4,0,139,0,1,0),(2570780,29,0,111,0,11,1),(2637440,49,1,158,0,1,0),(2713277,34,1,6413,0,11,0),(2948476,4,0,179,0,1,0)],
  [(9296,94,0,1639,0,1,1),(114065,69,1,3781,0,1,0),(155924,4,0,167,0,1,0),(160884,89,1,13761,0,11,1),(290444,9,1,131,0,131,0),(717429,44,1,2187,0,1,0),(993160,49,0,346,0,25,1),(1416894,59,1,573,0,1,0),(1487058,74,1,1905,0,1,0),(1964477,19,0,1,0,103,1),(2216682,19,0,151,0,1,0),(2269369,14,1,137,0,1,0),(2457967,4,0,191,0,1,0),(2876808,4,0,199,0,1,0),(2953487,9,1,274,0,274,0),(2962471,19,0,151,0,1,0),(3059472,34,1,163,0,1,0),(3108229,44,0,109251,0,1,0),(3429322,29,1,242,0,11,0)],
  [(281471,69,1,13433,0,101,0),(431885,9,0,179,0,1,0),(791408,14,1,137,0,1,0),(966364,29,0,5329,0,222,1),(1442475,29,1,822,0,1,0),(1821634,49,0,1,0,41,1),(1985437,19,0,1,0,236,1),(2197262,44,0,131,0,1,0),(2255914,4,0,151,0,1,0),(2338446,19,1,6527,0,1,0),(2491327,14,1,597,0,597,0),(2572050,29,1,22,0,11,0),(3086017,19,1,181,0,1,0),(3169666,49,0,202,0,1,1),(3194424,9,1,382,0,382,0),(3541649,14,1,597,0,597,0)],
  [(151683,29,1,22,0,1,0),(163896,54,0,17711,0,1,0),(335347,39,0,1208,0,1,0),(340539,49,1,158,0,1,0),(432109,74,0,1,1,15,1),(1024068,54,0,1,0,71,1),(3068245,4,0,179,0,1,0),(3133217,9,0,179,0,1,0),(3260052,29,1,22,0,1,0),(3412138,19,1,314,0,1,0),(3483677,34,0,4181,0,1,0)],
  [(110076,19,0,278,0,1,1),(244458,29,0,222,1,222,1),(282570,19,0,1,0,388,1),(341120,29,1,1199,0,11,1),(494254,4,0,151,0,1,0),(536323,29,0,362,0,1,1),(875024,64,1,43,0,1,0),(944694,9,1,382,0,382,0),(974750,19,0,1,0,692,1),(1051566,14,0,23701,0,1,0),(1233709,74,0,1,0,11,1),(1471656,49,1,6550,0,131,0),(1646086,9,1,274,0,274,0),(1650453,19,0,1,0,274,1),(1746297,14,0,139,0,1,0),(1806403,24,0,9455,0,1,0),(2716650,9,1,151,0,1,0),(2799359,29,0,2,0,199,1),(2814319,19,1,428,0,1,0),(2997144,59,1,393,0,393,0),(3248502,14,0,447,0,1,0),(3328904,14,1,17313,0,597,0)],
  [(352786,9,0,386,0,1,0),(407864,14,1,151,0,1,0),(602153,19,1,428,0,1,0),(820397,74,1,141,0,141,0),(1017502,29,0,3,0,11,1),(1067731,49,0,1510,1,1510,1),(1710065,29,0,158,1,158,1),(3210093,74,1,1375,0,275,1),(3259811,34,1,1177,0,11,0),(3325383,54,0,1727,0,1,0)],
  [(119457,64,0,13,0,131,1),(238457,19,0,46,0,11,0),(712186,44,0,1,1,327,1),(786786,59,1,1524,0,1524,0),(1052546,34,1,1829,0,1,0),(1344183,29,1,22,0,1,0),(1564469,19,1,205252,0,92,0),(1920028,19,0,9062,0,1,0),(2117851,19,0,46,0,11,0),(2228323,29,0,1,0,111,1),(2400318,34,0,226350817,0,1,0),(2406601,19,0,46,0,11,0),(2618951,29,1,22,0,1,0)],
  [(71417,19,0,46,0,11,0),(110707,79,0,1,0,128,1),(312306,19,0,46,0,11,0),(400155,19,1,2116,0,1058,0),(663504,14,1,3973,0,1,0),(799873,39,1,10561,0,1,0),(977463,24,0,191,0,1,0),(1161168,59,0,6,0,109,1),(1370619,59,0,764,0,3,0),(1978240,29,1,116171,0,1,0),(2087272,44,0,3,0,101,1),(2711417,19,0,46,0,11,0),(3033804,29,0,222,1,222,1),(3171623,19,1,12604,0,6302,0),(3255354,74,0,3,1,15,1),(3480144,49,1,166,0,166,0),(3487481,64,1,403,0,1,0),(3548804,34,0,371,0,139,0)],
  [(2735,14,1,193,0,1,0),(133829,29,0,3,0,11,1),(159586,29,1,186,0,186,0),(791901,19,0,151,0,1,0),(1004894,29,1,186,0,186,0),(1006022,69,0,7,1,658,1),(1534124,69,1,11026,0,1,1),(1745813,29,0,3,0,11,1),(2143986,14,0,447,0,1,0),(3271451,49,1,410,0,1,0)],
  [(274607,59,1,1572,0,1572,0),(398222,49,1,166,0,166,0),(928852,74,1,125,0,25,0),(968668,29,0,11,1,11,1),(978121,34,1,3937,0,1,0),(1330205,29,0,11,1,11,1),(1488784,54,1,131,0,131,1),(1828885,14,1,173,0,173,0),(1833228,29,1,2802,0,1401,0),(1868388,9,1,131,0,131,0),(1897956,19,1,278,0,139,0),(2460900,19,0,46,0,11,0),(2704523,29,0,11,1,11,1),(2821596,29,0,11,1,11,1),(3052569,29,0,3,0,158,1),(3234627,44,1,81,0,27,0),(3337999,14,0,167,0,1,0)],
  [(115264,84,0,27047,0,1,0),(127820,29,0,66,0,1,1),(292548,44,1,603,0,1,0),(886428,59,1,762,0,1,0),(961615,9,1,131,0,131,0),(1053453,19,0,46,0,11,0),(1685205,19,0,46,0,11,0),(2103094,49,1,226,0,226,0),(2670726,29,1,249,0,83,0),(2714324,74,0,1,1,5,1),(2801156,74,0,3,1,15,1),(2985142,19,1,768844,0,46,0)],
  [(402926,29,0,186,1,186,1),(487471,44,0,111,0,1,1),(761503,29,0,186,1,186,1),(887414,54,0,71,0,1,1),(1311967,19,0,46,0,11,0),(1324103,19,1,167,0,1,0),(1794239,49,1,410,0,1,0),(2018123,19,0,46,0,11,0),(2214372,24,0,191,0,1,0),(2532087,9,0,386,0,1,0),(2664627,14,0,181,0,1,0),(2772031,49,1,362,0,362,0),(2810137,29,1,79,0,1,0),(2901484,9,0,197,0,1,0),(2969831,64,0,1,0,1391,1),(3036876,19,1,12604,0,6302,0),(3050054,39,0,584,0,1,0),(3106859,19,0,46,0,11,0),(3535535,29,1,242,0,11,1),(3544923,19,0,46,0,11,0),(3586806,19,1,5612,0,2806,0)]
]
private def certChunk17 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(16556,69,1,707,0,707,0),(112962,74,0,1,1,15,1),(142890,19,0,3818,0,1,0),(258388,14,0,181,0,1,0),(294249,34,0,3127,0,1,0),(391128,9,1,26069,0,131,0),(745449,24,0,815,0,1,0),(919556,19,0,46,0,11,0),(1021463,74,0,1,1,15,1),(1087999,9,1,167,0,167,0),(1539871,44,0,4619,0,1,0),(1560382,9,1,149,0,149,0),(1836219,19,0,46,0,11,0),(2126798,59,1,372,0,93,0),(2417652,69,0,7,1,658,1),(2429142,19,1,278,0,139,0),(2435733,4,0,179,0,1,0),(2758570,34,1,6109,0,149,0),(3238348,24,0,671,0,1,0),(3322901,19,1,262,0,1,0)],
  [(502515,19,0,46,0,11,0),(581681,69,0,7,1,658,1),(799273,9,1,167,0,167,0),(861071,19,0,8492,0,1,0),(1535711,29,0,73,1,73,1),(1903619,39,0,1793,0,1,0),(2049784,19,1,262,0,1,0),(2060941,14,1,471,0,471,0),(2370079,19,1,262,0,1,0),(2539490,29,1,541266,0,1,0),(2817881,29,0,978,0,1,1),(2840784,49,1,67,0,1,0),(3141370,4,0,167,0,1,0),(3215646,59,1,2883,0,31,1),(3236477,19,0,46,0,11,0),(3502647,29,0,334,1,334,1)],
  [(31869,29,1,22,0,1,0),(249163,29,1,22,0,1,0),(745488,19,1,11,0,1,0),(1937289,29,1,22,0,1,0),(2005295,89,0,9,1,81,1),(2023075,49,0,185,1,370,1),(2134230,59,1,274,0,1,0),(2200965,69,1,181,0,181,1),(2212528,44,1,183,0,1,0),(2422230,9,1,167,0,167,0),(2601260,29,1,22,0,1,0),(3482203,69,0,149,1,149,1)],
  [(299851,19,1,11,0,1,0),(413536,9,1,131,0,131,0),(415470,39,0,584,0,1,0),(506486,19,1,11,0,1,0),(602335,29,1,121,0,11,0),(756761,49,1,166,0,166,0),(845380,69,1,82,0,1,0),(1037445,19,1,11,0,1,0),(1143961,74,1,57,0,1,0),(1416561,49,1,410,0,1,0),(1635348,4,0,179,0,1,0),(1798690,24,0,6527,0,1,0),(1867264,9,1,382,0,382,0),(2272921,19,0,3818,0,1,0),(2294856,59,0,267,1,534,1),(2872905,19,0,5566,0,1,0),(3009946,49,1,67,0,1,0),(3415502,9,0,197,0,1,0),(3541727,19,1,11,0,1,0)],
  [(110476,34,1,3157,0,287,0),(271117,4,0,163,0,1,0),(352525,29,1,186,0,186,0),(679143,74,0,28785,0,1,0),(772679,54,0,2209,1,2209,1),(933446,14,0,573,0,1,0),(1170147,29,0,3,0,11,1),(1201852,14,0,489,0,1,0),(1275497,19,1,2116,0,1058,1),(1360549,64,0,1,1,67,1),(1523802,19,1,11,0,1,0),(1586365,19,0,3818,0,1,0),(2233421,9,0,386,0,1,0),(2251310,49,1,214,0,1,0),(2509317,49,1,410,0,1,0),(2527451,49,1,362,0,362,0),(2576890,39,0,113138024,0,1,0),(2582690,19,0,398,0,1,0),(2737563,34,0,37,0,31,0),(2819964,19,1,12604,0,6302,1),(3136664,69,1,259,0,259,0),(3397958,34,1,9779,0,11,0)],
  [(335984,19,0,3818,0,1,0),(370958,29,0,11,1,11,1),(553220,59,0,1002,0,1,0),(612863,19,1,5612,0,2806,1),(632575,34,0,917,0,1,0),(1118733,9,0,197,0,1,0),(1153649,74,1,475,0,95,1),(1163651,29,0,4378,0,1,0),(1353508,74,1,57,0,3,0),(2448609,64,1,403,0,1,0),(2495358,19,1,124844,0,92,1),(2807315,14,1,471,0,471,0),(2946388,19,1,2116,0,1058,1),(3178659,49,0,685,0,1,0),(3240121,19,1,2116,0,1058,1),(3400597,59,0,12,1,372,1),(3403510,29,0,3,0,274,1),(3455034,49,1,410,0,1,0)],
  [(216757,9,0,386,0,1,0),(271216,44,1,873,0,291,0),(703307,29,0,9047,0,1,0),(1263493,39,0,584,0,1,0),(1339217,29,1,597,0,199,0),(1928737,29,0,66,0,1,1),(2028676,29,0,219,0,2,1),(2188183,29,0,66,0,1,1),(2478327,74,1,19,0,1,0),(2541401,14,0,447,0,1,0),(2654434,14,1,179,0,1,0),(2704307,49,1,410,0,1,0),(2713067,24,0,671,0,1,0)],
  [(46505,69,0,7,1,658,1),(118214,29,0,453,0,1,1),(752878,19,1,11,0,1,0),(1314005,19,0,9062,0,1,0),(1567900,54,1,121,0,121,0),(1579990,19,1,11,0,1,0),(1724233,19,1,11,0,1,0),(2766682,69,1,82,0,1,0),(3055859,49,1,226,0,226,0),(3342343,69,1,109,0,109,0),(3501856,54,1,149,0,149,0)],
  [(368184,69,1,109,0,109,0),(615662,69,0,7,1,658,1),(834216,44,0,1359,0,1,1),(1138162,19,1,2116,0,1058,1),(1296072,19,1,11,0,1,0),(1489367,64,0,1,0,13351,1),(1535204,24,0,167,0,1,0),(1935062,9,1,149,0,149,0),(1942013,79,0,181,0,664,1),(1954139,14,1,471,0,471,0),(2052609,14,0,447,0,1,0),(2082091,54,1,59,0,59,0),(3069462,74,1,47235,0,1,0),(3146341,19,0,3818,0,1,0),(3355091,74,0,3477,0,1,0)],
  [(161536,19,1,12604,0,6302,1),(872306,29,1,22,0,11,0),(931775,19,1,2116,0,1058,1),(1005849,19,0,3818,0,1,0),(1143924,49,1,410,0,1,0),(1618243,4,0,167,0,1,0),(2310333,49,0,112258,0,1,0),(3228863,9,0,179,0,1,0),(3640978,19,1,11,0,1,0)],
  [(12212,69,1,1337,0,1337,1),(1527704,19,1,5428,0,5428,0),(1568842,54,1,121,0,121,0),(1859694,19,0,46,0,11,0),(2861958,44,0,2727,0,1,0)],
  [(450915,19,1,5612,0,92,0),(1205351,19,0,46,0,11,0),(1288325,34,1,1043,0,149,0),(1483905,19,1,2116,0,92,0),(1856056,4,0,167,0,1,0),(2239680,19,0,3818,0,1,0),(2763843,19,0,398,0,1,0),(3051594,29,1,186,0,186,0),(3178134,19,0,13708,0,1,1)],
  [(122536,19,1,167,0,1,1),(468346,29,0,3,0,158,1),(521481,9,0,197,0,1,0),(681568,54,1,59,0,59,0),(1077449,59,1,31,0,1,0),(1093663,79,0,1090436,0,1,0),(1360253,4,0,191,0,1,0),(1998696,9,0,314,0,1,0),(2067645,24,0,695,0,1,0),(2120262,74,0,15,0,31,1),(2750859,89,1,954,0,106,0),(2845224,74,0,1,1,15,1),(3128311,9,0,314,0,1,0),(3246286,79,0,33784,0,1,1)],
  [(7986,29,0,501,0,1,1),(56060,34,0,37,0,31,0),(216020,39,0,584,0,1,0),(654389,44,0,149,0,27,0),(1012562,19,0,46,0,11,0),(1219984,29,0,66,0,1,1),(1649119,14,0,573,0,1,0),(1754711,29,0,219,0,2,1),(1810846,34,1,23653,0,217,0),(2063008,24,0,815,0,1,0),(2134535,19,1,2116,0,92,0),(2189274,44,0,111,0,1,1),(2211387,59,0,111,0,2,1),(2238922,14,0,68403,0,1,0),(2390557,24,0,1199,0,1,0),(2898188,14,0,167,0,1,0),(2976412,19,1,5428,0,5428,0),(3602600,19,0,5566,0,1,0)],
  [(294964,14,1,173,0,173,0),(370242,19,0,3818,0,1,0),(1120157,34,0,7493,0,259,0),(2265622,49,1,3950,0,79,0),(2342002,49,1,202,0,101,0),(2410575,44,1,603,0,1,0),(2415519,29,1,222,0,111,0),(2621303,4,0,139,0,1,0),(3036516,99,0,62,0,1,1),(3144800,19,1,5428,0,5428,0),(3238858,44,1,1503,0,1,0),(3326594,64,0,1,0,559,1),(3567489,34,1,3157,0,287,0),(3568281,14,0,447,0,1,0)],
  [(185162,19,0,217948,0,1,0),(373920,94,0,1,1,341,1),(383248,19,1,5428,0,5428,0),(600929,64,0,1,0,79,1),(821805,19,1,9476,0,46,0),(860450,39,0,33968,0,1,0),(1277061,49,1,410,0,1,0),(1384366,9,1,2831,0,149,0),(1387404,19,0,46,0,11,0),(1616304,49,1,173,0,173,1),(1617469,19,0,46,0,11,0),(2210268,34,1,1177,0,11,0),(2413407,19,0,46,0,11,0),(2616026,9,1,7258,0,382,0),(2790548,49,0,685,0,1,0),(2823916,19,0,46,0,11,0),(2928956,24,0,695,0,1,0),(3051960,14,0,447,0,1,0),(3243773,39,0,101,0,94,0),(3352370,49,1,166,0,166,0)],
  [(96133,14,1,173,0,173,0),(135736,34,0,917,0,1,0),(727742,29,1,22,0,11,0),(1149562,49,1,386,0,193,0),(1241277,14,0,167,0,1,0),(1488045,9,0,314,0,1,0),(2068741,19,1,12604,0,92,0),(2248610,24,0,167,0,1,0),(2397723,19,0,46,0,11,0),(2563327,19,1,167,0,1,1),(3040401,54,1,103,0,103,0),(3462356,19,0,32117476,0,1,1)],
  [(452052,14,0,181,0,1,0),(516995,4,0,191,0,1,0),(729293,4,0,139,0,1,0),(937479,9,1,7258,0,382,0),(958739,29,1,22,0,1,0),(1299057,19,1,5612,0,92,0),(1996483,29,0,1,0,111,1),(2023961,39,1,772,0,1,0),(2519048,79,1,8576,0,1,0),(2875695,64,0,13,1,559,1)],
  [(4917,14,0,573,0,1,0),(76978,74,1,51005,0,1,0),(558927,29,0,3,0,11,1),(748795,79,0,8,0,11,1),(875488,29,0,186,0,73,1),(1018364,29,0,3,0,11,1),(1086623,19,1,167,0,1,0),(1144856,9,1,346,0,346,0),(1278190,29,0,158,1,158,1),(1313577,54,1,193,0,193,1),(1517956,19,0,388,0,11,0),(1654949,14,1,471,0,471,0),(1674112,69,1,302,0,302,0),(1735590,74,0,1,1,15,1),(1851034,49,1,67,0,1,0),(2147319,34,0,407,0,1,0),(2190736,44,0,111,0,1,1),(3497162,34,0,2988293,0,1,0),(3607341,24,0,24335,0,1,0)],
  [(242220,29,0,11,1,11,1),(255530,24,0,79655,0,1,0),(277437,44,1,167,0,1,1),(1261675,24,0,4895,0,1,0),(1379012,9,1,131,0,131,0),(1621109,54,1,151,0,1,0),(2167599,54,0,1,1,61,1),(2786128,89,1,298,0,298,1)]
]
private def certChunk18 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(125953,29,0,1507,0,1,0),(806076,34,1,5671,0,1,0),(968315,49,1,166,0,166,0),(1187024,29,0,66,0,1,1),(1266100,44,1,1503,0,1,0),(1424971,44,0,2943,0,1,1),(2046095,74,0,1,1,5,1),(2065676,29,1,186,0,62,0),(2074240,29,0,66,0,1,1),(2232602,64,0,13,0,43,1),(2305530,24,0,167,0,1,0),(2564829,29,0,66,0,1,1),(2667662,9,0,197,0,1,0),(2692256,9,0,314,0,1,0),(3130523,19,1,2820956,0,1410478,0),(3275897,14,0,181,0,1,0),(3356601,9,1,346,0,346,0),(3357439,64,0,949,0,43,1)],
  [(100686,34,1,2263,0,73,0),(832519,64,1,43,0,1,0),(844311,29,1,242,0,11,1),(935471,4,0,139,0,1,0),(1037092,49,1,655,0,1,0),(1329136,29,0,111,0,11,1),(1394427,89,0,958,0,1,1),(1650905,29,0,579,0,1,0),(1997884,4,0,163,0,1,0),(2262006,49,0,635,0,2,0),(2578916,74,0,3,1,15,1),(2623154,54,1,167,0,167,0),(2626293,9,1,167,0,167,0),(2801747,14,1,471,0,471,0),(2903867,49,1,67,0,1,0),(3065981,29,0,579,0,1,0),(3423577,24,0,4895,0,1,0),(3432758,44,0,131,0,1,0),(3459072,54,1,61,0,1,0),(3605154,29,1,222,0,111,0)],
  [(11904,49,1,410,0,1,0),(99603,44,0,131,0,1,0),(386057,34,0,8897,0,11,0),(532054,49,0,185,1,370,1),(623995,29,1,242,0,11,0),(812442,59,1,411,0,1,0),(961138,19,0,398,0,1,0),(1155640,49,1,410,0,1,0),(1373021,34,0,6391,0,1,0),(1448486,19,1,1478,0,1,0),(1905666,9,0,1466,0,1,0),(1913244,64,0,13,0,139,1),(1977936,29,0,173,0,1,0),(2196615,49,1,4525,0,181,1),(2596575,69,0,1517,0,1,0),(2615549,79,0,1,1,502,1),(2825851,34,0,917,0,1,0)],
  [(217794,44,1,183,0,1,0),(322413,74,0,141,0,1,1),(360967,54,1,139,0,139,1),(659920,4,0,139,0,1,0),(1023938,74,0,25,1,14925,1),(1039461,64,0,13,1,1807,1),(1097253,29,1,327,0,1,0),(1133737,34,0,1529,0,1,0),(1299717,9,1,149,0,149,0),(1445188,14,1,131,0,131,0),(1724439,29,1,327,0,1,0),(2423247,9,0,179,0,1,0),(2841077,29,1,66,0,1,0),(2995594,29,1,66,0,1,0),(3251768,29,1,37,0,1,0),(3412431,74,0,1,1,5,1)],
  [(387623,74,0,205,0,11,1),(966464,64,0,1,0,151,1),(989256,64,0,871,0,1,1),(1069808,9,1,274,0,274,0),(1137921,79,0,94,0,1,1),(1831219,4,0,163,0,1,0),(2086573,14,1,131,0,131,0),(2172253,49,0,625,1,625,1),(2767091,29,0,73,1,73,1),(3007690,29,1,474,0,1,0)],
  [(426926,24,0,4895,0,1,0),(838135,29,0,1,0,111,1),(1121356,14,1,193,0,1,0),(1209551,9,0,521,0,1,0),(1731548,74,1,93,0,31,0),(1818578,39,1,2332,0,1,0),(1843271,14,1,173,0,173,0),(1891651,29,0,62,1,62,1),(1992493,24,0,815,0,1,0),(2707130,29,1,22,0,1,0),(2777288,19,0,398,0,1,0),(2799505,29,0,1,0,111,1),(3398026,9,1,346,0,346,0),(3429632,29,1,109,0,1,0),(3530747,49,1,1390,0,1,0),(3555832,49,1,386,0,193,0),(3602951,44,1,873,0,291,0)],
  [(41721,84,1,31093,0,31,0),(871121,9,1,382,0,382,0),(992838,74,0,15,1,75,1),(1350456,29,0,358,1,358,1),(1592235,54,1,2167,0,1,0),(1794859,24,0,4895,0,1,0),(1958259,34,1,3157,0,287,0),(2014161,74,0,3,1,393,1),(3053805,34,0,917,0,1,0)],
  [(216259,19,1,11,0,1,0),(413940,19,0,3058,0,1,0),(500777,19,1,83,0,83,0),(763113,19,1,11,0,1,0),(939757,29,1,22,0,1,0),(1356276,9,1,151,0,1,0),(1422376,19,1,11,0,1,0),(1576759,34,1,4543,0,11,0),(1690309,29,1,22,0,1,0),(1707464,74,1,95,0,1,0),(2074070,29,0,249,0,2,1),(2463235,14,1,151,0,1,0),(2497581,29,0,1,0,111,1),(2792314,44,0,243,0,1,1),(3323075,34,1,3157,0,287,0),(3437442,34,0,6391,0,1,0)],
  [(215550,19,1,11,0,1,0),(315398,59,0,1,0,93,1),(623244,29,0,2,0,489,1),(744605,14,1,4379,0,1,0),(1144204,44,0,131,0,1,0),(1305315,24,0,815,0,1,0),(2140402,59,0,1,1,151,1),(2397080,29,0,222,1,222,1),(2587403,19,0,21659,0,1,0),(2656769,19,1,11,0,1,0),(2673789,29,0,53098,0,1,0),(2938622,19,1,11,0,1,0),(2938669,49,0,625,1,625,1),(2989847,49,1,410,0,1,0),(3052728,34,1,10619,0,259,0),(3581089,49,1,214,0,1,0),(3595001,39,0,584,0,1,0)],
  [(194761,29,1,249,0,249,0),(475240,29,0,111,0,1,1),(500132,34,0,781,0,1,0),(717701,29,0,111,0,1,1),(729198,19,1,11,0,1,0),(884480,29,0,3,0,11,1),(1050331,29,0,111,0,1,1),(1812965,19,1,772,0,386,1),(2013264,29,0,579,0,1,0),(2029001,59,0,12,1,372,1),(2171628,14,1,179,0,1,0),(2454697,29,0,3,0,11,1),(2697077,24,0,191,0,1,0),(3433162,29,0,219,1,219,1),(3570746,29,0,3,0,11,1),(3573227,29,1,186,0,186,0),(3598114,29,0,111,0,1,1),(3605553,34,1,803,0,11,0)],
  [(325251,29,1,249,0,1,0),(776036,29,1,242,0,11,1),(841841,24,0,191,0,1,0),(892699,9,1,33233,0,167,0),(914625,4,0,139,0,1,0),(959486,44,1,31,0,1,0),(1502383,64,0,1,0,71,1),(1539062,29,0,173,0,1,0),(1926859,44,1,81,0,27,0),(2256498,19,1,11,0,1,0),(2460738,69,1,302,0,302,0),(3017875,39,0,2222,0,1,0),(3140611,29,1,249,0,1,0)],
  [(71263,19,1,11,0,1,0),(447990,9,1,382,0,382,0),(754967,9,0,386,0,1,0),(1504156,19,1,11,0,1,0),(2129556,29,0,66,0,1,1),(2330229,29,0,66,0,1,1),(3430541,74,1,95,0,19,0)],
  [(215444,79,1,113,0,113,0),(427821,34,1,11387,0,59,0),(452811,54,0,1,0,89,1),(496714,39,0,1208,0,1,0),(870936,14,0,17947,0,1,0),(2050769,44,1,183,0,61,0),(2108634,44,0,2727,0,1,0),(2182560,49,1,362,0,362,0),(2754343,34,0,37,0,31,0),(3320496,9,0,386,0,1,0),(3445588,24,0,7031,0,1,0),(3557540,19,1,11,0,1,0)],
  [(127807,19,1,24308,0,412,1),(186316,44,1,81,0,27,0),(296376,59,0,4,0,111,1),(383140,54,0,149,1,149,1),(588303,19,1,556,0,139,0),(708388,4,0,191,0,1,0),(716334,49,1,23305,0,79,0),(1136543,74,1,475,0,25,0),(1823777,9,1,131,0,131,0),(1891968,64,1,8471,0,197,1),(2217507,44,0,447,0,1,1),(2834226,74,0,3,0,95,1),(3343046,14,1,131,0,131,0),(3604701,39,1,5764,0,1,0)],
  [(189792,29,1,37,0,1,0),(508604,19,0,10126,0,1,0),(817662,19,1,11,0,1,0),(1025304,9,0,179,0,1,0),(1088459,34,1,1043,0,149,0),(1247387,19,0,332,0,67,0),(1354872,19,1,83,0,83,0),(1367476,49,1,214,0,1,0),(1425426,64,0,923,0,37,0),(1479458,59,0,1,1,31,1),(1598998,29,1,66,0,1,0),(1981859,4,0,151,0,1,0),(2256339,64,1,923,0,1,0),(3597549,19,1,11,0,1,0)],
  [(49447,19,1,524,0,1,0),(100993,19,1,11,0,1,0),(299233,29,0,53301,0,1,0),(636472,14,1,137,0,1,0),(843947,74,1,465,0,1,0),(1085393,64,0,1,0,559,1),(1205779,54,1,149,0,149,0),(1325901,39,0,584,0,1,0),(1639518,29,1,474,0,1,0),(1942866,4,0,131,0,1,0),(2040733,19,1,11,0,1,0),(2086045,44,1,1503,0,1,0),(2241283,14,1,179,0,1,0),(2375959,49,1,166,0,166,0),(2415350,29,0,73,1,73,1),(2627674,49,1,214,0,1,0),(2649341,19,1,11,0,1,0),(2685160,29,0,131,1,131,1),(2883867,29,1,22,0,11,0),(3160143,29,1,22,0,11,0),(3407099,34,0,71,0,31,0),(3596330,34,0,2923,0,1,0)],
  [(163719,14,0,489,0,1,0),(316951,34,1,1043,0,149,0),(334007,9,1,149,0,149,0),(458550,14,1,173,0,173,0),(559878,19,0,1,0,236,1),(1499902,9,1,131,0,131,0),(2660064,14,0,489,0,1,0)],
  [(177719,49,0,185,1,370,1),(424233,49,0,625,1,625,1),(477044,19,0,38468,0,1,1),(828463,79,0,73,0,1,1),(1253260,34,1,4187,0,53,0),(1730881,44,1,14863,0,1,1),(1838381,49,1,410,0,1,0),(2445727,9,1,382,0,382,0),(2852099,19,1,8978,0,1,0),(3336795,14,0,489,0,1,0),(3549351,19,0,1,0,236,1)],
  [(393593,49,1,173,0,173,1),(562699,29,1,22,0,11,0),(869825,49,0,1910,0,1,0),(1012368,29,1,22,0,11,0),(2624182,19,1,428,0,1,0),(2640321,14,1,137,0,1,0),(2712399,29,0,73,1,73,1),(2791359,24,0,31415,0,1,0),(2953082,9,1,382,0,382,0),(3127940,14,0,573,0,1,0),(3156606,59,0,111,1,222,1),(3582192,29,1,1473,0,1,1)],
  [(374273,74,0,3,1,15,1),(481273,29,1,22,0,1,0),(621066,9,0,197,0,1,0),(1686183,19,1,67,0,1,0),(2521924,4,0,199,0,1,0),(2624979,29,1,1182,0,1,0),(2884424,89,0,3,0,22,1),(3632953,29,0,62,1,62,1)]
]
private def certChunk19 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(53713,59,0,267,1,39516,1),(122244,74,0,3,0,55,1),(226714,4,0,191,0,1,0),(335411,34,0,1043,0,11,0),(404326,34,0,8897,0,11,0),(477619,34,0,407,0,1,0),(628122,49,1,15355,0,1,0),(663786,54,1,139,0,139,1),(978142,9,0,314,0,1,0),(1073076,54,1,151,0,1,1),(1551301,54,1,139,0,139,0),(2094204,29,1,573,0,191,0),(2151910,74,0,3,0,31,1),(2933842,59,0,89,1,534,1),(3548327,69,0,137,0,1,0)],
  [(70385,19,0,1,0,122,1),(88211,59,0,111,1,222,1),(345821,69,1,4921,0,37,0),(358442,44,1,447,0,1,0),(555747,9,0,314,0,1,0),(737351,29,0,3,0,11,1),(853687,9,0,278,0,1,0),(1328651,19,0,2,0,149,1),(1430258,19,0,1,0,122,1),(1456832,19,0,1,0,236,1),(1836376,29,0,111,0,1,1),(1883235,44,1,81,0,27,0),(2442192,24,0,191,0,1,0),(2667370,59,1,1572,0,1,0),(3501798,14,1,193,0,1,0)],
  [(452801,9,1,131,0,131,0),(559955,49,1,466075,0,25,0),(844208,39,1,4192,0,16,0),(1208678,29,0,173,0,1,0),(1216762,44,1,5487,0,1,0),(1730731,59,0,111,1,222,1),(1995134,49,1,410,0,1,0),(2383716,29,0,11,1,11,1),(2418140,19,0,4268,0,1,1),(2632308,9,1,151,0,1,0),(2691777,19,0,1,0,388,1),(2714610,34,1,1331,0,121,0),(2734863,9,0,197,0,1,0),(2986167,14,1,597,0,597,0),(3377912,64,1,923,0,1,0),(3422867,54,0,7991,0,1,0)],
  [(175858,19,0,1294507,0,1,0),(305673,64,0,191,0,1,0),(851389,74,1,615,0,1,0),(931173,19,1,428,0,1,0),(1005733,19,0,1,0,388,1),(1118978,29,0,219,0,2,1),(1443962,14,0,167,0,1,0),(1732401,44,1,31,0,1,0),(1942425,24,0,815,0,1,0),(2603767,74,0,15,1,75,1),(2683760,49,1,19765,0,1,0),(2688518,14,1,131,0,131,0),(2782617,49,1,655,0,1,0),(3165924,19,0,151,0,1,0),(3573847,44,1,167,0,1,1)],
  [(877021,39,1,2332,0,1,0),(1357833,69,0,511,0,179,0),(1448964,49,1,358,0,179,1),(1590871,29,0,11,1,11,1),(1788588,59,0,362,1,724,1),(2451559,24,0,191,0,1,0),(2624765,79,0,1,1,2032,1),(2780856,19,0,4,0,11,1),(2993639,89,0,1,0,54,1),(3128594,29,0,11,1,11,1),(3496646,9,1,6574,0,346,0)],
  [(269481,29,1,222,0,1,0),(458435,29,0,66,0,1,1),(476695,29,0,66,0,1,1),(627918,74,0,15,1,75,1),(842002,84,1,151,0,1,0),(1248791,54,1,3481,0,1,0),(1468447,44,1,543,0,181,0),(2162530,14,1,179,0,1,0),(2298650,14,1,193,0,1,0),(2323823,49,1,166,0,166,0),(2494920,29,1,3441,0,1,0),(2541170,29,1,222,0,1,0),(2548693,19,0,4,0,11,1),(2557037,29,0,66,0,1,1),(2799590,34,0,781,0,1,0),(2858124,14,1,179,0,1,0),(3026036,4,0,179,0,1,0),(3201120,29,0,66,0,1,1),(3587917,4,0,179,0,1,0)],
  [(302362,9,1,6574,0,346,0),(977635,4,0,167,0,1,0),(1064608,14,1,151,0,1,0),(1170003,44,1,183,0,1,0),(1224110,44,0,36783,0,1,0),(1253851,14,1,33441,0,471,0),(2020552,49,0,37,1,10915,1),(2031607,74,0,1,1,5,1),(2098629,14,0,181,0,1,0),(2161693,9,1,2489,0,131,0),(2370572,19,1,412,0,412,0),(3257393,19,0,4,0,11,1),(3478653,29,0,111,0,11,1),(3539860,34,1,4543,0,11,0),(3581338,29,1,803,0,803,1)],
  [(616011,49,1,410,0,1,0),(622839,49,1,202,0,101,0),(898425,49,1,79,0,79,0),(1005969,34,1,197,0,1,0),(2113377,4,0,211,0,1,0),(2507873,4,0,131,0,1,0),(2552944,49,1,3350,0,1,0),(2770460,34,0,763,0,53,0),(2844820,29,1,2923,0,1,0),(3275665,34,0,6391,0,1,0),(3276249,74,0,1,1,5,1),(3292731,79,0,4,0,11,1),(3518942,74,0,123,1,615,1),(3520131,19,1,737,0,1,1)],
  [(68945,24,0,73295,0,1,0),(346628,44,1,999,0,1,0),(670289,29,1,66,0,1,0),(1127332,19,1,1052,0,263,0),(1258122,14,1,137,0,1,0),(1858074,19,0,4,0,11,1),(1887928,4,0,163,0,1,0),(2287140,19,0,4,0,11,1),(2798398,9,0,314,0,1,0),(2876025,19,0,4,0,11,1),(3017495,29,0,249,1,249,1),(3069568,34,1,6413,0,11,0),(3102595,24,0,671,0,1,0),(3271789,29,1,66,0,1,0),(3349169,59,1,978,0,489,1),(3470047,14,0,181,0,1,0)],
  [(208218,59,1,13857,0,31,1),(352109,34,1,3157,0,287,0),(524754,49,1,173,0,173,1),(634391,19,0,332,0,1,1),(827072,24,0,671,0,1,0),(1450005,29,1,22,0,11,0),(1669177,14,1,173,0,173,0),(1823800,14,0,139,0,1,0),(1825633,29,1,22,0,11,0),(1955470,54,0,737,0,1,1),(2397065,74,0,1,1,15,1),(2583407,34,1,1099,0,157,0),(2745305,74,1,335,0,1,0),(2956736,79,0,3538,0,1,1),(2992673,44,0,3,1,981,1),(3291089,59,1,37,0,1,0)],
  [(421564,39,0,19928,0,1,0),(716822,9,1,5206,0,274,0),(727961,29,1,22,0,1,0),(1310136,29,1,22,0,1,0),(1915232,34,1,1337,0,191,0),(2264016,19,1,596,0,149,0),(3210933,24,0,1991,0,1,0),(3545292,29,1,22,0,1,0)],
  [(805225,54,1,517,0,517,1),(825263,14,1,4379,0,1,0),(886940,9,0,278,0,1,0),(1184974,34,1,5143,0,37,0),(1533281,29,0,358,1,358,1),(1984601,89,1,382,0,191,0),(2379896,34,1,4543,0,11,0),(2419499,19,0,151,0,1,0),(2427296,74,0,5,0,67,1),(2518927,19,0,4,0,11,1),(3335887,29,0,222,1,222,1),(3502701,4,0,131,0,1,0)],
  [(179846,19,0,236,0,11,0),(246174,14,1,131,0,131,0),(508889,9,0,386,0,1,0),(553999,14,0,447,0,1,0),(632158,24,0,1727,0,1,0),(786132,14,1,173,0,173,0),(1188711,19,0,4,0,11,1),(1955186,29,0,3,0,11,1),(2199798,19,0,4,0,11,1),(2971471,44,0,1359,0,1,1),(2977306,29,0,3,0,11,1),(3061318,19,0,4,0,11,1),(3213095,39,0,3392,0,1,0)],
  [(114646,19,1,772,0,386,1),(164311,19,1,6283,0,1,0),(346229,74,1,123,0,1,0),(412325,64,0,1,0,559,1),(2497491,49,1,410,0,1,0),(2546078,64,0,191,0,1,0),(3047150,39,1,5959,0,1,0),(3187056,64,0,1,0,103,1),(3306338,14,1,5191,0,1,0),(3508655,64,0,14911,0,1,0)],
  [(499449,74,0,1,1,5,1),(750097,9,1,151,0,1,0),(751105,29,0,579,0,1,0),(771743,49,1,410,0,1,0),(966506,19,1,167,0,1,1),(1026599,29,0,173,0,1,0),(1128486,59,1,1572,0,1,0),(1344863,19,0,236,0,1,1),(1569075,49,1,214,0,1,0),(1730272,14,0,139,0,1,0),(1940757,14,1,137,0,1,0),(2119374,29,0,111,0,1,1),(2827201,89,1,382,0,191,1),(2849541,34,1,1829,0,1,0)],
  [(212398,9,1,382,0,382,0),(655553,49,0,37,1,1850,1),(727148,19,0,398,0,1,0),(1242953,54,0,1,0,1331,1),(1387691,19,0,274,0,1,1),(1570925,29,0,11,1,11,1),(1630383,4,0,179,0,1,0),(1931082,59,0,15264892,0,1,0),(2445979,44,0,131,0,1,0),(2708032,29,0,3,0,158,1),(3213659,4,0,199,0,1,0),(3318374,4,0,139,0,1,0),(3363837,29,0,11,1,11,1)],
  [(527097,29,1,186,0,62,0),(581152,9,0,197,0,1,0),(759818,19,1,772,0,386,1),(801140,34,1,4543,0,11,0),(872378,19,0,388,0,1,1),(1159971,44,0,137,0,27,1),(1791195,29,0,393,0,2,1),(1810995,14,0,447,0,1,0),(2056512,29,0,4378,0,1,0),(2058155,49,1,79,0,79,0),(2174217,9,0,179,0,1,0),(2369179,29,1,186,0,62,0),(2449770,34,0,5983,0,1,0),(2707231,39,0,3392,0,1,0),(3171081,9,1,26969,0,149,0),(3626205,39,1,382,0,1,0)],
  [(558711,4,0,167,0,1,0),(618281,19,0,122,0,1,1),(818036,49,0,635,0,2,0),(1479086,29,1,137,0,1,0),(1959995,29,0,186,1,186,1),(2059947,19,0,398,0,1,0),(2591164,54,1,59,0,59,0),(3070763,34,1,1337,0,191,0),(3381534,49,1,410,0,1,0)],
  [(223968,44,1,519,0,1,1),(304738,19,0,1,0,107,1),(867440,59,1,489,0,489,0),(1571115,19,0,274,0,1,1),(1573996,19,0,4,0,67,1),(1846173,54,0,59,1,59,1),(2304351,44,1,183,0,61,0),(2307366,14,1,193,0,1,0),(2327214,64,1,11323,0,169,0),(2759792,44,1,327,0,1,0),(3026523,29,0,6031,0,1,0),(3161792,19,0,236,0,1,1)],
  [(284178,34,1,65879,0,11,0),(477582,9,1,149,0,149,0),(747503,14,0,139,0,1,0),(1189285,34,1,1043,0,149,0),(1253481,64,1,67,0,1,0),(1677463,54,0,2209,1,2209,1),(1901183,29,1,219,0,73,0),(1941957,29,1,62,0,2,0)]
]
private def certChunk20 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(364258,29,1,22,0,11,0),(401405,29,1,22,0,11,0),(463915,19,0,236,0,1,1),(520242,59,0,158,1,316,1),(1358886,19,0,236,0,1,1),(1382349,74,0,3,1,15,1),(1864640,59,0,84597,0,1,1),(2182429,49,1,1390,0,1,0),(2396519,9,1,131,0,131,0),(2587768,34,0,6391,0,1,0),(2730487,24,0,671,0,1,0),(2977707,59,0,471,0,1,0),(3283035,19,0,398,0,1,0),(3290935,49,1,410,0,1,0),(3321105,44,1,31,0,1,0),(3473346,14,0,489,0,1,0)],
  [(392019,29,1,22,0,1,0),(512043,9,1,151,0,1,0),(563314,29,0,1,0,5766,1),(672706,29,1,22,0,1,0),(1100804,29,1,22,0,1,0),(1389900,4,0,179,0,1,0),(1441950,34,1,21901,0,121,0),(1481822,24,0,9455,0,1,0),(1531319,9,1,131,0,131,0),(1581941,54,1,59,0,59,0),(1790596,24,0,815,0,1,0),(1901192,44,0,1110383,0,1,0),(1956359,54,1,139,0,139,1),(1986040,29,1,22,0,1,0),(2317484,14,0,181,0,1,0),(2319926,19,0,4,0,67,1),(2392179,59,0,471,0,1,0),(2763872,14,1,137,0,1,0),(2885958,29,0,62,1,62,1),(2940416,34,0,217,0,157,0),(3079542,34,0,1393,0,1,0),(3277517,29,1,22,0,1,0),(3290288,14,0,447,0,1,0),(3422654,34,0,781,0,1,0),(3578846,49,1,358,0,179,1),(3614326,19,0,1,0,107,1)],
  [(814854,64,0,13,0,67,1),(1245951,9,0,314,0,1,0),(1689123,9,1,3173,0,167,0),(1764825,29,1,31683,0,537,0),(2218592,4,0,199,0,1,0),(2227768,4,0,131,0,1,0),(2414098,29,1,131,0,131,0),(2561663,69,0,2358074,0,1,0),(2584190,19,0,4,0,11,1),(2746952,19,0,332,0,1,1),(3634766,14,0,447,0,1,0)],
  [(65565,19,1,412,0,412,0),(252439,44,0,327,1,106929,1),(271952,19,0,4,0,11,1),(292993,44,1,544267,0,1,0),(324640,44,1,60003,0,1,0),(947439,4,0,163,0,1,0),(1528711,74,1,159,0,1,0),(1595558,29,0,222,1,13098,1),(1819343,44,0,149,0,27,0),(1832220,29,0,4378,0,1,0),(1980967,14,1,5191,0,1,0),(2011173,19,0,236,0,11,0),(2093441,24,0,191,0,1,0),(2174898,29,0,2,0,199,1),(2279818,79,1,176,0,1,0),(2435640,39,0,1208,0,1,0),(2564080,79,0,16,0,11,1),(2589202,74,0,5,0,31,1),(3322214,14,1,5191,0,1,0),(3364462,24,0,48455,0,1,0),(3615259,19,0,4,0,11,1)],
  [(166837,29,1,597,0,597,0),(379678,19,0,484,0,1,1),(627638,89,0,942,0,1,1),(1444380,54,1,131,0,131,1),(2810596,29,0,3,0,11,1),(2984946,9,1,98914,0,274,0),(3036959,19,0,484,0,1,1)],
  [(596639,54,1,193,0,193,0),(629911,14,0,181,0,1,0),(1615693,29,0,11,1,11,1),(1616446,14,1,471,0,471,0),(2103444,19,0,332,0,1,1),(2695615,54,0,59,1,59,1),(2919817,74,0,123,0,25,0),(3115697,29,0,11,1,11,1),(3143949,54,0,121,1,121,1)],
  [(253668,59,0,1002,0,1,0),(366399,74,0,3,0,31,1),(466603,29,0,66,0,1,1),(485868,49,1,410,0,1,0),(560128,19,1,412,0,412,0),(1021977,74,0,1,1,5,1),(1100123,4,0,139,0,1,0),(1224641,54,1,193,0,193,1),(1291771,44,1,81,0,27,0),(1517169,29,0,66,0,1,1),(2053323,49,0,37,1,10915,1),(2869226,34,1,3157,0,287,0),(2906715,59,0,4,1,47092,1),(3179233,9,0,278,0,1,0),(3324675,19,1,167,0,1,1),(3526797,19,1,737,0,1,1)],
  [(216856,19,0,4,0,11,1),(483705,9,1,3173,0,167,0),(1271601,49,0,185,1,370,1),(1467251,79,0,22,0,1,1),(1502440,69,0,1379,0,1,0),(1675902,69,0,994,1,994,1),(1720265,9,0,278,0,1,0),(1815673,19,0,4,0,11,1),(1883483,29,1,3938,0,1,1),(2411997,64,0,13,0,43,1),(3184315,19,0,4,0,11,1),(3229308,49,0,185,1,154475,1)],
  [(36187,29,1,139,0,1,0),(417692,39,0,163,0,32,0),(480444,14,1,173,0,173,0),(876301,44,1,447,0,1,0),(1062868,39,0,584,0,1,0),(1299677,19,0,4,0,11,1),(1562171,69,0,74,1,74,1),(1925803,29,1,1199,0,11,0),(2408389,19,1,1639,0,11,0),(2417806,74,1,2865,0,191,1),(2695522,19,0,4,0,11,1),(3062548,19,0,484,0,1,1),(3070073,44,0,3,0,61,1),(3142477,44,1,579,0,1,0),(3175400,24,0,815,0,1,0),(3457677,29,0,83,0,62,0),(3600020,34,1,163,0,1,0),(3620852,9,1,10066846,0,382,0)],
  [(708826,49,1,202,0,101,0),(973620,49,1,1390,0,1,0),(1093589,29,1,6303,0,1,0),(1394040,29,0,334,1,334,1),(1518072,69,0,74606,0,1,1),(1561081,44,0,7303,0,1,0),(2394048,49,0,185,1,370,1),(3069095,19,0,4,0,11,1),(3318826,4,0,167,0,1,0)],
  [(186548,59,1,978,0,489,1),(708290,29,1,12927,0,1,0),(897725,19,0,151,0,1,0),(954857,29,0,249,0,2,1),(1061155,29,1,22,0,1,0),(1069597,19,1,412,0,1,0),(1131129,34,0,4307,0,11,0),(1219581,9,1,382,0,382,0),(1461096,4,0,139,0,1,0),(1699038,14,1,131,0,131,0),(1930436,14,1,151,0,1,0),(2100119,44,1,2627,0,1,0),(2257739,34,0,917,0,1,0),(3397702,4,0,163,0,1,0)],
  [(3385,19,0,274,0,1,1),(14570,49,1,410,0,1,0),(1074988,74,0,1,1,5,1),(2146693,19,0,2,0,157,1),(2609980,9,1,149,0,149,0)],
  [(330812,19,0,828589,0,1,0),(513383,29,0,173,0,1,0),(638250,34,1,9779,0,11,0),(913464,49,1,3175,0,1,1),(3302244,49,0,625,1,625,1),(3613205,19,1,2408852,0,1,0),(3635010,29,0,3,0,11,1)],
  [(671434,19,0,4,0,181,1),(917336,19,0,236,0,1,1),(1772921,34,0,78029,0,1,0),(2015126,49,1,173,0,173,1),(2299156,69,0,26978,0,1,0),(2562262,29,1,278,0,1,0),(2820462,9,1,151,0,1,0),(2835249,19,0,236,0,1,1),(2950216,4,0,163,0,1,0),(3097871,4,0,151,0,1,0)],
  [(912974,29,1,186,0,62,0),(1338595,14,0,489,0,1,0),(1514377,49,0,185,1,370,1),(1740353,49,0,113,0,83,0),(2052709,29,1,249,0,83,0),(2153400,54,0,1,0,179,1),(2651054,19,0,4,0,67,1),(2719862,24,0,815,0,1,0),(3088795,64,0,1,0,559,1),(3157332,19,0,236,0,1,1),(3337729,19,0,692,0,1,1),(3343061,74,1,55,0,11,0),(3378997,29,1,222,0,1,0),(3406873,69,0,2,0,889,1)],
  [(33594,74,0,3,0,31,1),(436466,19,0,4,0,67,1),(678169,4,0,179,0,1,0),(1050344,69,0,7,0,41,1),(1108049,44,0,111,0,1,1),(1394214,14,0,139,0,1,0),(1602248,74,1,165,0,11,0),(2091391,19,1,23668,0,1,0),(2620521,59,0,262,0,1,1),(3191333,14,1,597,0,597,0)],
  [(410973,19,0,46948,0,1,0),(516384,54,1,151,0,1,0),(744730,19,1,278,0,139,1),(1801649,34,1,10619,0,259,0),(2124091,49,1,4625,0,4625,0),(2266156,64,1,43,0,1,0),(2486123,19,0,398,0,1,0),(3183733,54,1,103,0,103,0),(3213941,59,0,1,0,321,1),(3626026,9,0,278,0,1,0)],
  [(350794,19,1,262,0,1,1),(561440,29,1,341,0,11,0),(779157,29,0,131,1,131,1),(952032,9,0,314,0,1,0),(1342608,44,0,111,0,1,1),(1898955,29,0,53301,0,1,0),(2090462,29,1,22,0,11,0),(2916064,19,1,412,0,1,0),(3212011,19,0,4,0,67,1)],
  [(42603,74,0,3,1,15,1),(69050,29,1,22,0,1,0),(1156185,49,0,37,1,1850,1),(1534126,74,0,123,0,25,0),(1582005,89,1,846,0,1,0),(1675573,29,1,942,0,157,1),(1943527,9,1,274,0,274,0),(2878640,4,0,139,0,1,0),(2941901,34,1,2101,0,1,0),(3085242,29,1,537,0,537,0),(3141366,74,1,275,0,1,0),(3475051,19,0,398,0,1,0),(3628012,29,1,341,0,1,0)],
  [(127667,64,0,92053,0,43,0),(156327,49,0,685,0,1,0),(760851,14,1,13659,0,471,0),(1244879,19,1,262,0,1,0),(1561888,29,1,121,0,11,0),(1562606,24,0,167,0,1,0),(1777801,69,1,1337,0,1337,1),(1914446,49,1,106790,0,362,0),(2933274,19,0,1177,0,1,0)]
]
private def certChunk21 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(13999,74,1,795,0,1,0),(205344,39,0,56744,0,1,0),(868091,34,1,3157,0,287,0),(1206529,69,0,7,0,179,1),(1437701,29,0,3,0,11,1),(1719295,9,1,151,0,1,0),(1768554,69,0,1,1,94,1),(1895722,34,0,407,0,1,0),(2915999,34,0,1393,0,1,0),(2993183,14,1,179,0,1,0),(3362080,24,0,695,0,1,0),(3636979,34,0,37,0,31,0),(3641161,19,0,398,0,1,0)],
  [(232887,19,1,278,0,139,0),(245543,44,0,61,0,27,0),(349517,4,0,179,0,1,0),(536121,49,1,166,0,166,0),(1119227,59,0,244,0,31,1),(1811137,44,0,13199,0,1,0),(2515479,49,0,1910,0,1,0),(3461985,39,0,19928,0,1,0),(3548196,54,0,59,1,59,1)],
  [(54190,34,0,71,0,31,0),(135790,64,0,1807,0,1,1),(375180,14,1,151,0,1,0),(796370,29,1,186,0,62,0),(1261351,54,1,4489,0,1,0),(1493055,9,1,151,0,1,0),(1829488,34,0,6391,0,1,0),(2012088,34,0,6391,0,1,0),(2201868,29,0,66,0,1,1),(2362683,29,1,222,0,1,0),(2962920,9,1,167,0,167,0),(3624910,34,0,917,0,1,0)],
  [(453743,29,0,186,1,186,1),(576186,4,0,139,0,1,0),(763514,49,1,202,0,101,0),(2020060,4,0,359,0,1,0),(2553830,29,1,79,0,1,0),(2811304,54,0,71,0,1,1),(2904922,54,1,157,0,157,0),(2927082,14,1,597,0,597,0),(3005691,4,0,199,0,1,0),(3434525,49,0,635,0,2,0)],
  [(132444,49,1,214,0,1,0),(351594,74,0,1,1,15,1),(375275,59,0,1,0,93,1),(825224,54,0,10763,0,1,1),(996753,39,0,584,0,1,0),(1362555,24,0,695,0,1,0),(1468625,39,0,584,0,1,0),(1473699,44,0,111,0,1,1),(1659369,29,1,942,0,157,0),(1663286,9,1,131,0,131,0),(1701005,44,0,1647,0,1,1),(1864651,49,1,30545,0,1,0),(2086715,69,1,193,0,1,1),(2141113,49,0,37,1,38110,1),(2349832,59,0,471,0,1,0),(2715492,69,1,1337,0,1337,1),(3083458,39,0,584,0,1,0),(3467835,59,1,31,0,1,0)],
  [(163849,74,0,1,1,5,1),(1474408,49,1,48970,0,166,0),(1718397,14,1,137,0,1,0),(2202850,19,1,737,0,1,0),(2697768,29,1,22,0,11,0),(2778952,4,0,151,0,1,0),(2953852,14,0,573,0,1,0),(3129677,29,1,822,0,1,0),(3147332,4,0,139,0,1,0),(3430032,74,0,15,0,11,1)],
  [(162523,14,1,173,0,173,0),(266523,29,1,242,0,1,0),(302827,14,0,139,0,1,0),(862176,44,0,243,0,1,1),(2203791,14,0,139,0,1,0),(2238708,64,1,8471,0,197,1),(2349346,34,1,1043,0,149,0),(2520107,74,0,14725,0,1,0),(2603828,64,0,1,1,131,1),(2820742,29,0,73,1,73,1)],
  [(504237,44,0,2727,0,1,0),(1624134,29,0,249,0,2,1),(1890389,19,1,197,0,197,0),(2217670,59,1,186,0,93,0),(2492311,24,0,4895,0,1,0),(2618058,9,0,278,0,1,0)],
  [(118779,29,0,579,0,1,0),(275369,14,1,4379,0,1,0),(785069,4,0,139,0,1,0),(2052177,19,1,83,0,83,0),(2074424,19,1,11,0,1,0),(2122637,19,1,1474,0,1,0),(2306689,19,1,11,0,1,0),(2551390,34,0,917,0,1,0),(2629776,29,0,222,1,222,1),(2677736,39,0,8384,0,1,0),(3186017,44,0,139,0,81,0),(3522132,69,0,74,1,74,1)],
  [(138373,39,1,2332,0,1,0),(418056,74,0,3,0,19,1),(556172,29,1,186,0,186,0),(742668,9,0,179,0,1,0),(810990,14,0,573,0,1,0),(1610546,19,1,11,0,1,0),(1645503,29,1,302,0,302,0),(1674806,4,0,199,0,1,0),(1808731,34,0,407,0,1,0),(1874600,64,0,533,0,43,0),(2860685,19,1,11,0,1,0),(2898523,19,1,556,0,139,0),(2941523,49,1,59590,0,101,0),(3111345,29,0,111,0,1,1)],
  [(272916,39,0,584,0,1,0),(578552,19,1,163,0,1,0),(1475469,9,0,179,0,1,0),(1667039,24,0,1727,0,1,0),(1720397,14,1,151,0,1,0),(1967405,34,0,193,0,79,0),(2596724,74,1,57,0,3,0),(2716728,29,0,11,1,11,1),(2887639,29,1,278,0,1,0),(2968735,69,0,1582,1,1582,1),(3036614,69,1,262,0,1,1),(3170636,19,0,19588,0,1,0),(3275907,19,1,11,0,1,0),(3531777,49,1,2419,0,1,0)],
  [(20964,74,0,3,0,19,1),(281320,29,0,66,0,1,1),(1722130,49,0,185,0,326,1),(1790039,29,1,186,0,62,0),(1857208,29,1,139,0,1,1),(2422354,19,1,11,0,1,0),(2741531,49,0,1910,0,1,0),(2806337,29,0,66,0,1,1),(2912490,29,1,197,0,1,1),(3034997,29,0,327,0,1,1)],
  [(349399,64,1,179,0,1,1),(407015,39,0,2103464,0,1,0),(481119,19,1,524,0,1,0),(665993,19,0,17441,0,1,0),(1366721,74,0,3,0,95,1),(1584617,44,1,603,0,1,0),(1691138,19,1,772,0,386,1),(1741749,34,1,1043,0,149,0),(1804831,39,0,584,0,1,0),(2456280,49,1,67,0,1,0),(3452092,34,1,1369,0,37,0)],
  [(151166,24,0,167,0,1,0),(927903,49,1,202,0,101,0),(945774,4,0,167,0,1,0),(1214208,19,1,11,0,1,0),(1487520,19,0,398,0,1,0),(1578208,49,1,67,0,1,0),(2120476,14,0,489,0,1,0),(2139688,9,1,274,0,274,0),(2145235,19,1,334,0,1,0),(2408203,19,1,11,0,1,0),(2858370,54,0,167,0,67,1),(2935962,49,0,3125,1,6250,1),(2948699,19,1,11,0,1,0),(3035660,9,0,314,0,1,0),(3294505,54,0,59,1,59,1),(3630995,29,1,1146,0,191,0)],
  [(301272,9,0,179,0,1,0),(526205,24,1,55,0,1,0),(1058788,59,0,4,1,32,1),(1649467,19,0,11,0,8,0),(2025450,24,1,4015,0,1,0),(2415440,14,0,489,0,1,0),(2424791,9,0,197,0,1,0),(2921422,24,1,55,0,1,0)],
  [(99131,49,1,398,0,199,0),(403424,34,0,917,0,1,0),(1020257,34,1,3157,0,287,0),(1349336,34,1,52451,0,7493,0),(1439049,34,1,803,0,11,0),(3036499,29,0,5973,0,1,0),(3264515,24,1,55,0,1,0)],
  [(124156,59,0,1,0,8,1),(162942,19,1,824,0,412,0),(670484,19,0,968,0,1,0),(1079630,14,0,447,0,1,0),(1530485,79,0,3317,0,1,0),(1765523,9,1,131,0,131,0),(1976209,24,1,55,0,1,0),(2606215,19,1,64,0,32,0),(2834283,14,1,131,0,131,0),(3077389,59,0,12,1,24,1),(3122603,24,1,535,0,1,0),(3490755,24,1,55,0,1,0)],
  [(931616,19,0,11,0,8,0),(1615090,19,0,11,0,8,0),(1915341,19,1,278,0,139,0),(2471966,79,0,1834786,0,1,1),(2493582,39,0,3431,0,1,0),(2928369,19,0,968,0,1,0),(2952127,14,1,193,0,1,0),(3069345,19,0,14344,0,1,0),(3325731,19,1,824,0,412,0),(3580106,19,1,256,0,8,0),(3583172,24,1,8215,0,1,0)],
  [(509452,24,0,671,0,1,0),(782956,24,1,55,0,1,0),(2173092,24,1,55,0,1,0),(2664008,19,0,11,0,8,0),(2881786,14,1,131,0,131,0),(2940384,29,1,474,0,1,0),(2956433,4,0,179,0,1,0),(3082613,19,0,11,0,8,0)],
  [(68619,54,1,1969,0,1,0),(342035,59,1,93,0,93,0),(344715,29,1,22,0,1,0),(534913,9,1,131,0,131,0),(995692,9,1,274,0,274,0),(1617209,24,1,79,0,1,0),(1776470,59,0,1592,0,1,0),(1842458,19,0,11,0,8,0),(2146050,24,1,52855,0,1,0),(2289002,14,0,489,0,1,0),(2473311,24,0,6215,0,1,0),(2566833,14,1,151,0,1,0),(2609681,29,1,22,0,1,0),(3058517,34,0,781,0,1,0),(3127283,24,1,55,0,1,0),(3158215,24,1,55,0,1,0),(3295374,9,1,274,0,274,0),(3383491,24,1,1975,0,1,0)]
]
private def certChunk22 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(112151,59,1,7824,0,489,0),(425387,24,1,535,0,1,0),(704700,19,0,664,0,1,0),(967679,14,0,167,0,1,0),(1166524,49,1,3350,0,1,0),(1283312,19,0,11,0,8,0),(1705451,24,1,55,0,1,0),(1973473,54,0,1133,0,1,0),(2161841,24,1,55,0,1,0),(2227256,4,0,191,0,1,0),(2246566,29,1,1331,0,1,0),(2319666,19,0,11,0,8,0),(2773789,74,0,1,1,5,1),(3051869,14,0,181,0,1,0),(3145294,19,1,1952,0,16,0),(3345536,9,1,131,0,131,0),(3542844,19,0,968,0,1,0),(3554496,24,0,671,0,1,0)],
  [(132141,9,0,179,0,1,0),(298703,34,1,3157,0,287,0),(333512,24,1,319,0,1,0),(630355,19,0,11,0,8,0),(669163,19,0,11,0,8,0),(842840,24,1,11455,0,1,0),(1094077,14,0,489,0,1,0),(1222494,59,0,8,1,16,1),(1483461,19,1,256,0,8,0),(1532332,49,1,173,0,173,1),(2411265,19,0,7352,0,1,0),(2704747,14,1,193,0,1,0),(2799476,29,1,186,0,186,0),(3073642,19,0,11,0,8,0),(3425893,19,0,512,0,1,0)],
  [(108177,19,1,11,0,1,0),(351674,49,1,410,0,1,0),(585894,34,1,3157,0,287,0),(593245,44,0,3,0,61,1),(676270,39,1,382,0,1,0),(827314,99,0,2075,0,4,0),(1437464,24,1,55,0,1,0),(1648265,19,1,11,0,1,0),(1822888,44,1,873,0,291,0),(2297165,4,0,131,0,1,0),(2511907,19,0,664,0,1,0),(2832578,24,0,695,0,1,0),(3100934,29,0,3,0,274,1),(3560948,24,1,55,0,1,0)],
  [(191481,59,0,16,1,32,1),(253115,24,1,103,0,1,0),(684933,29,1,222,0,1,0),(1148933,59,1,256,0,256,0),(1503782,19,1,64,0,32,1),(1804997,29,1,3441,0,1,0),(1894657,19,1,11,0,1,0),(2344118,19,1,64,0,32,1),(2877037,24,1,1375,0,1,0),(3233391,29,1,249,0,83,0),(3282570,54,1,1507,0,1507,0),(3337967,19,1,11,0,1,0)],
  [(117776,29,1,79,0,1,0),(164402,34,0,407,0,1,0),(726210,24,1,55,0,1,0),(949451,54,1,121,0,121,0),(2207803,4,0,163,0,1,0),(2430348,29,1,222,0,111,0),(3002790,39,1,5764,0,1,0),(3029005,24,1,55,0,1,0),(3230300,29,0,186,1,10974,1),(3240893,24,1,16375,0,1,0),(3466005,14,0,489,0,1,0)],
  [(75031,9,1,167,0,167,0),(424734,74,1,2337,0,3,0),(910009,19,1,11,0,1,0),(997193,19,1,1432,0,716,1),(1020089,24,1,55,0,1,0),(1157915,54,1,2101,0,2101,0),(1275176,14,0,447,0,1,0),(1470954,19,1,11,0,1,0),(2164901,49,1,59590,0,101,0),(2220328,54,1,671,0,671,0),(2583038,24,1,79,0,1,0),(2641088,19,1,1888,0,32,1),(2820484,19,1,128,0,16,1)],
  [(864,24,1,55,0,1,0),(189564,14,1,471,0,471,0),(1001801,24,1,31,0,1,0),(1468336,74,1,57,0,1,0),(1862403,19,0,664,0,1,0),(2956925,49,1,166,0,166,0),(2994195,24,1,55,0,1,0),(3147857,29,1,22,0,11,0)],
  [(111296,29,1,1182,0,1,0),(174677,34,0,6391,0,1,0),(303806,19,1,128,0,16,1),(710047,34,1,4543,0,11,0),(756007,19,1,11,0,1,0),(948796,19,1,976,0,488,1),(1406240,29,0,489,1,489,1),(1680901,9,1,274,0,274,0),(1968714,14,0,447,0,1,0),(2085180,54,0,1727,0,1,0),(2422692,24,0,191,0,1,0),(3011244,29,1,22,0,1,0),(3175918,19,1,256,0,8,1),(3410772,24,1,55,0,1,0),(3465715,24,1,31,0,1,0),(3473541,29,1,22,0,1,0),(3495415,39,0,26441,0,1,0)],
  [(480550,74,1,123,0,41,0),(936262,14,1,3973,0,1,0),(1600552,24,1,5335,0,1,0),(2317992,44,0,61,0,27,0),(2355988,9,0,314,0,1,0),(2504452,19,1,11,0,1,0),(2800780,19,1,64,0,32,1)],
  [(826969,24,1,319,0,1,0),(990163,44,1,519,0,1,1),(1434726,49,1,79,0,79,0),(1559324,19,1,11,0,1,0),(1604548,9,1,131,0,131,0),(2704765,19,1,11,0,1,0),(2843750,19,0,968,0,1,0),(2878494,29,0,3,0,11,1),(2984504,69,0,1,1,94,1),(3261828,29,0,274,1,274,1),(3376964,19,1,11,0,1,0),(3413383,19,1,64,0,32,1),(3499118,34,0,917,0,1,0)],
  [(357654,29,0,66,0,1,1),(1129169,19,0,664,0,1,0),(1242288,69,0,26978,0,1,0),(1407268,19,0,11,0,8,0),(2024807,19,1,64,0,16,0),(2191269,59,0,4,1,24,1),(2339480,29,0,66,0,1,1),(2447096,14,0,167,0,1,0),(2485777,4,0,199,0,1,0),(2558545,19,1,2192,0,16,0),(2688276,24,1,55,0,1,0),(3164651,19,1,32,0,32,0),(3310774,19,1,1727,0,1,0),(3331529,39,1,9964,0,94,0),(3601712,34,1,47929,0,1169,0)],
  [(190795,4,0,179,0,1,0),(273914,19,0,512,0,1,0),(450612,9,1,6574,0,346,0),(459470,19,1,32,0,32,0),(870177,24,1,55,0,1,0),(898016,24,0,167,0,1,0),(1174737,29,1,242,0,11,1),(1725963,14,0,489,0,1,0),(1789722,19,0,256,0,1,1),(1896777,24,1,199,0,1,0),(2034833,24,1,895,0,1,0),(2397915,19,1,488,0,488,0),(2564719,59,0,471,0,1,0)],
  [(250132,24,1,55,0,1,0),(280169,19,1,1888,0,16,0),(570097,19,0,11,0,8,0),(960259,9,0,278,0,1,0),(967516,19,0,151,0,1,0),(1735481,19,0,968,0,1,0),(1803679,34,1,55583,0,1,0),(2052622,9,1,2489,0,131,0),(2103232,69,1,1337,0,1337,1),(2268320,44,0,1891,0,1,0),(2381539,29,1,4202,0,2,0),(2474748,49,1,67,0,1,0),(2741683,9,0,278,0,1,0),(2741848,54,0,2101,0,59,0),(3634257,19,0,11,0,8,0)],
  [(25803,29,1,22,0,11,0),(64837,9,0,314,0,1,0),(113110,29,1,22,0,11,0),(466292,19,0,11,0,8,0),(738633,9,1,2489,0,131,0),(907722,19,0,11,0,8,0),(1186449,19,1,32,0,32,0),(1721699,4,0,199,0,1,0),(2073589,19,1,64,0,16,0),(2073921,19,1,32,0,32,0),(2570755,24,1,535,0,1,0),(2607866,29,1,22,0,11,0),(3348445,19,0,512,0,1,0)],
  [(562415,19,1,128,0,8,0),(797840,59,0,2,1,16,1),(839106,29,1,22,0,1,0),(877290,49,1,410,0,1,0),(1505943,19,1,64,0,16,0),(2241015,4,0,163,0,1,0),(2354708,9,1,2869,0,1,0),(2489417,59,1,8,0,8,0),(2594192,34,0,781,0,1,0),(2608063,19,0,256,0,1,1),(2656127,19,0,15104,0,1,0),(2797650,19,0,11,0,8,0),(2915202,29,1,22,0,1,0),(2917869,19,0,11,0,8,0),(3044499,19,1,32,0,32,0),(3146312,29,1,22,0,1,0),(3207653,19,0,11,0,8,0)],
  [(634219,54,1,151,0,1,1),(1095877,19,1,128,0,8,0),(1109507,29,0,222,1,222,1),(1687074,19,0,11,0,8,0),(1734616,14,1,17313,0,597,0),(2822195,49,1,6845,0,185,0),(3419715,74,0,3,1,15,1),(3636379,49,1,166,0,166,0)],
  [(167903,24,0,671,0,1,0),(324400,19,1,128,0,8,0),(392728,19,1,64,0,16,0),(1556088,19,1,64,0,16,0),(1892095,19,0,11,0,8,0),(2156282,19,0,11,0,8,0),(2161576,19,1,64,0,16,0),(2162162,14,1,173,0,173,0),(2731368,9,0,314,0,1,0),(2872968,19,1,64,0,16,0),(3092641,29,0,3,0,11,1)],
  [(158834,24,1,55,0,1,0),(191027,54,1,517,0,517,1),(273472,9,1,6574,0,346,0),(485460,14,0,489,0,1,0),(537793,34,1,163,0,1,0),(1081055,29,0,11,1,11,1),(1157208,19,1,3104,0,16,0),(1729395,14,1,179,0,1,0),(2025970,14,1,151,0,1,0),(2377850,19,0,11,0,8,0),(2389687,24,0,56135,0,1,0),(2431445,24,1,55,0,1,0),(2749231,59,0,1,1,32,1),(2910734,19,0,11,0,8,0),(3122278,24,1,14575,0,1,0),(3293405,14,1,26989,0,1,0),(3417349,94,1,15089,0,191,0),(3531181,24,1,55,0,1,0),(3598046,89,0,9,0,127,1),(3622743,59,0,32,1,1952,1)],
  [(184710,34,1,32431,0,287,0),(307151,19,1,368,0,184,0),(338908,44,1,327,0,1,0),(616013,19,0,2944,0,1,0),(631951,19,1,368,0,184,0),(760799,19,1,368,0,184,0),(1020803,19,0,664,0,1,0),(1241464,9,0,197,0,1,0),(2210311,19,0,258152,0,1,0),(2893710,19,1,4232,0,92,0),(2979106,44,1,327,0,1,0),(3001458,14,0,447,0,1,0),(3059982,49,1,79,0,79,0),(3348736,24,1,55,0,1,0),(3391163,19,1,368,0,184,0),(3641842,24,1,55,0,1,0)],
  [(1117,19,0,11,0,8,0),(343524,19,1,736,0,16,0),(1025993,29,0,453,0,11,0),(1290056,19,0,2944,0,1,0),(2051593,19,1,640504,0,92,0),(2194088,4,0,151,0,1,0),(2335802,19,1,368,0,184,0),(3140869,19,0,11,0,8,0),(3293984,19,0,142784,0,1,0),(3320698,19,1,368,0,184,0)]
]
private def certChunk23 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(154712,19,0,664,0,1,0),(596581,59,0,8,1,16,1),(747711,19,0,11,0,8,0),(1000126,9,1,274,0,274,0),(1408633,19,1,4232,0,92,0),(1423331,19,0,11,0,8,0),(1815019,9,0,197,0,1,0),(2224019,74,0,5,0,53,1),(2862225,29,1,22,0,11,0),(3405740,19,0,11,0,8,0),(3553690,19,0,11,0,8,0)],
  [(10662,19,1,736,0,16,0),(11494,19,1,736,0,16,0),(476593,4,0,163,0,1,0),(718336,19,1,368,0,184,0),(787108,4,0,163,0,1,0),(792632,19,1,368,0,184,0),(2580000,19,1,368,0,184,0),(2730599,4,0,191,0,1,0),(2773192,4,0,191,0,1,0),(2817512,19,1,167,0,1,0),(2861693,29,1,22,0,1,0),(2907426,14,0,181,0,1,0),(3133563,19,0,11,0,8,0),(3174957,59,1,12192,0,1,0),(3618190,19,0,11,0,8,0)],
  [(496485,29,1,139,0,1,1),(683864,19,0,2944,0,1,0),(830247,19,1,17848,0,184,0),(1304248,19,0,2944,0,1,0),(1836290,19,1,368,0,184,0),(1838010,19,1,368,0,184,0),(2054469,19,0,11,0,8,0),(2549849,24,1,31,0,1,0),(2624707,59,1,96,0,1,0),(3048373,19,1,18952,0,8,0),(3388709,9,1,21209,0,167,0),(3431833,74,1,93,0,1,0),(3478909,29,1,121,0,11,0),(3636583,69,1,82,0,1,0)],
  [(133248,24,1,7975,0,1,0),(567217,19,1,737,0,1,0),(899263,9,1,167,0,167,0),(1014445,14,1,131,0,131,0),(1147374,29,0,3,0,11,1),(1505736,9,1,274,0,274,0),(2001892,19,0,968,0,1,0),(2193457,19,0,11,0,8,0),(2710262,24,1,319,0,1,0),(3062042,19,1,32936,0,8,0),(3165085,19,1,368,0,184,0),(3596051,9,1,346,0,346,0)],
  [(78648,24,1,363175,0,1,0),(97889,14,0,139,0,1,0),(233951,19,1,1472,0,8,0),(561902,24,1,55,0,1,0),(821235,19,0,11,0,8,0),(959761,19,1,368,0,184,0),(1637125,19,1,368,0,184,0),(1906341,19,0,11,0,8,0),(2738678,19,0,11,0,8,0),(2934556,29,1,8494,0,2,1),(3061407,19,0,11,0,8,0),(3276402,14,0,139,0,1,0),(3433624,19,1,11224,0,92,0),(3473763,19,1,736,0,16,0),(3477829,19,1,368,0,184,0),(3589285,9,0,386,0,1,0)],
  [(309345,4,0,199,0,1,0),(675920,19,1,368,0,184,0),(754504,14,1,597,0,597,0),(971570,19,0,2944,0,1,0),(2008578,19,0,2944,0,1,0),(2285347,14,1,151,0,1,0),(2629823,74,1,465,0,31,1),(2860795,24,1,55,0,1,0),(2902084,19,1,35696,0,16,0),(3056631,29,0,66,0,1,1),(3248476,4,0,163,0,1,0),(3287669,19,0,11,0,8,0),(3374580,19,0,664,0,1,0),(3563954,19,0,2944,0,1,0),(3615701,4,0,151,0,1,0)],
  [(168084,9,1,274,0,274,0),(336608,24,1,55,0,1,0),(1138475,19,1,368,0,184,1),(1325911,19,1,368,0,184,1),(1734913,19,0,2944,0,1,0),(1845954,4,0,179,0,1,0),(2240620,9,1,274,0,274,0),(2501790,14,0,573,0,1,0),(2900010,4,0,131,0,1,0),(3015625,19,1,1472,0,8,1),(3072314,19,1,17848,0,184,1),(3190434,19,1,11,0,1,0)],
  [(344204,19,0,151,0,1,0),(500079,19,1,11,0,1,0),(886147,39,0,2222,0,1,0),(1127969,54,1,11741,0,59,0),(1262613,24,1,4015,0,1,0),(1441880,19,1,736,0,16,1),(2358700,19,0,512,0,1,0),(2404119,19,0,684664,0,1,0),(2450531,34,0,1393,0,1,0),(2544901,74,0,3,0,95,1),(2865255,14,1,597,0,597,0),(2950231,24,1,775,0,1,0),(3342422,19,1,368,0,184,1),(3623948,19,0,2944,0,1,0)],
  [(57294,59,0,4,1,128,1),(70640,14,1,151,0,1,0),(83335,19,0,2944,0,1,0),(108573,19,1,368,0,184,1),(578551,19,0,512,0,1,0),(1054394,19,0,968,0,1,0),(1179233,19,1,11,0,1,0),(1248905,19,1,368,0,184,1),(1378829,19,1,368,0,184,1),(1472232,24,0,4895,0,1,0),(1638506,59,0,32,1,1184,1),(2251027,19,1,736,0,16,1),(2347454,9,1,346,0,346,0),(2565894,59,1,64,0,32,0),(2778489,9,0,197,0,1,0),(2816131,19,1,736,0,16,1),(2863232,29,1,222,0,111,0),(3324649,19,1,368,0,184,1)],
  [(52993,24,1,55,0,1,0),(358747,14,1,597,0,597,0),(767318,19,1,736,0,16,1),(990629,19,1,4232,0,92,1),(1008044,19,1,368,0,184,1),(1163352,19,1,11,0,1,0),(1615034,14,1,597,0,597,0),(1769617,19,1,11,0,1,0),(1784338,19,0,2944,0,1,0),(2027147,4,0,163,0,1,0),(2561197,59,0,16,1,32,1),(2743989,24,1,55,0,1,0),(2887424,19,1,368,0,184,1),(2907804,19,1,4146992,0,16,1),(3172280,19,1,368,0,184,1),(3226617,34,1,197,0,1,0),(3311640,14,1,471,0,471,0),(3637497,4,0,179,0,1,0)],
  [(101874,19,1,1472,0,8,1),(875831,29,1,341,0,11,0),(1403350,19,1,736,0,16,1),(1587058,19,1,1472,0,8,1),(1896876,4,0,163,0,1,0),(2190972,19,1,368,0,184,1),(2235061,29,1,8214,0,111,1),(2486352,19,1,368,0,184,1),(2608171,4,0,151,0,1,0),(2706135,19,0,398,0,1,0),(2732557,74,1,2945,0,1,1),(2773400,19,1,368,0,184,1),(2807461,19,1,10856,0,184,1),(2871913,19,0,193,0,8,1),(3411763,59,0,16,0,3,1)],
  [(503485,24,1,583,0,1,0),(821976,19,1,11,0,1,0),(1180753,29,0,249,0,2,1),(1279851,19,1,11,0,1,0),(1394661,19,1,11224,0,92,1),(1528595,59,1,128,0,1,0),(1560038,19,1,368,0,184,1),(1565431,34,0,21079,0,1,0),(2313389,19,1,11,0,1,0),(2500750,19,1,368,0,184,1),(2536640,19,1,736,0,16,1),(3385788,19,0,2944,0,1,0),(3634435,4,0,179,0,1,0)],
  [(128367,14,1,13659,0,471,0),(513498,19,0,86848,0,1,0),(1006307,14,1,3799,0,131,0),(1363411,29,0,362,0,1,1),(1727838,19,1,736,0,16,1),(1905426,19,0,2944,0,1,0),(2206828,19,1,8464,0,8,1),(2546945,19,0,664,0,1,0),(3256316,19,1,368,0,184,1)],
  [(201903,19,1,368,0,184,1),(382816,4,0,151,0,1,0),(413649,19,1,736,0,16,1),(732355,19,1,368,0,184,1),(1346955,19,1,368,0,184,1),(1404412,74,1,475,0,95,1),(1448672,14,1,471,0,471,0),(1532628,59,1,17792,0,64,1),(1787497,19,1,736,0,16,1),(1866093,19,0,2944,0,1,0),(2439139,19,1,11,0,1,0),(2616788,59,1,7808,0,8,0),(2659041,19,1,736,0,16,1)],
  [(26414,9,0,179,0,1,0),(238384,59,0,3,1,96,1),(515693,14,0,447,0,1,0),(676375,19,0,1576,0,1,0),(1110618,14,1,131,0,131,0),(1248734,24,0,815,0,1,0),(1329954,24,1,103,0,1,0),(1480174,64,1,559,0,1,0),(2245445,19,0,968,0,1,0),(2740847,29,1,66,0,1,0),(2898615,14,0,489,0,1,0),(2990892,69,1,7511,0,29,0),(3308705,19,0,11,0,8,0),(3329375,49,1,410,0,1,0),(3340275,19,0,11,0,8,0),(3368700,24,1,31,0,1,0),(3404064,19,0,11,0,8,0),(3458656,24,1,20935,0,1,0)],
  [(21380,9,1,5206,0,274,0),(153820,19,0,11,0,8,0),(697193,14,0,181,0,1,0),(864034,59,0,1,0,8,1),(910244,19,1,32,0,32,0),(936916,19,1,32,0,32,0),(1022732,19,0,11,0,8,0),(1062124,19,1,32,0,32,0),(1915116,19,1,32,0,32,0),(1990117,9,1,2869,0,1,0),(2044297,29,1,1298,0,11,0),(2317881,34,0,6391,0,1,0),(2988853,4,0,151,0,1,0),(3132475,14,0,489,0,1,0),(3492838,59,0,1,0,8,1),(3527838,14,0,167,0,1,0),(3628231,29,1,22,0,11,0)],
  [(47744,9,1,2831,0,149,0),(80702,19,1,32,0,32,0),(202172,19,0,968,0,1,0),(316537,24,0,24095,0,1,0),(368754,19,1,128,0,8,0),(677510,19,1,32,0,32,0),(1272559,49,1,67,0,1,0),(1340604,44,1,19673,0,103,0),(2259527,19,0,664,0,1,0),(2615740,4,0,191,0,1,0),(2685915,14,1,137,0,1,0),(3443431,24,1,151,0,1,0)],
  [(771860,19,1,32,0,32,0),(800711,24,1,31,0,1,0),(1925095,4,0,163,0,1,0),(2125572,19,0,11,0,8,0),(2140247,89,0,1,0,54,1),(2568807,19,1,488,0,488,0),(2887289,14,0,489,0,1,0),(2959612,19,1,32,0,32,0),(3426526,34,1,2627,0,37,0)],
  [(54056,14,0,181,0,1,0),(474498,49,1,410,0,1,0),(569958,24,1,836215,0,1,0),(879097,19,1,139,0,139,0),(1065416,44,1,519,0,1,0),(1354247,19,1,32,0,32,0),(1358676,29,0,111,0,1,1),(1836394,24,1,14935,0,1,0),(2205381,59,0,4,1,8,1),(2260236,29,1,139,0,1,1),(2313398,19,1,824,0,206,0),(2587464,24,1,3799,0,1,0),(2590532,19,0,151,0,1,0),(2773025,19,0,664,0,1,0),(2875731,19,0,11,0,8,0),(3185953,19,0,11,0,8,0)],
  [(291561,9,1,6574,0,346,0),(615644,19,0,1576,0,1,0),(825064,19,0,2384,0,1,1),(915063,19,0,11,0,8,0),(1734343,19,0,11,0,8,0),(1785661,14,1,471,0,471,0),(1968984,4,0,167,0,1,0),(2233271,59,0,48,1,1776,1),(2671829,19,0,11,0,8,0),(2862061,19,1,488,0,488,0),(3246513,19,1,737,0,1,1),(3432929,59,0,1002,0,1,0),(3596113,34,1,3157,0,287,0)]
]
private def certChunk24 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(78539,44,0,3,0,61,1),(91436,29,0,66,0,1,1),(286843,49,1,67,0,1,0),(389484,54,0,7991,0,1,0),(560740,29,0,66,0,1,1),(798091,19,1,2768,0,2768,0),(1390056,29,0,362,1,362,1),(1400348,9,0,314,0,1,0),(1408197,19,1,32,0,32,0),(1956090,19,0,664,0,1,0),(2016953,14,1,137,0,1,0),(2831442,14,0,139,0,1,0),(3115039,9,1,231629,0,167,0),(3200630,24,1,895,0,1,0)],
  [(246049,19,0,11,0,8,0),(296993,24,1,81103,0,1,0),(487972,19,0,11,0,8,0),(954076,19,0,256,0,1,1),(1102226,24,1,5335,0,1,0),(1191505,44,1,1647,0,1,0),(1950323,19,0,11,0,8,0),(1981905,49,0,37,1,1850,1),(2054945,34,1,1043,0,149,0),(2387420,14,0,447,0,1,0),(2704472,19,0,11,0,8,0),(2810540,19,1,128,0,8,0),(3135276,19,0,11,0,8,0),(3551020,19,1,128,0,8,0)],
  [(106946,19,0,11,0,8,0),(166743,19,1,128,0,8,0),(379059,19,1,32,0,32,0),(474539,19,0,5728,0,1,1),(1044603,19,1,1888,0,16,0),(1271995,4,0,167,0,1,0),(1429454,19,0,11,0,8,0),(1762645,49,1,67,0,1,0),(1832629,24,1,1639,0,1,0),(1919449,4,0,199,0,1,0),(1948041,24,1,55,0,1,0),(2459197,19,0,968,0,1,0),(2888709,59,1,411,0,1,0),(3091786,24,0,56135,0,1,0),(3207284,59,0,2,1,16,1),(3419365,14,1,471,0,471,0),(3540280,9,1,2489,0,131,0),(3641169,9,1,6574,0,346,0)],
  [(106018,19,1,3776,0,16,0),(205887,24,1,55,0,1,0),(822697,59,1,64,0,2,0),(1004000,9,0,314,0,1,0),(1181848,19,0,11,0,8,0),(1289946,19,1,256,0,8,0),(1510809,4,0,139,0,1,0),(2165567,4,0,151,0,1,0),(2241110,14,1,179,0,1,0),(2591244,4,0,179,0,1,0),(2733288,19,0,11,0,8,0),(2906522,19,1,256,0,8,0),(3041363,14,1,193,0,1,0),(3064760,24,0,695,0,1,0),(3322669,29,1,62,0,2,0)],
  [(83463,29,1,371877,0,1,0),(127493,19,0,512,0,1,0),(952269,19,0,398,0,1,0),(1274103,14,0,139,0,1,0),(1651363,14,1,173,0,173,0),(2411355,19,0,151,0,1,0),(2440455,9,0,386,0,1,0),(2563736,14,1,10721,0,1,0),(2773920,29,1,22,0,11,0),(2974366,54,0,121,1,121,1)],
  [(214495,19,1,64,0,32,0),(445890,54,1,131,0,131,0),(452462,24,1,55,0,1,0),(615302,29,0,1,0,111,1),(1001313,59,0,8,0,1,1),(1016187,19,0,11,0,8,0),(1068303,19,1,3904,0,8,0),(1227781,29,1,131,0,131,0),(1313881,54,0,1,0,89,1),(1324583,19,0,11,0,8,0),(1588737,19,0,11,0,8,0),(2260783,19,0,398,0,1,0),(2272432,74,1,53,0,53,0),(2632374,59,0,33216,0,1,0),(2746023,4,0,131,0,1,0),(2994746,14,1,471,0,471,0),(3401397,24,1,55,0,1,0)],
  [(115335,34,1,803,0,11,0),(156109,19,1,128,0,16,0),(222714,14,0,167,0,1,0),(739304,4,0,151,0,1,0),(768793,24,0,167,0,1,0),(1205267,29,1,1441,0,1441,1),(1383585,19,0,193,0,16,0),(1585119,4,0,131,0,1,0),(3028228,24,0,671,0,1,0),(3259883,34,1,803,0,11,0)],
  [(256187,9,0,314,0,1,0),(266778,29,0,173,0,1,0),(360354,19,0,11,0,8,0),(885148,9,1,167,0,167,0),(1647002,9,1,167,0,167,0),(1681661,19,0,412,0,139,0),(1869755,24,1,319,0,1,0),(2811548,49,1,398,0,199,0),(3329246,24,1,319,0,1,0)],
  [(51050,19,0,968,0,1,0),(81636,19,1,87352,0,8,0),(289635,19,1,64,0,32,0),(590207,24,0,671,0,1,0),(1029250,24,1,55,0,1,0),(1149241,4,0,131,0,1,0),(1649768,19,0,11,0,8,0),(1932614,14,1,131,0,131,0),(2225596,19,0,11,0,8,0),(2235486,14,1,131,0,131,0),(2655411,19,1,64,0,32,0),(2770006,14,0,139,0,1,0),(3608668,24,0,815,0,1,0)],
  [(558800,29,1,222,0,1,0),(616877,4,0,199,0,1,0),(950664,19,1,167,0,1,0),(1258897,4,0,131,0,1,0),(1748925,19,0,11,0,8,0),(1824881,24,0,191,0,1,0),(1879256,24,1,55,0,1,0),(2266377,59,1,3488,0,32,1),(2568849,14,0,139,0,1,0),(2806754,24,1,1375,0,1,0),(2869835,69,1,4747,0,1,0),(2921564,19,1,1648,0,16,0),(2981377,49,1,398,0,199,0),(3471238,19,1,128,0,16,0)],
  [(9262,29,1,1529,0,1,0),(467555,29,0,453,0,1,1),(863065,19,0,11,0,8,0),(1022887,24,1,895,0,1,0),(1567288,19,1,824,0,412,0),(3255929,19,1,64,0,32,0),(3615854,29,0,1826,0,1,0)],
  [(586243,19,0,11,0,8,0),(1094031,59,0,1,0,8,1),(1230618,49,0,625,1,625,1),(1401715,89,0,33,0,2,1),(2105489,24,0,4895,0,1,0),(2244194,49,1,386,0,193,0),(2280934,29,0,579,0,1,0),(2317280,19,0,11,0,8,0),(2644342,9,1,382,0,382,0),(2984242,44,1,8791,0,1,0),(3032253,19,0,17536,0,1,0),(3075986,24,1,81103,0,1,0),(3478155,4,0,191,0,1,0)],
  [(120498,34,0,917,0,1,0),(126506,19,1,11,0,1,0),(209281,19,1,11,0,1,0),(267459,74,0,15,0,19,1),(312306,24,1,31,0,1,0),(585215,19,1,64,0,32,1),(634551,14,0,489,0,1,0),(1027646,4,0,179,0,1,0),(1032807,19,1,11,0,1,0),(1179702,24,1,535,0,1,0),(1367331,14,0,181,0,1,0),(1398560,24,1,55,0,1,0),(1581798,24,1,55,0,1,0),(1803850,34,0,781,0,1,0),(1815073,39,0,7526,0,1,0),(1874926,19,1,524,0,1,0),(2424486,24,1,55,0,1,0),(2958858,44,1,327,0,1,0),(3612731,19,1,1888,0,32,1)],
  [(72462,19,1,11,0,1,0),(93000,14,0,139,0,1,0),(120871,49,0,34445,0,2,0),(223526,59,0,4,1,8,1),(600056,54,1,149,0,149,0),(651742,54,0,67,1,67,1),(878529,9,0,197,0,1,0),(883370,19,0,1576,0,1,0),(1157711,19,0,151,0,1,0),(1239659,24,1,31,0,1,0),(1894470,49,0,185,1,370,1),(2119018,29,1,66,0,1,0),(2443430,19,1,334,0,1,0),(3613453,14,0,139,0,1,0)],
  [(237024,34,1,3937,0,1,0),(379441,64,0,1,0,43,1),(623230,29,1,22,0,11,0),(656059,14,1,471,0,471,0),(694254,19,0,664,0,1,0),(888083,4,0,191,0,1,0),(1104029,29,1,22,0,11,0),(1228819,64,0,14527,0,1,0),(1421143,19,1,64,0,32,1),(1916240,44,0,61,0,27,0),(1927021,9,1,274,0,274,0),(2095795,24,1,655,0,1,0),(2222099,14,1,173,0,173,0),(2222792,9,0,314,0,1,0),(2520206,4,0,167,0,1,0),(2536864,9,1,151,0,1,0),(2544232,24,0,167,0,1,0),(2731197,49,1,214,0,1,0),(2785888,44,1,31,0,1,0),(2877849,54,1,517,0,517,1),(3467687,19,0,6592,0,1,0)],
  [(268220,24,1,55,0,1,0),(278038,9,1,131,0,131,0),(481429,9,0,314,0,1,0),(628377,19,1,64,0,32,1),(718186,24,1,55,0,1,0),(844323,19,0,1576,0,1,0),(1065057,19,1,11,0,1,0),(1170908,64,0,4223,0,1,0),(1198815,44,1,5487,0,1,0),(1320860,14,1,131,0,131,0),(1337791,19,1,11,0,1,0),(1421881,19,1,64,0,32,1),(1573543,19,1,11,0,1,0),(1708552,29,1,22,0,1,0),(2093283,74,0,15,1,285,1),(2293525,64,1,201541,0,43,0),(2337235,29,1,22,0,1,0),(2553426,24,1,79,0,1,0),(2661213,29,0,1,0,111,1),(2890891,49,1,362,0,362,0),(3631250,24,1,55,0,1,0)],
  [(124836,29,0,362,0,1,1),(259457,64,0,1027,0,1,1),(728799,19,1,64,0,32,1),(811589,49,1,226,0,226,0),(822742,44,1,53667,0,1,0),(1225894,19,1,11,0,1,0),(1922112,29,0,453,0,11,0),(1968911,19,0,968,0,1,0),(2181069,14,0,181,0,1,0),(2264501,34,1,803,0,11,0),(2320350,19,1,11,0,1,0),(2589123,19,0,151,0,1,0),(2595991,19,1,128,0,16,1)],
  [(320662,9,1,382,0,382,0),(576576,74,1,7505,0,95,1),(637484,29,1,197,0,1,1),(654127,29,1,186,0,186,0),(798487,29,0,3,0,11,1),(824213,19,1,824,0,412,1),(960910,24,1,319,0,1,0),(970707,14,0,489,0,1,0),(978356,24,1,7975,0,1,0),(998901,4,0,163,0,1,0),(1289346,19,1,128,0,16,1),(1350096,19,1,976,0,488,1),(1731644,19,1,11,0,1,0),(1820602,19,1,64,0,32,1),(2465182,24,1,319,0,1,0),(2644876,49,1,410,0,1,0),(2654399,34,1,803,0,11,0),(2777381,19,1,11,0,1,0),(2884422,19,0,968,0,1,0),(2935333,24,1,4495,0,1,0),(3503794,19,0,512,0,1,0)],
  [(210623,19,0,398,0,1,0),(293544,74,0,5,0,19,1),(772074,44,1,2187,0,1,0),(975368,49,1,2419,0,1,0),(1079208,59,1,1208,0,8,1),(1498060,29,0,11,1,11,1),(1666663,19,1,107,0,107,0),(1860360,19,0,193,0,8,1),(2216033,19,1,163,0,1,0),(2419189,19,0,664,0,1,0),(3083859,74,1,95,0,95,0),(3201634,39,1,10561,0,1,0),(3381991,19,1,11,0,1,0),(3608300,24,0,815,0,1,0)],
  [(537437,54,1,121,0,121,0),(719128,24,1,55,0,1,0),(890849,19,0,512,0,1,0),(939211,34,1,583,0,53,0),(1219271,14,1,179,0,1,0),(1624406,19,1,1192,0,149,1),(2277905,19,1,128,0,16,1),(2814282,24,0,191,0,1,0),(2952125,19,1,11,0,1,0),(3012284,19,1,11,0,1,0),(3201474,24,1,31,0,1,0)]
]
private def certChunk25 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(72458,29,1,1146,0,191,1),(95878,49,1,67,0,1,0),(128977,19,1,107,0,107,0),(884197,24,1,55,0,1,0),(1231738,59,0,1,0,8,1),(1512685,49,1,4703185,0,1,0),(2485316,19,1,64,0,32,1),(2834305,34,1,8393,0,763,0),(2931525,19,0,968,0,1,0),(3369687,29,0,186,1,186,1)],
  [(166292,54,1,5,0,5,0),(811063,4,0,199,0,1,0),(892079,9,0,278,0,1,0),(1667756,54,1,5,0,5,0),(2365287,19,1,42244,0,716,0),(2530409,9,1,346,0,346,0),(2889738,24,0,1991,0,1,0)],
  [(76191,4,0,139,0,1,0),(352231,29,1,110,0,1,0),(450370,29,1,75,0,15,0),(452133,29,1,110,0,1,0),(572811,14,1,137,0,1,0),(858858,29,1,110,0,1,0),(965431,29,1,1095,0,5,0),(1073296,34,1,163,0,1,0),(1096172,29,1,110,0,1,0),(1228419,29,0,111,0,5,0),(1431205,29,1,75,0,15,0),(1580238,29,1,6490,0,1,0),(1743251,29,0,1245,0,2,0),(1774963,79,1,3460,0,1,1),(3263837,19,0,122,0,11,0),(3550872,29,0,111,0,5,0),(3563082,29,0,111,0,5,0)],
  [(330054,19,1,11,0,1,0),(681554,19,1,596,0,298,1),(981662,9,1,382,0,382,0),(1418791,39,1,2332,0,1,0),(1440499,4,0,151,0,1,0),(1444872,49,1,107,0,107,0),(1896134,9,1,131,0,131,0),(2075969,19,1,334,0,1,0),(2086379,44,0,169839,0,1,0),(2178341,9,0,278,0,1,0),(2220249,29,0,894,0,1,1),(2944474,19,1,772,0,386,1),(3112425,14,1,471,0,471,0),(3219611,19,1,11,0,1,0),(3286864,54,1,655,0,1,0),(3407855,29,0,375,0,2,0),(3509217,44,1,81,0,27,0)],
  [(164400,24,1,979,0,1,0),(267831,49,1,107,0,107,0),(890084,29,1,110,0,1,0),(906304,54,0,5,1,5,1),(1119387,29,1,75,0,15,0),(1464573,44,1,999,0,1,0),(1477916,69,0,1,1,94,1),(1644600,49,1,107,0,107,0),(2314314,19,1,1474,0,1,0),(2338267,29,0,550,0,1,0),(2531573,44,1,183,0,61,0),(2826417,29,1,75,0,15,0),(2837650,19,1,6908,0,1,0),(3206200,29,1,110,0,1,0),(3277100,9,1,151,0,1,0),(3362450,19,1,128164,0,179,1),(3445689,9,1,346,0,346,0),(3495120,19,1,11,0,1,0)],
  [(306569,19,1,167,0,1,1),(524256,54,1,5,0,5,0),(1638193,19,1,412,0,412,0),(1716294,24,0,167,0,1,0),(1739558,79,1,40,0,1,0),(2144316,19,0,4,0,11,1),(2855761,54,0,5,1,5,1),(2948052,14,1,193,0,1,0),(2966476,29,0,111,0,1,1),(3279560,14,1,9727,0,1,0),(3433638,29,0,111,0,1,1),(3504450,19,1,412,0,412,0)],
  [(86440,29,0,1245,0,2,0),(663431,29,0,111,0,5,0),(1132615,54,1,979,0,1,0),(1785456,29,0,111,0,5,0),(2052956,69,0,74,1,74,1),(2087543,4,0,139,0,1,0),(2272373,69,1,1337,0,1337,1),(2795343,19,0,4,0,11,1),(2911385,79,1,1880,0,1,1),(3055372,19,0,4,0,11,1),(3345357,29,1,310,0,310,0)],
  [(242874,29,1,75,0,15,1),(479384,29,0,375,0,2,0),(766212,79,0,4,0,5,1),(832002,69,0,994,1,994,1),(1016495,54,0,1,1,25,1),(1083223,19,1,716,0,1,0),(1389305,29,1,1095,0,5,1),(1710831,19,0,236,0,1,1),(1836011,29,0,5973,0,1,0),(2308777,44,1,183,0,1,0),(2383811,29,1,110,0,1,1),(2515349,19,0,4,0,67,1),(2778752,54,0,5,1,5,1),(2896260,34,1,4543,0,11,0),(2901787,29,0,158,1,158,1),(3146386,29,0,894,0,1,1),(3439803,29,0,62,0,5,1),(3559277,29,0,62,0,5,1)],
  [(69275,44,0,69651,0,1,0),(204621,29,1,75,0,15,0),(245375,54,0,1,0,179,1),(436693,29,1,110,0,1,0),(1189769,54,0,5,1,5,1),(1676830,24,0,671,0,1,0),(1811531,29,0,375,0,2,0),(1852544,29,0,362,0,15,0),(1877666,29,0,117710,0,1,0),(2550519,9,0,52334,0,1,0),(2580458,29,1,310,0,310,0),(3005573,19,1,412,0,1,0),(3353008,4,0,191,0,1,0)],
  [(50878,19,1,9476,0,46,0),(142019,14,1,173,0,173,0),(354342,4,0,179,0,1,0),(736857,19,0,46,0,11,0),(1674013,19,0,46,0,11,0),(2088700,19,1,5428,0,5428,0),(2165111,24,0,671,0,1,0),(2835622,19,0,8924,0,139,0),(3082649,29,0,62,0,5,1)],
  [(522545,4,0,151,0,1,0),(687380,19,1,167,0,1,1),(773994,14,1,179,0,1,0),(899757,34,1,4543,0,11,0),(921391,24,0,7367,0,1,0),(1222291,14,0,139,0,1,0),(1330761,19,0,5566,0,1,0),(1582717,19,1,2116,0,92,0),(1881408,29,1,75,0,15,0),(1902135,64,0,13,0,43,1),(1907423,29,1,75,0,15,0),(2144320,29,1,26645,0,1,0),(2670529,54,1,25,0,1,0)],
  [(19209,9,1,149,0,149,0),(59007,29,1,75,0,15,1),(127966,29,0,25345,0,1,0),(165538,9,1,274,0,274,0),(446596,54,0,5,1,5,1),(956405,14,0,447,0,1,0),(1420532,4,0,131,0,1,0),(1829208,29,0,62,0,5,1),(2436723,54,1,25,0,1,0),(2915762,29,0,375,0,2,0),(3625060,29,1,110,0,1,1),(3627177,14,1,137,0,1,0)],
  [(36761,64,0,11457823,0,1,1),(864753,24,1,1507,0,1,0),(1813206,19,1,2116,0,1058,0),(2202637,39,0,1793,0,1,0),(2206140,29,0,13310,0,1,0),(2255259,29,0,375,0,2,0),(3486478,9,1,346,0,346,0),(3537914,14,1,137,0,1,0)],
  [(62237,44,0,111,0,1,1),(361236,29,1,110,0,1,1),(494474,14,0,489,0,1,0),(622712,49,1,107,0,107,0),(641553,69,1,358,0,1,0),(1053235,29,1,110,0,1,1),(1247609,29,1,75,0,15,1),(1486673,14,1,131,0,131,0),(1630652,19,1,11,0,1,0),(1640596,19,1,11,0,1,0),(1711503,19,0,3818,0,1,0),(1922923,39,0,584,0,1,0),(2471330,4,0,199,0,1,0),(2700952,19,1,11,0,1,0),(2836954,29,0,9250,0,1,0),(3072923,29,1,1705,0,1,1),(3271476,14,1,179,0,1,0),(3521621,54,0,5,1,5,1)],
  [(227427,19,1,342332,0,46,1),(600896,29,0,550,0,1,0),(632639,9,0,278,0,1,0),(648707,19,1,11,0,1,0),(764692,39,0,584,0,1,0),(1113337,29,1,1095,0,5,0),(1199929,54,1,5,0,5,0),(1517837,44,0,111,0,1,1),(1552324,19,1,11,0,1,0),(1553545,19,0,3818,0,1,0),(1636429,54,1,5,0,5,0),(1706448,54,0,2209,0,5,0),(2160515,54,0,5,1,545,1),(3094380,9,1,149,0,149,0),(3132077,9,1,149,0,149,0),(3594714,89,0,11,1,99,1)],
  [(21222,24,0,43703,0,1,0),(551689,14,0,181,0,1,0),(583748,69,0,1517,0,1,0),(682538,9,1,131,0,131,0),(1109241,54,1,25,0,1,0),(1329939,29,1,110,0,1,1),(1407885,9,1,131,0,131,0),(1554619,54,0,5,1,5,1),(1673989,54,0,5,1,5,1),(1801880,29,1,75,0,15,1),(1916781,34,0,781,0,1,0),(2376974,9,0,314,0,1,0),(2587709,44,1,30411,0,1,0),(3117565,29,1,75,0,15,1),(3122582,49,0,1,1,74,1),(3329358,54,1,5,0,5,0),(3334964,4,0,131,0,1,0),(3539696,19,1,67,0,1,0),(3580050,29,0,375,0,2,0)],
  [(617209,14,1,131,0,131,0),(685893,29,0,550,0,1,0),(1142968,29,1,75,0,15,0),(1406632,9,0,278,0,1,0),(1417113,4,0,167,0,1,0),(1722214,4,0,139,0,1,0),(1992081,29,1,2685,0,15,0),(2034102,64,0,871,0,1,1),(2140416,64,1,107,0,1,0),(2501315,29,1,310,0,310,0),(2778559,54,1,25,0,1,0),(2811318,29,1,75,0,15,0),(2839621,54,0,179,0,1,1),(3111888,19,0,1,0,236,1),(3132385,54,1,5,0,5,0)],
  [(105334,19,0,398,0,1,0),(259480,29,1,110,0,1,0),(330702,29,0,1245,0,2,0),(559805,4,0,167,0,1,0),(2022344,19,1,17582,0,149,0),(2278717,29,1,110,0,1,0),(2596501,19,0,4,0,11,1),(2603102,54,0,5,1,5,1),(3022081,29,0,362,0,15,0),(3380702,9,1,2489,0,131,0),(3418961,49,0,1,1,74,1)],
  [(200676,29,1,75,0,15,1),(594481,24,1,1507,0,1,0),(786273,29,0,173,0,1,0),(1146692,19,1,772,0,193,0),(1486306,29,1,75,0,15,1),(1689223,64,0,533,0,43,0),(2023125,19,0,236,0,11,0),(2239575,54,0,5,1,5,1),(2895167,29,1,66,0,1,0),(3163636,4,0,131,0,1,0),(3245446,29,1,75,0,15,1),(3481879,19,0,4,0,11,1),(3519642,19,0,484,0,1,1),(3623760,54,1,365,0,5,1)],
  [(46301,19,0,4,0,11,1),(143352,29,0,158,1,158,1),(247316,9,1,60287,0,167,0),(290455,14,1,471,0,471,0),(666319,9,1,3173,0,167,0),(691517,19,0,484,0,1,1),(838992,44,0,12231,0,1,0),(1604869,19,0,4,0,11,1),(1959776,9,1,2831,0,149,0),(2515265,4,0,167,0,1,0),(2658021,4,0,163,0,1,0),(2806383,14,1,597,0,597,0),(3086700,49,1,179,0,1,0),(3113855,14,1,193,0,1,0),(3267894,39,0,584,0,1,0),(3351064,19,0,4,0,11,1),(3501412,19,0,4,0,11,1)]
]
private def certChunk26 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(273353,54,1,5,0,5,0),(289966,14,1,597,0,597,0),(483465,19,1,167,0,1,1),(794345,54,1,5,0,5,0),(906533,54,1,5,0,5,0),(1745849,54,0,755,0,1,0),(2307201,24,1,1243,0,1,0),(2595041,29,0,550,0,1,0),(2756744,34,0,407,0,1,0),(3010780,29,1,310,0,310,0),(3270166,24,1,163,0,1,0),(3295298,29,1,310,0,310,0)],
  [(596868,29,0,550,0,1,0),(768747,4,0,139,0,1,0),(878627,24,1,139,0,1,0),(1112941,54,0,5,1,5,1),(1496221,9,0,278,0,1,0),(1510026,54,1,5,0,5,0),(1657172,19,0,692,0,1,1),(1863358,19,1,7442,0,1,0),(2195561,19,0,151,0,1,0),(2295419,14,0,139,0,1,0),(2319243,19,0,692,0,1,1),(2335712,29,0,695,0,1,0),(2409690,4,0,163,0,1,0),(2531683,29,1,31125,0,1,0),(3014166,29,1,501,0,1,0),(3292539,29,0,5973,0,1,0),(3571939,29,1,66,0,1,0)],
  [(20725,39,1,772,0,1,0),(78642,29,0,985,0,1,0),(156484,4,0,131,0,1,0),(317177,54,1,5,0,5,0),(407506,19,1,716,0,1,0),(593343,19,0,236,0,1,1),(1544516,29,0,1826,0,1,0),(2065242,29,1,2445,0,2445,1),(2134097,4,0,163,0,1,0),(2328866,29,0,90885,0,1,0),(2520343,14,1,151,0,1,0),(2670385,29,1,545,0,1,1),(2976713,39,1,772,0,1,0),(3115981,49,0,1,1,74,1),(3345551,19,0,3058,0,1,0),(3387076,74,0,591,0,1,0),(3526215,14,0,181,0,1,0)],
  [(600665,14,0,167,0,1,0),(787228,29,0,111,0,5,0),(862686,9,0,179,0,1,0),(935946,24,1,163,0,1,0),(1380843,54,1,5,0,5,0),(1546070,29,0,375,0,2,0),(1690595,19,1,262,0,1,0),(1953655,29,1,75,0,15,0),(2171763,49,0,1517,0,2,0),(2317192,34,0,1393,0,1,0),(2328477,29,0,1245,0,2,0),(2507780,9,1,131,0,131,0),(2948492,14,0,139,0,1,0),(3126277,54,0,5,1,5,1),(3515935,29,0,550,0,1,0),(3570960,29,1,1850,0,1,0)],
  [(17774,19,0,8492,0,1,0),(294698,29,0,173,0,1,0),(372271,44,1,317367,0,1,0),(479813,29,1,66,0,1,0),(569928,34,1,4543,0,11,0),(676204,54,0,755,0,1,0),(926606,44,0,1359,0,1,1),(1194942,29,0,2725,0,1,0),(1575289,39,0,584,0,1,0),(1580107,29,1,75,0,15,1),(2027857,29,0,13425,0,2,0),(2249592,29,0,550,0,1,0),(2470205,54,0,16685,0,1,0),(2575849,29,1,169035,0,1,1),(3370327,29,0,550,0,1,0)],
  [(36305,34,0,287,0,121,0),(95408,29,1,5475,0,1,1),(683913,24,0,28391,0,1,0),(1791140,74,1,93,0,31,0),(2076010,29,1,110,0,1,1),(2350486,14,1,471,0,471,0),(2689541,4,0,163,0,1,0),(2769213,29,1,4425,0,15,1),(2785411,29,1,110,0,1,1),(3531160,34,1,1337,0,191,0)],
  [(430575,29,1,75,0,15,1),(528443,54,0,5,1,5,1),(535902,19,1,11,0,1,0),(734562,14,1,193,0,1,0),(764888,29,1,2445,0,2445,1),(955104,19,1,163,0,1,0),(1057765,29,0,375,0,2,0),(1087704,19,1,83,0,83,0),(1336155,29,1,75,0,15,1),(2314655,29,1,75,0,15,1),(2540607,74,1,2869,0,1,0),(2679275,9,1,131,0,131,0),(2754545,24,0,4727,0,1,0),(3317481,14,1,193,0,1,0),(3378776,9,0,386,0,1,0),(3393052,54,1,5,0,5,0),(3461402,29,1,110,0,1,1),(3620092,29,0,62,0,5,1)],
  [(878807,29,1,75,0,15,0),(1280671,19,1,11,0,1,0),(1611279,29,0,173,0,1,0),(1719957,19,0,398,0,1,0),(2247956,19,1,11,0,1,0),(2248142,29,1,75,0,15,0),(2862548,19,1,11,0,1,0),(2926692,29,0,2725,0,1,0),(3054993,19,1,11,0,1,0),(3378297,29,1,109150,0,1,0),(3404606,19,1,11,0,1,0),(3536967,29,1,75,0,15,0)],
  [(404463,54,0,5,1,5,1),(615506,29,1,66,0,1,0),(1434341,29,1,1110,0,1,0),(1572806,34,0,917,0,1,0),(2174102,9,0,278,0,1,0),(2598194,29,1,75,0,15,1),(3376147,14,1,179,0,1,0)],
  [(97599,19,0,147496,0,1,0),(213947,29,1,75,0,15,0),(377154,19,1,32,0,32,0),(384012,19,1,139,0,139,0),(852879,29,1,1095,0,5,0),(1030625,29,1,110,0,1,0),(1303983,19,1,488,0,488,0),(1377966,9,0,278,0,1,0),(1592640,54,0,5,1,5,1),(1624389,14,0,447,0,1,0),(1725125,54,1,5,0,5,0),(1890008,14,1,471,0,471,0),(2161857,29,0,695,0,1,0),(2207664,39,1,1903,0,1,0),(2399250,19,0,11,0,8,0),(2546352,29,0,375,0,2,0),(2690430,19,1,64,0,16,0),(3198189,29,1,835,0,1,0)],
  [(17988,19,0,11,0,8,0),(190268,49,0,1,1,74,1),(275114,19,0,151,0,1,0),(491761,19,1,128,0,8,0),(616376,49,0,4141,1,8282,1),(935035,44,0,139,0,81,0),(1101244,29,1,75,0,15,1),(1108325,19,0,5728,0,1,1),(1222103,4,0,191,0,1,0),(1241046,59,1,16,0,8,0),(1255566,39,1,2332,0,1,0),(1657415,54,1,4525,0,1,1),(2159460,24,1,319,0,1,0),(2496088,4,0,151,0,1,0),(2590922,19,1,1192,0,8,0),(3000210,44,0,3,0,61,1),(3463406,54,0,5,1,545,1)],
  [(633774,29,1,545,0,1,0),(962972,54,0,5,1,5,1),(1523421,34,1,163,0,1,0),(1595842,9,1,149,0,149,0),(1695077,9,0,314,0,1,0),(1956884,4,0,191,0,1,0),(2071728,19,1,278,0,139,0),(2206413,19,0,11,0,8,0),(2630348,29,0,550,0,1,0),(2704672,14,0,489,0,1,0),(2756760,29,1,110,0,1,0),(2797805,54,0,5,1,5,1),(3045458,29,0,695,0,1,0),(3145351,19,0,11,0,8,0)],
  [(523891,44,0,131,0,1,0),(792470,14,1,193,0,1,0),(797156,19,0,664,0,1,0),(1013003,29,0,111,0,1,1),(1454692,54,0,5,1,5,1),(1648256,14,0,139,0,1,0),(1768307,29,1,110,0,1,1),(2031752,24,0,191,0,1,0),(2393000,14,1,137,0,1,0),(2447246,19,1,64,0,32,0),(2987111,19,0,664,0,1,0),(3443215,9,0,278,0,1,0),(3593069,19,0,11,0,8,0),(3620931,14,1,137,0,1,0)],
  [(66850,24,1,151,0,1,0),(260714,29,1,110,0,1,0),(650252,49,0,1,0,83,1),(1221635,4,0,151,0,1,0),(1570107,24,0,11,0,1,1),(2215345,24,1,79,0,1,0),(2345253,4,0,139,0,1,0),(2584918,44,1,183,0,61,0),(2682884,4,0,139,0,1,0),(3065763,9,0,386,0,1,0),(3517745,24,0,11,0,1,1)],
  [(185393,29,1,110,0,1,1),(240965,29,1,110,0,1,1),(415792,19,1,256,0,8,1),(930626,19,0,968,0,1,0),(1350678,29,0,5973,0,1,0),(1474434,24,0,191,0,1,0),(1618818,29,0,579,0,1,0),(1883236,54,1,5,0,5,0),(2443429,29,1,1705,0,1,1),(3094875,59,0,1002,0,1,0),(3332955,29,1,110,0,1,1),(3480729,24,1,31,0,1,0),(3486180,19,0,107,0,32,1)],
  [(219855,19,0,664,0,1,0),(438035,29,1,110,0,1,1),(662850,14,0,167,0,1,0),(794419,9,0,278,0,1,0),(1382138,19,1,262,0,1,0),(2231634,19,0,11,0,8,0),(2597538,19,0,11,0,8,0),(2892458,19,1,21712,0,16,0),(3041754,19,1,368,0,184,0),(3042818,19,0,11,0,8,0),(3067887,19,0,11,0,8,0),(3224504,14,0,139,0,1,0),(3625964,19,0,16928,0,1,0)],
  [(53539,19,0,11,0,8,0),(162802,19,0,11,0,8,0),(455372,24,0,11,0,1,1),(1170488,19,0,151,0,1,0),(1255025,19,0,968,0,1,0),(1322763,19,0,11,0,8,0),(1410675,9,0,314,0,1,0),(1846531,19,1,21712,0,16,0),(2118025,19,0,2944,0,1,0),(2298590,29,1,110,0,1,0),(2708079,19,1,8464,0,8,0),(3100001,19,1,1472,0,8,0),(3412828,29,0,111,0,5,0)],
  [(600259,19,0,2944,0,1,0),(959935,19,1,736,0,16,1),(1708023,19,1,736,0,16,1),(1991022,54,1,5,0,5,0),(2899091,9,1,167,0,167,0),(2967131,19,1,1472,0,8,1),(3534244,19,1,11,0,1,0)],
  [(480090,19,1,11,0,1,0),(600274,19,1,736,0,16,1),(1030962,14,0,573,0,1,0),(1477623,4,0,199,0,1,0),(1717842,19,1,736,0,16,1),(1821818,19,1,736,0,16,1),(1954517,49,0,1,1,74,1),(2608028,19,1,368,0,184,1),(2748454,9,1,346,0,346,0),(2774526,19,0,2944,0,1,0),(2897148,19,1,368,0,184,1),(3103337,19,1,11,0,1,0),(3244732,19,1,368,0,184,1),(3373321,19,1,11,0,1,0),(3478239,4,0,139,0,1,0),(3494518,19,1,1472,0,8,1)],
  [(224524,54,0,5,1,5,1),(1533206,14,1,179,0,1,0),(1565327,19,1,1952,0,16,0),(1641997,29,1,62,0,2,0),(2166650,24,1,31,0,1,0),(2281457,9,1,151,0,1,0),(2293403,14,1,137,0,1,0),(2458103,29,1,1023,0,1,0),(2942326,54,0,67,0,5,1),(3490953,19,0,11,0,8,0)]
]
private def certChunk27 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(262967,19,0,14344,0,1,0),(341626,14,0,139,0,1,0),(637193,19,0,512,0,1,0),(720504,9,1,131,0,131,0),(1287418,19,1,1544,0,193,0),(1362596,24,1,319,0,1,0),(1547195,14,0,167,0,1,0),(2192905,19,0,512,0,1,0),(2236527,29,1,110,0,1,1),(2424619,49,0,1,1,74,1),(3014436,29,1,110,0,1,1),(3173669,24,1,319,0,1,0),(3455573,24,1,31,0,1,0),(3528945,19,1,3776,0,16,0)],
  [(263201,19,0,664,0,1,0),(523308,29,0,2985,0,2,0),(660714,24,0,191,0,1,0),(810869,14,1,597,0,597,0),(1211872,29,1,75,0,15,0),(1352966,29,1,110,0,1,0),(1433618,19,1,824,0,412,0),(1657094,24,0,107,0,1,1),(1799748,69,1,262,0,1,0),(1851929,9,0,179,0,1,0),(2221707,19,0,11,0,8,0),(2234220,29,1,110,0,1,0),(2289951,19,0,11,0,8,0),(2522742,24,1,79,0,1,0),(2704531,24,0,131,0,1,1),(2995580,54,0,5,1,5,1),(3531178,39,1,9964,0,94,0)],
  [(141537,29,1,75,0,15,1),(294318,19,0,193,0,8,1),(339251,24,0,107,0,1,1),(401775,29,1,62,0,2,0),(417886,29,1,66,0,1,0),(622765,14,0,447,0,1,0),(1366177,29,1,75,0,15,1),(1455519,49,0,1,1,74,1),(2202807,29,1,75,0,15,1),(3253349,19,0,512,0,1,0),(3300620,24,0,11,0,1,1),(3557543,4,0,131,0,1,0)],
  [(64365,29,1,110,0,1,1),(519135,24,1,319,0,1,0),(557919,14,0,118803,0,1,0),(658855,9,0,179,0,1,0),(845351,24,1,319,0,1,0),(1376874,29,1,110,0,1,1),(1488990,24,0,2759,0,1,0),(1787696,19,1,11,0,1,0),(1997981,34,0,407,0,1,0),(2115485,19,1,11,0,1,0),(2527149,19,1,11,0,1,0),(3011320,4,0,139,0,1,0)],
  [(686790,24,0,11,0,1,1),(886553,29,1,110,0,1,0),(1513063,19,1,11,0,1,0),(1650319,54,0,5,1,5,1),(1949868,29,1,110,0,1,0),(2173053,54,1,545,0,5,0),(2798634,54,1,295,0,1,0),(2884227,19,1,1192,0,149,1),(2888487,29,1,110,0,1,0),(2951385,19,0,716,0,139,0),(3137641,54,0,11,0,25,1),(3308571,19,1,11,0,1,0),(3311024,19,1,11,0,1,0)],
  [(74938,19,1,32,0,32,0),(530331,79,1,20,0,1,0),(1130482,19,1,32,0,32,0),(1356361,29,1,66,0,1,0),(1362239,29,1,75,0,15,1),(1487627,9,1,7258,0,382,0),(2113381,29,1,66,0,1,0),(2153526,19,0,512,0,1,0),(2335620,34,1,2627,0,37,0),(2483326,9,1,5206,0,274,0),(2712394,14,0,139,0,1,0),(2996775,54,1,1175,0,5,0),(3156728,24,0,11,0,1,1),(3171980,9,0,278,0,1,0)],
  [(421776,19,1,32,0,32,0),(595216,19,1,32,0,32,0),(642422,24,0,167,0,1,0),(657998,24,1,319,0,1,0),(710191,29,0,62,0,5,1),(730755,29,1,110,0,1,1),(789983,9,1,3173,0,167,0),(1250653,4,0,179,0,1,0),(1554867,29,0,111,0,1,1),(1694557,29,0,158,1,158,1),(1730373,4,0,179,0,1,0),(2183221,29,1,1095,0,5,1),(2199237,54,0,5,1,5,1),(2415136,19,1,32,0,32,0),(2545890,29,1,2445,0,2445,1),(2812117,14,0,447,0,1,0),(2898112,19,0,11,0,8,0),(3096025,49,1,326,0,1,0),(3481665,24,1,319,0,1,0)],
  [(526,29,1,75,0,15,0),(76860,19,1,32,0,32,0),(483746,19,1,2192,0,16,0),(534529,9,1,6574,0,346,0),(724914,24,0,11,0,1,1),(834877,19,1,1096,0,1096,0),(1136135,19,0,11,0,8,0),(1546104,19,1,128,0,8,0),(1891977,54,1,546865,0,1,0),(2070718,24,0,179,0,1,1),(2694514,34,0,6391,0,1,0),(2764292,19,1,32,0,32,0),(2827289,24,1,31,0,1,0),(2853282,24,0,11,0,1,1),(2958308,19,1,32,0,32,0),(3099242,24,1,1903,0,1,0),(3549010,4,0,163,0,1,0)],
  [(357778,19,1,167,0,1,1),(742627,29,0,550,0,1,0),(804990,54,0,5,1,5,1),(1455499,29,0,158,1,158,1),(1839332,19,0,11,0,8,0),(1946613,34,0,407,0,1,0),(2402718,54,0,121,0,5,1),(2562803,29,0,111,0,1,1),(2689407,24,1,103,0,1,0),(2795433,24,1,319,0,1,0),(2875299,29,1,1965,0,5,1),(3009018,54,0,1,1,25,1),(3365274,19,0,11,0,8,0),(3535219,29,1,1705,0,1,1),(3634582,19,1,131,0,1,0)],
  [(21467,4,0,151,0,1,0),(219473,34,0,407,0,1,0),(470758,14,0,223,0,1,0),(695234,29,1,75,0,15,0),(1227331,9,1,2869,0,1,0),(1308772,19,0,968,0,1,0),(1316341,4,0,191,0,1,0),(1326587,4,0,167,0,1,0),(1466325,19,0,11,0,8,0),(1629500,19,0,256,0,1,1),(1909081,29,1,110,0,1,0),(2001778,29,1,110,0,1,0),(2086030,79,1,530,0,1,0),(2854964,19,1,64,0,16,0),(3001769,14,1,471,0,471,0),(3336083,19,0,11,0,8,0)],
  [(38855,29,0,302,0,15,1),(315045,19,1,64,0,32,0),(908118,29,0,375,0,2,0),(1273340,34,1,3157,0,287,0),(1414856,9,1,131,0,131,0),(1501672,19,0,664,0,1,0),(1777687,29,1,1705,0,1,1),(1907999,14,1,151,0,1,0),(3457700,19,0,11,0,8,0)],
  [(240491,29,0,375,0,2,0),(527816,29,0,550,0,1,0),(1278726,19,0,664,0,1,0),(2055048,34,1,3157,0,287,0),(2493235,19,0,11,0,8,0),(2532940,14,0,489,0,1,0),(2650228,79,1,1525,0,25,0),(2747165,29,1,110,0,1,0),(2783788,19,0,151,0,1,0),(2799195,29,1,110,0,1,0),(2803238,54,1,5,0,5,0),(2810333,54,1,5,0,5,0),(2975195,29,1,110,0,1,0),(3040436,4,0,179,0,1,0),(3121319,29,0,19690,0,1,0)],
  [(977333,19,1,11,0,1,0),(1421666,24,1,79,0,1,0),(1659369,24,0,11,0,1,1),(2051142,14,1,151,0,1,0),(2218551,19,1,11,0,1,0),(2583553,19,1,11,0,1,0),(2615654,24,0,11,0,1,1),(2818263,24,1,199,0,1,0),(2881472,14,1,193,0,1,0)],
  [(17030,29,1,75,0,15,1),(207582,19,0,968,0,1,0),(478009,19,1,2384,0,8,1),(1014190,19,1,11,0,1,0),(1152206,19,0,151,0,1,0),(1457348,24,1,3799,0,1,0),(1587304,24,1,319,0,1,0),(1659200,24,1,319,0,1,0),(1688214,29,0,1245,0,2,0),(2000101,24,1,319,0,1,0),(2364958,24,0,191,0,1,0),(2405020,29,1,75,0,15,1),(2766983,9,1,274,0,274,0),(2885678,24,1,319,0,1,0),(2928072,24,1,319,0,1,0),(3201111,19,0,6592,0,1,0),(3335798,24,0,671,0,1,0)],
  [(13458,19,1,18952,0,8,0),(52717,19,1,8464,0,8,0),(121876,29,0,62,0,5,1),(496332,29,0,550,0,1,0),(506078,9,1,151,0,1,0),(682194,9,0,197,0,1,0),(890572,29,0,550,0,1,0),(1293711,19,1,167,0,1,0),(1422669,19,0,1177,0,1,0),(1634648,34,0,407,0,1,0),(1691259,14,1,137,0,1,0),(2144939,19,0,2944,0,1,0),(2918823,19,0,11,0,8,0),(3101847,19,1,736,0,16,0),(3127738,24,1,319,0,1,0),(3399441,19,1,368,0,184,0),(3550127,19,1,736,0,16,0)],
  [(368199,19,1,1472,0,8,0),(936472,14,0,573,0,1,0),(1097753,19,1,368,0,184,0),(1187700,29,0,111,0,5,0),(1600455,19,1,1472,0,8,0),(1927020,4,0,151,0,1,0),(1955521,19,1,368,0,184,0),(2375424,19,0,151,0,1,0),(2924549,19,1,368,0,184,0),(2993442,24,0,11,0,1,1),(3168230,24,1,31,0,1,0),(3548355,14,1,137,0,1,0)],
  [(47243,19,1,368,0,184,1),(60360,19,1,11,0,1,0),(243703,9,0,197,0,1,0),(700702,14,1,193,0,1,0),(891798,24,1,319,0,1,0),(1234638,14,1,131,0,131,0),(1402262,14,0,167,0,1,0),(1408466,59,1,37,0,1,0),(1708821,19,0,512,0,1,0),(1896160,24,1,3103,0,1,0),(2015115,19,1,11,0,1,0),(2047510,19,1,11,0,1,0),(2097627,19,0,65872,0,1,0),(2260152,4,0,167,0,1,0),(2448108,19,1,11,0,1,0),(2486655,14,0,573,0,1,0),(2578775,19,1,21712,0,16,1),(2900184,24,0,4727,0,1,0),(2922527,19,1,11,0,1,0),(3251251,9,1,149,0,149,0),(3278728,54,0,5,1,5,1),(3460383,19,0,968,0,1,0),(3586619,4,0,131,0,1,0),(3632929,9,1,346,0,346,0)],
  [(96291,44,0,3,0,61,1),(369539,19,1,17848,0,184,1),(388478,19,1,736,0,16,1),(864144,19,1,368,0,184,1),(1246857,14,1,151,0,1,0),(1276098,19,0,16928,0,1,0),(1807057,24,0,11,0,1,1),(1950165,14,0,489,0,1,0),(2462217,14,1,131,0,131,0),(2524868,9,1,167,0,167,0),(2979765,19,1,334,0,1,0),(3039571,19,1,11,0,1,0),(3155655,29,1,1965,0,5,0),(3225933,19,1,11,0,1,0),(3347222,19,1,736,0,16,1),(3549980,19,1,22448,0,8,1),(3637042,14,0,573,0,1,0)],
  [(27985,24,1,319,0,1,0),(394445,19,0,664,0,1,0),(397649,24,1,31,0,1,0),(868429,24,1,319,0,1,0),(1040850,19,1,976,0,488,0),(1377683,24,1,31,0,1,0),(1532263,29,1,75,0,15,1),(1657169,54,1,25,0,1,0),(1906913,29,1,75,0,15,1),(2241818,19,1,57584,0,16,0),(2314093,19,1,48616,0,206,0),(2413838,19,0,11,0,8,0),(2599781,54,1,5,0,5,0),(2667420,54,0,5,1,545,1),(2973678,29,0,550,0,1,0),(3391210,19,0,968,0,1,0),(3569200,19,1,7552,0,8,0)],
  [(585014,19,0,11,0,8,0),(1590954,54,1,655,0,1,0),(1701404,19,0,11,0,8,0),(1733952,19,1,3104,0,32,0),(1827684,19,0,11,0,8,0),(1911716,19,1,256,0,8,0),(2222968,84,0,211259,0,1,0),(2335092,19,0,11,0,8,0),(3075337,19,0,968,0,1,0),(3246522,24,0,11,0,1,1),(3350611,14,0,489,0,1,0),(3435068,19,1,64,0,32,0),(3565401,24,0,11,0,1,1)]
]
private def certChunk28 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(103994,9,1,151,0,1,0),(148854,24,0,167,0,1,0),(157703,29,0,550,0,1,0),(192144,29,1,66,0,1,0),(884642,14,1,151,0,1,0),(1156806,14,0,489,0,1,0),(1235593,29,0,550,0,1,0),(1448047,9,1,167,0,167,0),(1789825,24,0,11,0,1,1),(2273344,29,1,3894,0,1,0),(3279496,9,1,346,0,346,0),(3325780,24,0,2759,0,1,0),(3343682,19,0,11,0,8,0),(3583943,29,0,375,0,2,0)],
  [(15176,54,1,25,0,1,0),(142996,19,1,3904,0,8,1),(431308,19,1,11,0,1,0),(617649,39,1,70543,0,1,0),(804219,19,1,11,0,1,0),(945404,19,1,11,0,1,0),(1097909,54,1,5,0,5,0),(1407858,24,0,11,0,1,1),(1417750,24,0,107,0,1,1),(1662616,29,1,62,0,2,0),(2031231,29,0,695,0,1,0),(2395950,29,1,75,0,15,1),(2571590,29,0,2725,0,1,0),(2789334,19,1,11,0,1,0),(3313828,19,1,64,0,32,1)],
  [(58318,14,1,471,0,471,0),(139925,29,0,1245,0,2,0),(209004,44,1,31,0,1,0),(393245,19,1,11,0,1,0),(422478,14,1,16637,0,131,0),(517997,39,0,151,0,44,0),(665229,24,0,4031,0,1,0),(1223745,19,1,11,0,1,0),(1469700,24,1,3103,0,1,0),(2583158,19,1,11,0,1,0),(3197159,24,0,1727,0,1,0),(3423627,19,0,151,0,1,0),(3535570,19,1,64,0,32,1),(3589879,54,0,5,1,5,1)],
  [(130029,19,1,11,0,1,0),(594978,19,1,1888,0,32,1),(855139,29,1,310,0,310,0),(972827,19,1,11,0,1,0),(973257,29,1,1850,0,1,0),(1143924,24,0,167,0,1,0),(1275894,19,1,64,0,32,1),(2455331,44,0,9,0,139,1),(2978765,14,0,489,0,1,0),(3124461,14,1,131,0,131,0),(3466483,19,1,11,0,1,0),(3496274,24,0,11,0,1,1),(3502811,29,1,110,0,1,0)],
  [(84964,19,0,1815848,0,1,0),(184080,24,1,103,0,1,0),(306897,24,1,319,0,1,0),(311776,54,0,5,1,5,1),(730207,19,0,11,0,8,0),(1515671,19,1,32,0,32,0),(1543074,19,0,11,0,8,0),(2102621,29,0,579,0,1,0),(2233704,24,1,31,0,1,0),(2247550,24,0,671,0,1,0),(2248360,9,1,1879366,0,274,0),(2542917,4,0,191,0,1,0),(2619240,9,1,53789,0,149,0),(2636208,14,1,151,0,1,0),(2953834,24,1,31,0,1,0),(3402293,29,0,111,0,1,1),(3496542,19,0,11,0,8,0)],
  [(734798,24,1,2263,0,1,0),(1267515,19,1,32,0,32,0),(1708550,19,0,11,0,8,0),(2548340,29,1,110,0,1,0),(2821542,29,1,2445,0,2445,0),(3021062,24,0,11,0,1,1),(3069086,9,1,2831,0,149,0)],
  [(102911,9,1,5206,0,274,0),(215786,19,1,167,0,1,1),(228249,19,1,209336,0,1096,0),(684312,19,1,32,0,32,0),(830598,24,0,11,0,1,1),(1099579,29,0,695,0,1,0),(1398264,4,0,179,0,1,0),(1662800,19,0,11,0,8,0),(2233453,29,0,19690,0,1,0),(2288063,14,1,179,0,1,0),(2742651,24,0,11,0,1,1),(2753273,14,0,167,0,1,0),(2774026,4,0,163,0,1,0),(2858908,19,0,6592,0,1,0),(2871722,19,0,11,0,8,0),(3120416,19,1,32,0,32,0)],
  [(143682,19,0,5566,0,1,0),(644259,19,0,5566,0,1,0),(1266417,54,0,1,1,25,1),(1279145,29,0,695,0,1,0),(1442352,54,0,11,0,25,1),(1532625,29,1,110,0,1,0),(2180855,9,1,6574,0,346,0),(2669314,29,0,314,0,5,0),(3359098,29,1,110,0,1,0),(3402684,54,1,3355,0,1,0)],
  [(517500,29,0,62,0,5,1),(1423669,34,1,4543,0,11,0),(1620758,19,0,46,0,11,0),(1954290,49,1,382,0,1,0),(2190630,29,0,10758,0,1,0),(2289503,9,1,3173,0,167,0),(2394079,54,1,45925,0,1,0),(2479296,19,1,5428,0,5428,0),(2665099,19,1,131,0,1,0),(2725623,29,1,75,0,15,1),(3081724,19,0,151,0,1,0),(3456054,89,1,1773,0,1,0),(3612661,19,1,5612,0,92,0)],
  [(41441,19,0,46,0,11,0),(51385,19,0,46,0,11,0),(56105,29,0,579,0,1,0),(646576,19,1,559084,0,46,0),(798940,29,1,110,0,1,0),(1071636,19,0,398,0,1,0),(2113770,29,1,110,0,1,0),(2385123,19,0,46,0,11,0),(2561672,29,1,75,0,15,0),(2648015,54,0,5,1,5,1)],
  [(273318,9,0,274,0,149,0),(309808,29,1,2685,0,15,1),(316642,29,1,110,0,1,1),(336109,19,0,3818,0,1,0),(450020,29,1,75,0,15,1),(1611258,29,1,1095,0,5,1),(1714431,9,0,314,0,1,0),(1985991,19,1,5612,0,2806,0),(2876518,29,0,869,0,1,0),(3081628,44,1,519,0,1,0),(3423328,14,1,131,0,131,0)],
  [(539703,29,0,314,0,1,1),(892665,14,0,573,0,1,0),(942181,14,1,131,0,131,0),(1006125,14,1,193,0,1,0),(1312046,54,1,5,0,5,0),(1365852,19,1,13708,0,46,1),(1454713,19,0,3818,0,1,0),(2202875,19,0,3818,0,1,0),(2855615,29,0,1826,0,1,0),(3590313,9,1,151,0,1,0)],
  [(69324,29,1,75,0,15,0),(122522,4,0,163,0,1,0),(392855,19,1,11,0,1,0),(649264,19,1,163,0,1,0),(1036609,14,1,131,0,131,0),(1041667,24,1,12403,0,1,0),(1220413,29,1,110,0,1,0),(1336973,29,0,111,0,5,0),(1868959,29,1,1850,0,1,0),(2175228,4,0,191,0,1,0),(2295119,29,0,173,0,1,0),(2347278,54,0,5,1,5,1),(2456476,64,1,67,0,1,0),(2546518,29,1,110,0,1,0),(2851431,54,0,121,0,5,1),(3439987,19,0,82478,0,1,0),(3443318,54,1,835,0,1,0)],
  [(85928,4,0,191,0,1,0),(99647,29,1,1095,0,5,1),(126695,14,0,447,0,1,0),(242096,54,0,5,1,815,1),(293491,44,1,79119,0,1,0),(324899,29,1,110,0,1,1),(1222679,4,0,163,0,1,0),(1549765,49,0,1517,0,2,0),(2065539,29,1,110,0,1,1),(2417391,19,0,1,0,236,1),(2434881,14,0,167,0,1,0),(2711382,24,0,97991,0,1,0),(3005478,29,0,550,0,1,0),(3081285,14,1,17161,0,1,0)],
  [(462058,54,1,5,0,5,0),(750234,19,1,428,0,1,0),(820463,29,1,110,0,1,0),(937056,19,1,428,0,1,0),(967943,44,1,31,0,1,0),(1069704,79,1,428,0,1,0),(1077130,29,1,75,0,15,0),(1233582,34,0,763,0,121,0),(1484460,29,1,75,0,15,0),(1598796,79,1,106,0,1,0),(1690569,19,1,67,0,1,0),(2105860,29,0,2985,0,2,0),(2508462,64,1,43,0,1,0),(2763333,44,0,3,0,193,1),(3338759,19,0,1,0,236,1)],
  [(599425,79,1,1880,0,1,1),(683323,19,0,4,0,11,1),(915781,29,0,695,0,1,0),(1591313,29,1,110,0,1,0),(1735462,9,0,386,0,1,0),(1807259,19,1,737,0,1,1),(2020709,14,0,139,0,1,0),(2268864,54,0,5,1,5,1),(2830071,4,0,139,0,1,0),(3272550,54,0,5,1,5,1)],
  [(14910,4,0,191,0,1,0),(81403,29,1,298,0,1,0),(102825,19,0,151,0,1,0),(311621,19,0,484,0,1,1),(336102,29,1,1023,0,1,0),(588315,19,1,1991,0,1,1),(701041,54,0,5,1,5,1),(757804,24,0,2759,0,1,0),(1981839,19,0,4,0,11,1),(2015500,9,1,5206,0,274,0),(2506803,19,0,12463,0,1,0),(2610521,69,0,203,0,142,0),(2682718,54,0,5,1,5,1),(2994081,19,0,4,0,11,1),(3215545,54,0,1,1,25,1),(3458889,29,1,75,0,15,1),(3638574,14,1,193,0,1,0)],
  [(19162,54,0,103,0,5,0),(567928,54,1,5,0,5,0),(933547,14,1,173,0,173,0),(1720663,4,0,151,0,1,0),(2158015,4,0,139,0,1,0),(2506487,29,1,110,0,1,1),(2619155,34,0,71,0,31,0),(2679099,29,0,550,0,1,0),(2826802,24,0,9167,0,1,0),(2881174,19,0,4,0,11,1),(3184984,29,1,5475,0,1,1),(3579883,19,0,4,0,11,1)],
  [(118667,39,1,772,0,1,0),(489566,29,1,1095,0,5,0),(691986,29,1,2445,0,2445,0),(814463,14,1,151,0,1,0),(888833,74,0,41,0,33,0),(1217986,14,1,193,0,1,0),(1366310,84,1,817,0,19,0),(1419331,54,0,5,1,5,1),(1893892,54,0,5,1,5,1),(2010638,54,1,365,0,5,0),(2125885,24,1,979,0,1,0),(2329204,29,1,4425,0,15,0),(3089507,14,1,193,0,1,0),(3532243,54,1,61,0,1,0)],
  [(225214,54,1,5,0,5,0),(307581,29,1,75,0,15,1),(668700,59,0,193,1,386,1),(1576903,14,0,447,0,1,0),(1853135,19,1,298,0,1,0),(2235362,19,1,262,0,1,1),(2490848,34,1,2101,0,1,0),(3023726,19,0,236,0,1,1),(3196478,19,0,236,0,1,1),(3444967,29,1,1687282,0,2,0)]
]
private def certChunk29 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(862380,24,0,167,0,1,0),(863948,19,0,1,0,107,1),(1225520,54,1,5,0,5,0),(1704093,19,0,236,0,1,1),(1962298,9,0,197,0,1,0),(1995043,24,0,191,0,1,0),(2485766,29,0,62,0,5,1),(2611820,29,1,545,0,1,1),(3003629,29,1,110,0,1,1)],
  [(66336,29,0,111,0,5,0),(386655,9,0,278,0,1,0),(491554,44,0,2727,0,1,0),(1189458,29,1,75,0,15,0),(1538412,29,0,1245,0,2,0),(1634035,29,1,18290,0,310,0),(1644656,19,0,125836,0,1,0),(1950709,29,1,110,0,1,0),(2483065,4,0,151,0,1,0),(2764758,29,1,75,0,15,0),(2832483,29,1,75,0,15,0),(2909554,54,1,25,0,1,0),(2936214,39,0,584,0,1,0),(3224116,44,1,81,0,27,0),(3319513,24,0,1199,0,1,0),(3590650,4,0,151,0,1,0)],
  [(83519,4,0,139,0,1,0),(126089,54,1,5,0,5,0),(333177,54,0,5,1,5,1),(511485,29,1,75,0,15,1),(622004,24,1,979,0,1,0),(709966,49,1,12091,0,107,0),(725509,54,0,103,0,5,0),(793589,54,1,5,0,5,0),(1900829,34,1,163,0,1,0),(1926887,19,0,692,0,11,0),(2066904,54,0,5,1,5,1),(2132422,74,1,1023,0,3,0),(3127532,29,1,66,0,1,0),(3282676,29,1,66,0,1,0)],
  [(261109,34,1,19663,0,2809,0),(969428,29,0,894,0,1,1),(1166488,34,1,197,0,1,0),(1285926,4,0,151,0,1,0),(1563244,54,0,755,0,1,0),(2750144,34,0,917,0,1,0),(2915993,19,0,8492,0,1,0)],
  [(97771,59,0,12,0,31,1),(143895,19,1,11,0,1,0),(224293,59,0,158,1,316,1),(327563,54,1,5,0,5,0),(446703,19,1,11,0,1,0),(559998,4,0,179,0,1,0),(610018,9,1,382,0,382,0),(698196,19,1,11,0,1,0),(1027952,44,0,243,0,1,1),(1396435,29,1,75,0,15,0),(1584238,59,0,4,1,244,1),(2067545,29,1,75,0,15,0),(2747924,44,0,193,0,27,0)],
  [(148693,14,0,167,0,1,0),(225402,29,1,75,0,15,1),(937470,4,0,191,0,1,0),(1616409,19,0,8492,0,1,0),(1702659,49,1,28702,0,254,0),(2181621,19,0,8549,0,1,0),(2225797,29,0,375,0,2,0),(3090398,14,0,167,0,1,0),(3134453,19,1,11,0,1,0),(3339140,29,0,302,1,302,1),(3381681,4,0,151,0,1,0)],
  [(1376805,9,1,274,0,274,0),(1609287,19,1,83,0,83,0),(1854592,29,1,75,0,15,1),(2345690,19,0,398,0,1,0),(2917767,4,0,151,0,1,0),(3240683,9,1,167,0,167,0),(3550564,14,1,151,0,1,0)],
  [(345243,44,0,2619,0,1,1),(908930,9,1,151,0,1,0),(1059115,44,0,519,0,1,1),(1667187,9,1,149,0,149,0),(2193177,44,1,999,0,1,0),(2335176,24,0,167,0,1,0),(2860041,29,0,111,0,1,1),(3317000,29,1,110,0,1,1),(3349566,29,1,75,0,15,1),(3471752,29,0,158,1,158,1)],
  [(14665,54,0,5,1,5,1),(160402,14,1,137,0,1,0),(322487,79,1,10,0,1,0),(324519,19,1,772,0,386,0),(382123,4,0,151,0,1,0),(499276,29,1,110,0,1,0),(1171006,54,0,1331,0,1,1),(1380226,34,1,1337,0,191,0),(1536766,54,0,5,1,5,1),(1719712,54,0,5,1,5,1),(1865954,4,0,191,0,1,0),(1968378,4,0,151,0,1,0),(2070222,29,0,111,0,5,0),(2154556,29,1,110,0,1,0),(2413631,29,1,2445,0,2445,0),(2908995,24,0,191,0,1,0)],
  [(141795,4,0,131,0,1,0),(195048,19,1,11,0,1,0),(261461,14,0,489,0,1,0),(467950,14,0,181,0,1,0),(777894,19,1,11,0,1,0),(1718251,19,1,11,0,1,0),(1732967,34,0,1903,0,1,0),(1858774,34,1,3157,0,287,0),(2221029,29,0,62,0,5,1),(2382135,9,0,278,0,1,0),(2637213,4,0,167,0,1,0),(2774317,19,1,11,0,1,0),(2903009,9,0,179,0,1,0),(3144517,29,1,110,0,1,1),(3524418,19,1,11,0,1,0)],
  [(224534,14,1,179,0,1,0),(308231,54,0,1,1,25,1),(909599,49,1,137,0,1,0),(930192,9,1,131,0,131,0),(1776937,14,1,137,0,1,0),(2458631,14,1,131,0,131,0),(2907848,54,0,5,1,5,1)],
  [(769388,29,1,110,0,1,0),(925060,29,1,110,0,1,0),(1179828,14,0,181,0,1,0),(1184256,19,1,412,0,412,0),(1804360,54,1,5,0,5,0),(1929069,19,1,596,0,149,0),(2038524,29,0,19690,0,1,0),(2094508,19,0,4,0,11,1),(2196203,14,0,489,0,1,0),(2667356,24,1,15931,0,1,0),(3154496,29,1,110,0,1,0),(3546828,69,0,7,0,41,1)],
  [(306326,29,0,158,1,158,1),(383124,29,0,62,0,5,1),(399925,29,1,75,0,15,1),(1052938,54,1,5,0,5,0),(1373563,34,1,1331,0,121,0),(1396828,29,1,144255,0,2445,1),(1674578,54,0,5,1,5,1),(2107068,14,0,139,0,1,0),(2134491,4,0,199,0,1,0),(2370619,29,1,1095,0,5,1),(2500867,19,0,484,0,1,1),(2552864,19,0,4,0,11,1),(3533921,19,0,332,0,1,1)],
  [(44474,44,1,999,0,1,0),(69588,44,1,167,0,1,0),(231345,54,0,5,1,5,1),(275490,19,0,122,0,1,1),(279772,29,0,550,0,1,0),(580856,4,0,199,0,1,0),(686767,29,1,75,0,15,1),(885671,19,0,388,0,1,1),(1547984,19,0,4,0,67,1),(1734781,14,1,137,0,1,0),(2090515,19,1,298,0,1,0),(2535327,29,0,9250,0,1,0),(2576532,19,0,122,0,1,1),(2722751,29,1,1705,0,1,1),(2729973,54,0,1,1,25,1),(2758465,19,0,23074,0,1,1),(3449895,29,1,110,0,1,1),(3638493,54,0,1,1,25,1)],
  [(96933,29,1,1705,0,1,0),(98061,4,0,199,0,1,0),(260429,29,1,75,0,15,0),(602996,54,1,5,0,5,0),(650373,19,0,1,0,107,1),(954138,14,1,193,0,1,0),(965212,29,1,310,0,310,0),(1094298,39,0,3392,0,1,0),(1224360,14,1,471,0,471,0),(2266413,14,0,489,0,1,0),(2424566,14,1,597,0,597,0),(2597211,29,1,110,0,1,0),(2863477,4,0,163,0,1,0),(3561256,84,1,817,0,19,0),(3617483,19,0,1,0,107,1)],
  [(321921,14,1,173,0,173,0),(391004,29,1,75,0,15,1),(630386,54,1,5,0,5,0),(1042902,29,1,66,0,1,0),(1223269,29,0,550,0,1,0),(1574382,24,1,163,0,1,0),(1972820,29,1,66,0,1,0),(2243607,29,1,66,0,1,0),(2379625,14,1,137,0,1,0),(2501034,29,0,375,0,2,0),(2563751,19,1,167,0,1,0),(2708780,54,1,25,0,1,0),(2740350,54,0,1,1,25,1),(3136051,69,1,5858,0,2,0)],
  [(246084,29,1,75,0,15,1),(818328,54,1,5,0,5,0),(872564,19,1,278,0,139,0),(1473929,29,1,75,0,15,1),(1709582,19,1,596,0,298,0),(2314020,54,1,25,0,1,0),(2823227,29,1,110,0,1,1),(3422408,29,1,110,0,1,1)],
  [(416380,14,1,597,0,597,0),(1138506,29,1,75,0,15,0),(1406917,44,1,2627,0,1,0),(1477460,34,0,407,0,1,0),(1540748,64,1,2171,0,1,0),(1553186,29,1,75,0,15,0),(1723928,74,0,1,0,11,1),(2159655,29,1,110,0,1,0),(2884021,29,1,75,0,15,0),(3276009,54,1,5,0,5,0),(3384674,49,1,226,0,2,0)],
  [(241673,29,0,14615,0,1,0),(251930,69,0,287,0,58,0),(430873,9,0,386,0,1,0),(520966,29,1,75,0,15,1),(713512,49,1,137,0,1,1),(1029859,54,0,5,1,5,1),(1055018,69,1,193,0,1,0),(1226295,54,1,5,0,5,0),(1351468,14,1,131,0,131,0),(1515157,54,0,1,1,25,1),(1542505,29,1,2865,0,1,1),(1600398,54,1,5,0,5,0),(1817373,9,1,131,0,131,0),(1817404,14,0,181,0,1,0),(2023593,14,0,139,0,1,0),(2715430,19,1,83,0,83,0),(3046951,4,0,179,0,1,0),(3085701,29,0,49125,0,1,0)],
  [(71887,19,1,11,0,1,0),(267258,19,1,11,0,1,0),(275872,54,1,25,0,1,0),(700089,9,0,179,0,1,0),(809638,54,1,5,0,5,0),(873830,49,1,382,0,1,1),(1112608,19,1,1474,0,1,0),(1234498,34,1,1099,0,157,0),(1296572,19,1,11,0,1,0),(1478202,9,0,179,0,1,0),(1493126,29,0,550,0,1,0),(1902862,54,1,25,0,1,0),(1902956,14,1,193,0,1,0),(2036717,54,0,11,0,25,1),(2552206,29,0,550,0,1,0),(2921261,19,1,11,0,1,0),(3317176,29,0,2985,0,2,0),(3489527,29,1,110,0,1,1)]
]
private def certChunk30 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(306350,24,1,163,0,1,0),(499372,19,1,11,0,1,0),(767140,29,1,110,0,1,0),(788246,4,0,151,0,1,0),(807538,29,1,75,0,15,0),(1139427,39,0,584,0,1,0),(1457240,34,1,7831,0,191,0),(1616920,39,0,584,0,1,0),(2107663,24,1,163,0,1,0),(2121683,14,1,151,0,1,0),(2279129,4,0,163,0,1,0),(2365129,29,1,310,0,310,0),(2413173,29,1,75,0,15,0),(2450915,19,0,8492,0,1,0),(2518081,19,1,11,0,1,0),(2561410,19,1,11,0,1,0),(2918282,14,1,193,0,1,0),(3167656,19,1,596,0,298,1),(3257999,29,0,25345,0,1,0),(3565664,34,1,8393,0,763,0)],
  [(217274,29,1,75,0,15,0),(271756,54,1,5,0,5,0),(290557,14,1,193,0,1,0),(402440,24,1,979,0,1,0),(417254,29,1,75,0,15,0),(441090,4,0,163,0,1,0),(1068487,24,1,163,0,1,0),(1581816,29,1,1095,0,5,0),(1615430,19,0,151,0,1,0),(2292852,84,1,56159,0,89,0),(2428643,29,0,10758,0,1,0),(2624295,54,1,625,0,625,0),(2689610,44,0,111,0,1,1),(2717553,14,0,489,0,1,0),(2802305,44,0,131,0,1,0),(3269840,29,1,310,0,310,0),(3355594,29,0,49125,0,1,0)],
  [(111429,74,0,11,0,1,1),(707753,34,1,20377,0,497,0),(799854,4,0,179,0,1,0),(1082695,19,0,1,0,388,1),(1533067,29,1,75,0,15,1),(1717889,54,0,5,1,5,1),(1829165,54,0,5,1,5,1),(2572559,19,1,314,0,1,0),(2778047,29,0,375,0,2,0),(3242887,29,1,75,0,15,1),(3373381,39,0,3392,0,1,0),(3480603,29,1,100595,0,1,1)],
  [(15060,9,0,278,0,1,0),(88246,19,1,20651,0,1,0),(143131,4,0,139,0,1,0),(149753,29,1,75,0,15,1),(584154,24,0,182207,0,1,0),(1225586,29,0,62,0,5,1),(1588212,29,0,111,0,1,1),(1958528,14,0,447,0,1,0),(2008711,19,0,4,0,11,1),(2438052,19,0,122,0,11,0),(2460014,29,1,110,0,1,1),(2626569,29,0,62,0,5,1),(2827100,19,0,4,0,11,1),(3056654,29,1,110,0,1,1)],
  [(344522,29,0,173,0,1,0),(635728,29,1,1095,0,5,0),(818985,29,1,75,0,15,0),(1672964,54,0,5,1,5,1),(2012158,39,0,16808,0,1,0),(2212313,19,0,4,0,11,1),(2525306,54,0,11,0,25,1),(2618329,9,1,206663,0,149,0),(2807702,34,0,3127,0,1,0)],
  [(60257,29,1,66,0,1,0),(1408289,29,0,695,0,1,0),(1865698,19,0,332,0,1,1),(1887393,19,1,716,0,716,0),(2000159,29,1,501,0,1,0),(2324739,29,1,66,0,1,0),(2557928,29,0,550,0,1,0),(2777235,29,1,66,0,1,0),(2843834,9,1,2489,0,131,0),(2859342,34,1,4543,0,11,0),(2971180,19,1,596,0,149,0),(3148282,54,0,197,0,1,1),(3541992,24,0,167,0,1,0)],
  [(16215,29,1,75,0,15,1),(78507,69,0,6554,0,1,0),(149710,19,0,236,0,1,1),(633976,49,1,33674,0,1,0),(1141338,39,0,584,0,1,0),(1604486,54,0,1,1,25,1),(2058093,74,0,3403,0,1,0),(2571991,44,0,109,0,27,1),(2831168,34,0,917,0,1,0),(3129368,9,1,151,0,1,0),(3445303,24,0,671,0,1,0)],
  [(220130,29,1,75,0,15,1),(592413,19,0,8777,0,1,0),(612797,4,0,199,0,1,0),(1180997,29,1,110,0,1,1),(1183817,49,0,151,1,302,1),(1211929,29,1,110,0,1,1),(1850824,19,1,278,0,139,1),(1979317,9,1,131,0,131,0),(2150190,24,0,191,0,1,0),(2258774,49,0,1,0,41,1),(2330382,24,0,167,0,1,0),(3320720,4,0,179,0,1,0)],
  [(973658,29,0,111,0,5,0),(1134848,14,1,179,0,1,0),(1166926,79,1,1880,0,1,1),(1608353,29,1,1095,0,5,0),(2964467,19,0,236,0,1,1),(3098099,54,1,5,0,5,0),(3547697,29,1,75,0,15,0),(3619959,54,0,5,1,5,1)],
  [(12490,49,0,1,0,41,1),(444383,29,1,75,0,15,1),(914416,44,0,303,0,1,1),(1382103,14,0,139,0,1,0),(2015428,29,1,75,0,15,1),(2284694,44,1,31,0,1,0),(2302101,9,0,314,0,1,0),(3264194,49,1,158,0,1,0)],
  [(287,19,1,716,0,716,0),(141240,19,0,332,0,1,1),(949081,9,0,314,0,1,0),(975172,19,0,4,0,11,1),(1954292,19,0,332,0,1,1),(2316026,29,1,1850,0,1,0),(2337895,4,0,131,0,1,0),(2801734,29,1,1095,0,5,0),(2884266,19,0,4,0,11,1),(3458939,4,0,191,0,1,0)],
  [(140884,4,0,139,0,1,0),(303454,89,0,6,0,47,1),(358881,9,0,179,0,1,0),(416444,29,1,32155,0,1,0),(607120,14,0,489,0,1,0),(618786,29,1,110,0,1,0),(666919,54,0,269,0,1,0),(675132,29,0,579,0,1,0),(751677,29,1,110,0,1,0),(835635,19,1,262,0,1,1),(955292,54,1,5,0,5,0),(1043196,54,0,5,1,5,1),(1115495,19,0,236,0,1,1),(1268919,29,0,1826,0,1,0),(1297184,24,0,10919,0,1,0),(1757712,24,0,191,0,1,0),(1902450,39,0,7526,0,1,0),(1912859,29,1,110,0,1,0),(2189490,34,0,407,0,1,0),(2455819,29,0,1826,0,1,0),(2583291,29,1,1095,0,5,0),(2585613,29,1,75,0,15,0),(2813608,29,1,75,0,15,0),(2996026,69,0,7,0,41,1),(3199232,24,1,443827,0,1,0),(3206599,24,1,139,0,1,0),(3421597,14,0,139,0,1,0)],
  [(8194,29,1,110,0,1,1),(209289,19,0,236,0,1,1),(314756,19,0,122,0,1,1),(952866,19,0,236,0,1,1),(1214801,54,0,1,1,25,1),(2106340,29,1,75,0,15,1),(2563817,4,0,163,0,1,0),(2860783,44,0,61,0,27,0),(3047289,9,0,314,0,1,0),(3085331,44,1,12371,0,1,0),(3501159,59,0,2,0,111,1),(3568867,19,0,236,0,1,1)],
  [(216008,54,1,5,0,5,0),(310178,9,1,274,0,274,0),(347985,19,0,122,0,11,0),(380556,34,0,917,0,1,0),(541443,54,0,5,1,5,1),(1016109,29,0,550,0,1,0),(1092034,29,0,375,0,2,0),(1277474,29,1,75,0,15,1),(1679326,34,0,71,0,31,0),(1834271,49,0,1,0,41,1),(2133761,54,1,5,0,5,0),(2219636,54,1,5,0,5,0),(2233622,29,1,835,0,1,1),(2669381,4,0,163,0,1,0),(3043182,4,0,167,0,1,0),(3402938,54,1,5,0,5,0)],
  [(89253,29,1,44770,0,1,0),(167895,14,1,173,0,173,0),(277980,29,1,110,0,1,0),(290449,29,1,310,0,310,0),(326451,9,1,382,0,382,0),(676628,29,0,111,0,5,0),(830967,14,1,597,0,597,0),(874012,29,1,75,0,15,0),(1028382,29,0,375,0,2,0),(1374014,19,0,122,0,11,0),(1676281,34,1,803,0,11,0),(2257686,49,0,1,0,139,1),(2802001,19,1,3278,0,11,0),(3069464,89,1,1969,0,11,0),(3229165,29,0,1245,0,2,0),(3579033,54,1,25,0,1,0),(3635415,44,0,1891,0,1,0)],
  [(6926,29,1,110,0,1,0),(266883,9,0,278,0,1,0),(532666,34,1,1099,0,157,0),(1275220,19,1,11,0,1,0),(1314864,19,1,11,0,1,0),(1549021,19,1,11,0,1,0),(2318807,29,1,110,0,1,0),(2986511,19,0,151,0,1,0),(3003532,29,1,2445,0,2445,0),(3610369,19,1,83,0,83,0)],
  [(168135,54,1,5,0,5,0),(178186,9,1,346,0,346,0),(363410,4,0,139,0,1,0),(647317,54,0,1,1,25,1),(870238,29,1,2445,0,2445,1),(1016499,19,1,456011,0,1,0),(1594786,29,1,75,0,15,1),(2446661,19,0,14762,0,1,0),(2516081,4,0,199,0,1,0),(2786523,29,1,110,0,1,1),(2823296,29,0,550,0,1,0),(3005948,34,1,163,0,1,0),(3043706,29,1,75,0,15,1),(3539239,29,0,985,0,1,0)],
  [(109785,4,0,163,0,1,0),(261747,19,0,46,0,11,0),(291600,4,0,179,0,1,0),(777777,34,1,583,0,53,0),(923045,19,0,46,0,11,0),(1068996,54,1,5,0,5,0),(1094728,29,0,550,0,1,0),(1330198,29,1,75,0,15,1),(1688445,14,0,489,0,1,0),(1714102,54,0,5,1,5,1),(2007203,29,1,75,0,15,1),(2517471,54,1,5,0,5,0),(2543629,44,1,471,0,1,0),(3047727,14,0,181,0,1,0),(3422685,14,0,573,0,1,0)],
  [(245701,29,1,75,0,15,0),(565621,29,0,550,0,1,0),(984108,34,1,4543,0,11,0),(1198366,29,1,75,0,15,0),(1226397,44,0,15531,0,1,0),(1272509,54,0,5,1,5,1),(1335724,54,1,5,0,5,0),(1437386,29,1,75,0,15,0),(1499133,24,1,200299,0,1,0),(1804892,29,1,110,0,1,0),(1865838,14,0,573,0,1,0),(2937225,44,0,1891,0,1,0),(2987310,39,0,2222,0,1,0),(3082867,54,1,25,0,1,0),(3216467,29,1,110,0,1,0)],
  [(143620,29,1,310,0,310,0),(420583,29,0,550,0,1,0),(716508,29,0,14325,0,1,0),(1102209,14,0,139,0,1,0),(1201566,19,1,11,0,1,0),(1439308,29,1,75,0,15,0),(1575290,54,1,5,0,5,0),(1669594,19,1,11,0,1,0),(1846417,19,0,3818,0,1,0),(2228001,14,1,151,0,1,0),(2235140,54,1,5,0,5,0),(2315911,44,0,3,0,61,1),(2683500,29,0,1245,0,2,0),(2975655,9,0,179,0,1,0)]
]
private def certChunk31 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(236332,34,0,407,0,1,0),(369610,19,1,11,0,1,0),(500555,9,1,274,0,274,0),(894905,9,0,386,0,1,0),(974017,49,1,131,0,131,0),(1040869,29,1,110,0,1,1),(1361189,9,1,20002,0,274,0),(1527724,54,1,5,0,5,0),(1539067,44,1,183,0,1,0),(1683332,19,1,2116,0,1058,1),(1883561,54,1,2167,0,1,0),(1919158,4,0,191,0,1,0),(2161277,29,1,2685,0,15,1),(2809343,19,1,2116,0,1058,1),(2809545,19,1,559084,0,46,1),(3076768,29,1,1095,0,5,1),(3093252,34,1,9779,0,11,0),(3308194,19,1,11,0,1,0),(3333670,19,0,5566,0,1,0)],
  [(242518,54,1,25,0,1,0),(266297,19,0,46,0,11,0),(274047,29,0,550,0,1,0),(509672,19,0,46,0,11,0),(514730,19,1,2116,0,92,0),(966622,29,1,75,0,15,1),(1112693,49,0,1,0,41,1),(1287703,54,1,25,0,1,0),(1732189,19,1,2116,0,92,0),(2638700,19,0,46,0,11,0),(3191844,29,1,2865,0,1,1),(3224104,19,1,5428,0,5428,0)],
  [(63538,14,1,137,0,1,0),(312223,34,1,2101,0,1,0),(979703,49,1,131,0,131,0),(1294515,49,0,202,0,1,1),(1855163,44,0,3,0,149,1),(2384063,49,0,1,0,41,1),(2634966,29,0,1245,0,2,0),(2640807,4,0,167,0,1,0),(2724084,29,0,375,0,2,0),(2806657,4,0,139,0,1,0),(2878898,19,1,2116,0,92,0),(3023615,19,1,737,0,1,1),(3169707,19,0,3818,0,1,0),(3231067,24,0,1727,0,1,0),(3328028,39,0,584,0,1,0),(3478188,14,0,181,0,1,0),(3501395,29,1,110,0,1,0),(3555897,19,0,193,0,92,0)],
  [(13715,24,1,319,0,1,0),(496186,19,1,64,0,32,0),(521717,24,1,319,0,1,0),(757186,19,1,256,0,8,0),(769698,4,0,163,0,1,0),(783812,29,0,4175,0,1,0),(1416127,24,1,319,0,1,0),(1590254,19,0,11,0,8,0),(1959777,14,0,447,0,1,0),(2188235,54,0,1507,0,5,0),(2198747,4,0,167,0,1,0),(2589767,29,0,985,0,1,0)],
  [(502729,29,1,75,0,15,0),(749131,14,0,573,0,1,0),(1018026,19,0,11,0,8,0),(1150599,24,1,31,0,1,0),(2288690,19,1,262,0,1,0),(2619244,24,1,583,0,1,0),(3020326,19,0,512,0,1,0),(3237202,24,0,11,0,1,1),(3328344,19,1,167,0,1,0)],
  [(132768,19,1,1888,0,32,1),(242372,19,1,64,0,32,1),(464030,4,0,163,0,1,0),(817017,19,1,11,0,1,0),(853835,54,1,25,0,1,0),(1244604,19,1,128,0,16,1),(1813915,49,1,134,0,67,0),(1993840,59,0,4,1,24,1),(3347050,19,0,1177,0,1,0),(3463517,4,0,167,0,1,0),(3473758,44,1,36863,0,1,0)],
  [(17524,29,0,869,0,1,0),(43476,29,1,75,0,15,0),(351533,19,1,11,0,1,0),(440397,29,1,110,0,1,0),(545220,19,0,664,0,1,0),(827688,19,1,64,0,32,1),(1009750,54,1,745,0,1,0),(1398336,19,1,128,0,16,1),(1546268,24,0,11,0,1,1),(2112829,44,1,31,0,1,0),(2727094,19,0,398,0,1,0),(2968696,19,1,64,0,32,1),(3144772,34,0,407,0,1,0),(3523912,14,1,137,0,1,0)],
  [(270470,19,0,11,0,8,0),(272189,19,0,512,0,1,0),(921767,29,0,1245,0,2,0),(1123102,19,0,11,0,8,0),(1276487,49,1,134,0,67,0),(1294441,19,1,32,0,32,0),(1964283,14,1,179,0,1,0),(2135936,29,1,75,0,15,1),(2736560,19,0,11,0,8,0),(2799233,19,1,32,0,32,0),(2929344,34,0,407,0,1,0),(3025814,44,1,81,0,27,0),(3258024,34,1,70741,0,11,0),(3357181,9,1,3173,0,167,0)],
  [(68095,19,0,11,0,8,0),(70785,19,0,512,0,1,0),(1027912,59,1,128,0,1,0),(1132194,24,0,11,0,1,1),(1399588,29,1,75,0,15,0),(1510680,24,0,107,0,1,1),(1960118,29,1,75,0,15,0),(2463978,29,0,550,0,1,0),(2999758,9,0,278,0,1,0),(3602824,19,0,11,0,8,0)],
  [(26037,19,0,151,0,1,0),(484589,29,0,695,0,1,0),(870871,19,1,1088728,0,8,0),(872915,29,0,111,0,5,0),(937704,19,1,71392,0,8,0),(1757602,9,0,179,0,1,0),(1851982,19,0,11,0,8,0),(1859355,4,0,199,0,1,0),(2459205,4,0,139,0,1,0),(2459276,19,1,1472,0,8,0),(2478026,19,0,27416,0,1,0),(2690381,24,0,131,0,1,1),(2798829,4,0,167,0,1,0),(3494527,19,1,1053032,0,92,0)],
  [(30000,19,0,512,0,1,0),(860286,19,1,368,0,184,0),(1295583,19,0,664,0,1,0),(1304917,69,0,1169,0,1,1),(1408953,44,0,20679,0,1,0),(1647225,19,0,11,0,8,0),(2135161,29,1,75,0,15,1),(2328802,19,1,368,0,184,0),(2458475,14,1,179,0,1,0),(2475634,19,1,368,0,184,0),(2785536,19,0,2944,0,1,0),(3041514,19,1,35696,0,16,0),(3144689,54,1,835,0,1,0),(3256987,19,0,11,0,8,0),(3318626,9,1,151,0,1,0),(3432612,19,1,43424,0,8,0)],
  [(583822,19,1,736,0,16,1),(673368,19,1,8464,0,8,1),(1023490,19,1,1472,0,8,1),(1342873,24,1,31,0,1,0),(1401900,19,1,11,0,1,0),(1411517,24,1,319,0,1,0),(1944577,24,1,319,0,1,0),(2155560,19,1,21712,0,16,1),(2842271,49,1,226,0,2,0),(3014756,19,1,368,0,184,1),(3382621,29,1,110,0,1,1),(3631598,19,1,736,0,16,1)],
  [(43307,24,0,11,0,1,1),(360102,19,1,1472,0,8,1),(436557,24,0,11,0,1,1),(584560,19,1,368,0,184,1),(712462,19,0,2944,0,1,0),(813299,29,1,110,0,1,0),(864751,19,1,11,0,1,0),(1061088,19,1,368,0,184,1),(1087390,19,0,2944,0,1,0),(1406290,19,1,127328,0,8,1),(1812470,19,1,1472,0,8,1),(2117244,19,1,11,0,1,0),(2411473,39,0,73,0,44,0),(2549136,9,1,346,0,346,0),(2602952,19,1,368,0,184,1),(2702986,19,1,43424,0,8,1),(2719857,19,1,11,0,1,0),(2870863,9,0,314,0,1,0),(2950506,19,1,736,0,16,1),(2981382,19,1,11,0,1,0),(3132528,19,0,27416,0,1,0),(3184806,19,0,11456,0,1,0),(3441502,9,0,179,0,1,0)],
  [(904286,14,0,181,0,1,0),(1070093,14,1,179,0,1,0),(1417567,14,1,173,0,173,0),(1564153,29,1,75,0,15,0),(1786420,19,0,12416,0,1,1),(2200693,4,0,191,0,1,0),(2414744,19,1,32,0,32,0),(2429594,24,0,11,0,1,1),(2575681,54,0,5,1,5,1),(2578662,54,1,5,0,5,0),(2772066,4,0,167,0,1,0),(3091285,14,1,471,0,471,0),(3188809,9,0,274,0,167,0),(3224234,14,1,151,0,1,0)],
  [(397338,14,1,471,0,471,0),(1442379,14,0,447,0,1,0),(1913449,19,1,64,0,16,0),(2352393,19,1,64,0,16,0),(2635722,24,0,11,0,1,1),(2664340,9,1,6574,0,346,0),(3021756,19,1,20651,0,1,0)],
  [(296759,19,0,1576,0,1,0),(531571,19,1,32,0,32,0),(633997,29,1,1705,0,1,1),(742567,19,1,64,0,16,0),(813866,24,1,319,0,1,0),(840779,4,0,191,0,1,0),(1970819,19,1,32,0,32,0),(2030175,19,0,7808,0,1,0),(2168733,14,1,151,0,1,0),(2297004,19,0,11,0,8,0),(2466657,19,0,11,0,8,0),(2683099,19,1,32,0,32,0),(2779935,19,0,664,0,1,0),(3332290,29,1,75,0,15,1)],
  [(513467,24,1,31,0,1,0),(1073628,24,0,11,0,1,1),(1149638,24,0,11,0,1,1),(1481173,49,1,158,0,1,0),(1602713,19,1,128,0,16,0),(2121266,54,1,5,0,5,0),(2139381,19,0,664,0,1,0),(3057661,4,0,499,0,1,0),(3119898,54,0,5,1,5,1),(3458808,24,1,31,0,1,0),(3508762,24,0,887,0,1,0),(3629195,9,0,179,0,1,0)],
  [(438110,19,0,968,0,1,0),(475447,24,0,11,0,1,1),(636014,19,1,64,0,32,0),(711350,4,0,131,0,1,0),(723757,29,1,298,0,1,0),(738069,19,0,968,0,1,0),(1204239,54,1,5,0,5,0),(1234084,24,0,11,0,1,1),(1237414,19,0,11,0,8,0),(1881907,24,0,11,0,1,1),(1973911,24,0,11,0,1,1),(2063910,19,0,11456,0,1,0),(2070689,24,0,11,0,1,1),(2322476,19,0,11,0,8,0),(2521172,19,1,2384,0,8,0),(3190569,29,1,66,0,1,0),(3512069,69,0,203,0,142,0)],
  [(42251,29,0,62,0,5,1),(468995,19,0,11,0,8,0),(668214,19,0,664,0,1,0),(1085474,29,1,110,0,1,1),(1232549,19,0,11,0,8,0),(1931569,24,1,319,0,1,0),(2052506,14,0,181,0,1,0),(2118391,9,1,149,0,149,0),(2172455,19,0,11,0,8,0),(2349301,29,1,75,0,15,1),(2903976,9,1,346,0,346,0)],
  [(1201030,29,1,110,0,1,0),(2042393,59,0,4,1,24,1),(2089863,29,1,110,0,1,0),(3200682,54,1,25,0,1,0),(3232350,19,1,11,0,1,0),(3380372,29,1,110,0,1,0)]
]
private def certChunk32 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(256041,29,0,579,0,1,0),(317855,9,1,274,0,274,0),(344236,24,0,11,0,1,1),(355308,29,0,2725,0,1,0),(604367,19,0,1576,0,1,0),(807045,59,0,8,0,1,1),(918929,54,0,1,1,25,1),(1601049,19,1,11,0,1,0),(1883672,19,1,11,0,1,0),(2016530,19,1,11,0,1,0),(2519759,54,0,1,1,25,1),(2567317,29,1,66,0,1,0),(2836239,19,1,11,0,1,0),(3033469,9,1,274,0,274,0),(3418233,29,0,550,0,1,0),(3586417,19,1,11,0,1,0),(3588738,19,1,11,0,1,0)],
  [(423899,29,0,550,0,1,0),(820344,19,1,6908,0,1,0),(993462,19,1,11,0,1,0),(1278396,19,1,1192,0,149,1),(1301967,19,0,11456,0,1,0),(1420712,64,0,1,0,67,1),(1504927,19,1,22144,0,8,1),(1639790,59,0,96,0,1,1),(1921827,19,1,1952,0,16,1),(1939263,19,1,128,0,16,1),(2598002,24,1,319,0,1,0),(3350905,19,1,11,0,1,0),(3403958,19,1,11,0,1,0)],
  [(146811,19,1,2192,0,1096,0),(532797,19,1,256,0,8,0),(601276,9,1,346,0,346,0),(1259628,29,0,1245,0,2,0),(1435296,54,0,121,0,5,1),(1470063,24,1,31,0,1,0),(1620411,29,1,110,0,1,0),(1691974,14,1,137,0,1,0),(1707084,54,0,5,1,5,1),(1785023,24,1,31,0,1,0),(1859005,9,0,179,0,1,0),(1875325,19,1,256,0,8,0),(1889721,24,0,11,0,1,1),(1922471,9,1,149,0,149,0),(1941649,19,0,11,0,8,0),(1971636,54,0,5,1,5,1),(2219166,34,1,803,0,11,0),(2384790,19,1,1192,0,149,0),(2528065,29,1,110,0,1,0),(2761513,19,1,5728,0,8,0),(2904774,24,1,31,0,1,0),(3087668,29,1,110,0,1,0),(3346267,9,1,346,0,346,0),(3458456,9,0,278,0,1,0)],
  [(409697,19,1,64,0,32,0),(589221,24,1,375463,0,1,0),(945547,29,1,6490,0,1,1),(1045193,19,1,128,0,16,0),(1208508,19,1,278,0,139,0),(1399050,29,1,75,0,15,1),(1405630,24,1,319,0,1,0),(2012701,29,1,110,0,1,1),(2230726,19,0,11,0,8,0),(2467977,19,1,128,0,16,0),(3261328,24,1,859879,0,1,0),(3446235,24,1,368503,0,1,0),(3538731,29,1,110,0,1,1)],
  [(124,19,1,1192,0,149,1),(123206,29,1,110,0,1,1),(274189,24,1,583,0,1,0),(482263,54,0,1,1,25,1),(700890,9,1,151,0,1,0),(796370,24,1,319,0,1,0),(797833,24,1,319,0,1,0),(1690327,19,1,1952,0,16,1),(1756998,49,1,226,0,226,0),(2538171,19,1,64,0,32,1)],
  [(273034,19,1,11,0,1,0),(321099,14,0,447,0,1,0),(504117,29,0,985,0,1,0),(562093,49,1,67,0,1,0),(895343,19,1,64,0,32,1),(1268270,19,1,11,0,1,0),(1589938,29,1,545,0,1,0),(1810856,19,0,968,0,1,0),(2320542,9,1,274,0,274,0),(2337267,29,1,110,0,1,0),(2352032,29,0,2985,0,2,0),(2402541,4,0,151,0,1,0),(2789349,29,1,75,0,15,0)],
  [(600657,19,0,11,0,8,0),(895149,19,0,11,0,8,0),(997041,29,0,375,0,2,0),(1155322,39,0,2222,0,1,0),(1169256,19,1,128,0,8,0),(1277376,14,1,137,0,1,0),(1465302,54,1,25,0,1,0),(2207274,4,0,167,0,1,0),(2777156,9,1,3173,0,167,0),(3475450,24,0,167,0,1,0),(3537051,29,1,75,0,15,0)],
  [(90837,4,0,191,0,1,0),(509242,59,0,96,0,1,1),(657969,29,1,110,0,1,1),(787566,54,0,5,1,5,1),(865731,9,1,3173,0,167,0),(1235395,19,1,128,0,8,0),(2147023,19,1,32,0,32,0),(2532581,4,0,191,0,1,0),(2559094,59,0,14304,0,1,1),(2904210,24,1,319,0,1,0),(3076213,29,1,75,0,15,1),(3180242,19,1,824,0,206,0),(3219135,19,1,32,0,32,0),(3269603,14,1,193,0,1,0),(3539097,24,1,319,0,1,0),(3548157,54,0,5,1,5,1)],
  [(106412,29,1,1965,0,5,0),(126393,19,1,368,0,184,0),(202397,19,0,11,0,8,0),(304857,19,1,368,0,184,0),(354173,19,1,368,0,184,0),(839916,19,0,664,0,1,0),(965602,19,1,4232,0,92,0),(1173249,19,1,368,0,184,0),(1543768,19,1,10856,0,184,0),(1591670,29,1,110,0,1,0),(1843435,14,0,167,0,1,0),(2033226,19,0,11,0,8,0),(2193373,19,1,368,0,184,0),(2410609,19,1,368,0,184,0),(2425553,19,0,163,0,8,0),(2495435,19,0,2944,0,1,0),(2627610,49,1,382,0,1,1),(3363059,19,1,1472,0,8,0)],
  [(67281,9,1,382,0,382,0),(145928,19,1,368,0,184,0),(146877,49,1,226,0,226,0),(260586,19,1,736,0,16,0),(1200776,19,1,21712,0,16,0),(1720619,19,1,31832,0,184,0),(2147614,19,1,1472,0,8,0),(2280104,19,1,368,0,184,0),(2292534,19,0,2944,0,1,0),(2501031,29,0,1245,0,2,0),(2506987,29,1,110,0,1,1),(2517022,19,0,664,0,1,0),(2565526,19,0,2944,0,1,0),(2637585,54,0,5,1,5,1),(2778548,9,1,274,0,274,0),(3398914,9,1,151,0,1,0),(3484253,19,1,10856,0,184,0),(3509290,19,0,11,0,8,0)],
  [(245600,34,0,407,0,1,0),(1647731,19,1,368,0,184,1),(1989911,19,0,27416,0,1,0),(2006713,19,0,968,0,1,0),(2335162,14,0,167,0,1,0),(2482089,19,1,11,0,1,0),(2796677,19,0,151,0,1,0),(3162607,19,1,368,0,184,1)],
  [(92735,19,1,368,0,184,1),(386309,19,1,736,0,16,1),(409410,24,1,31,0,1,0),(445359,4,0,139,0,1,0),(588668,4,0,139,0,1,0),(812053,19,1,736,0,16,1),(1237431,14,1,137,0,1,0),(1258243,19,1,368,0,184,1),(1320914,9,1,149,0,149,0),(1711699,19,1,368,0,184,1),(1721039,19,1,368,0,184,1),(2035412,24,1,319,0,1,0),(2424940,24,1,103,0,1,0),(2476926,24,1,3103,0,1,0),(2694937,9,1,151,0,1,0),(2749155,19,1,11,0,1,0),(2816110,9,0,314,0,1,0),(2930819,19,1,368,0,184,1),(3368167,19,1,368,0,184,1),(3546595,19,1,368,0,184,1)],
  [(333902,19,1,139,0,139,0),(679766,24,0,11,0,1,1),(741716,19,1,488,0,488,0),(758796,19,1,28792,0,244,0),(882909,44,1,909,0,303,0),(927360,34,1,4543,0,11,0),(1106165,19,1,167,0,1,1),(1440188,29,1,110,0,1,0),(1734815,19,1,32,0,32,0),(2305124,29,0,1245,0,2,0),(2400722,54,0,1,1,25,1),(2403980,19,0,11,0,8,0),(2614966,29,0,550,0,1,0),(3218353,54,1,5,0,5,0),(3222400,9,1,3173,0,167,0),(3232858,29,1,110,0,1,0),(3322417,24,1,79,0,1,0),(3436110,19,0,1576,0,1,0),(3565094,29,1,310,0,310,0),(3594200,14,1,193,0,1,0)],
  [(409971,29,1,66,0,1,0),(572961,34,0,193,0,11,0),(709330,19,0,11,0,8,0),(724882,59,0,1,0,447,1),(1057996,4,0,167,0,1,0),(1125592,19,0,11,0,8,0),(1222788,19,0,11,0,8,0),(1728437,54,1,5,0,5,0),(1780725,29,1,66,0,1,0),(1815687,54,0,5,1,5,1),(1844740,19,1,32,0,32,0),(1877662,19,0,11,0,8,0),(2214400,19,1,64,0,16,0),(2255768,19,0,664,0,1,0),(2852073,29,1,75,0,15,1),(2885560,19,1,128,0,8,0),(3495479,24,0,11,0,1,1)],
  [(193494,19,0,256,0,1,1),(264116,24,1,319,0,1,0),(856628,19,0,11,0,8,0),(1276178,19,1,32,0,32,0),(2039461,24,1,319,0,1,0),(2284313,29,0,550,0,1,0),(2288411,19,0,151,0,1,0),(2335071,54,1,5,0,5,0),(2764709,9,1,54511,0,1,0),(3428792,14,1,137,0,1,0),(3608914,14,1,193,0,1,0)],
  [(20595,24,0,11,0,1,1),(760084,29,1,110,0,1,0),(1187757,19,1,8201,0,139,0),(1278881,54,0,1507,0,5,0),(1441133,59,0,8,1,16,1),(1652737,29,1,75,0,15,0),(1855423,19,1,1432,0,716,0),(1904271,24,1,163,0,1,1),(1930125,29,0,2985,0,2,0),(2242934,29,0,362,0,15,0),(2426732,19,0,11,0,8,0),(2462771,24,0,11,0,1,1),(2916835,4,0,167,0,1,0)],
  [(64176,24,0,11,0,1,1),(78925,19,0,15104,0,1,0),(185391,9,1,19519,0,1,0),(590529,29,0,550,0,1,0),(1309844,14,1,193,0,1,0),(1465623,29,1,66,0,1,0),(1770070,9,0,386,0,1,0),(2583564,19,1,167,0,1,0),(2970450,19,0,968,0,1,0),(3053597,19,1,128,0,16,0),(3394976,24,0,1199,0,1,0),(3632044,29,1,75,0,15,1)],
  [(131656,59,0,16,0,3,1),(465724,29,0,375,0,2,0),(747191,34,1,583,0,53,0),(876277,49,1,563194,0,758,0),(1011394,24,1,319,0,1,0),(1054135,19,1,262,0,1,0),(1360156,9,1,293,0,293,0),(1746120,29,1,110,0,1,1),(1853376,54,0,5,1,5,1),(1887036,54,0,5,1,5,1),(1973461,9,1,151,0,1,0),(1981084,4,0,163,0,1,0),(2327882,19,0,11,0,8,0),(2989707,19,1,128,0,16,0),(3474047,44,1,999,0,1,0)],
  [(296659,24,0,11,0,1,1),(817014,24,0,11,0,1,1),(917505,19,1,163,0,1,0),(935924,19,1,163,0,1,0),(2377702,19,1,11,0,1,0),(2504208,4,0,199,0,1,0),(2548725,14,0,489,0,1,0),(3374389,29,0,375,0,2,0)],
  [(903314,44,1,186327,0,1,0),(1674800,54,1,5,0,5,0),(1861392,29,1,1922,0,1,0),(1932487,19,1,11,0,1,0),(3311208,24,0,11,0,1,1),(3518225,19,1,1474,0,1,0)]
]
private def certChunk33 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(90665,29,0,111,0,1,1),(147369,49,0,41,0,1,1),(206213,19,1,256,0,8,1),(651372,14,1,131,0,131,0),(746101,19,1,11,0,1,0),(897709,19,1,64,0,32,1),(1234493,19,1,64,0,32,1),(1733467,14,0,181,0,1,0),(1771993,29,0,62,0,5,1),(2291390,34,1,4543,0,11,0),(2346766,19,1,11,0,1,0),(2952143,24,1,319,0,1,0)],
  [(51518,4,0,131,0,1,0),(312966,29,1,75,0,15,1),(598231,29,0,375,0,2,0),(2696501,29,0,133225,0,1,0),(2894192,19,0,4,0,11,1),(2899646,29,0,62,0,5,1),(3626996,29,0,550,0,1,0)],
  [(167734,54,1,25,0,1,0),(779741,19,1,167,0,1,1),(1521918,29,0,550,0,1,0),(1690122,34,0,287,0,121,0),(1776285,29,0,111,0,5,0),(1956512,14,0,167,0,1,0),(2284867,29,1,110,0,1,0),(2450439,29,1,110,0,1,0),(3487167,29,1,110,0,1,0)],
  [(34165,89,1,11,0,11,0),(53757,19,0,388,0,1,1),(225171,54,0,5,1,5,1),(576963,29,1,75,0,15,1),(1309340,44,1,81,0,27,0),(1597201,99,1,28078,0,1,0),(1618123,19,1,737,0,1,1),(3142458,29,1,75,0,15,1),(3552110,39,0,584,0,1,0)],
  [(108419,34,1,163,0,1,0),(736706,39,0,584,0,1,0),(753505,29,1,75,0,15,0),(1067203,69,0,74,1,74,1),(1219861,54,1,1825,0,1,0),(1369031,44,0,2727,0,1,0),(1590794,54,1,5,0,5,0),(1864711,29,0,111,0,5,0),(1981770,29,0,550,0,1,0),(2093871,14,1,179,0,1,0),(2877913,94,1,109,0,1,0),(2960751,24,0,167,0,1,0),(3195628,34,0,371,0,71,0),(3448625,29,1,75,0,15,0)],
  [(108940,54,0,5,0,517,1),(1480212,29,1,75,0,15,1),(2098844,54,1,365,0,5,0),(2894796,29,1,110,0,1,1),(2939580,9,1,34798,0,274,0),(2975452,29,0,375,0,2,0),(3380683,4,0,131,0,1,0)],
  [(1302103,54,0,5,1,5,1),(1433584,29,1,75,0,15,0),(1526745,29,0,894,0,5,0),(1609994,29,1,75,0,15,0),(2463627,49,0,37,1,37,1),(2495634,29,1,75,0,15,0),(2535631,54,0,5,1,5,1),(2651583,19,0,388,0,11,0),(2770232,14,1,137,0,1,0),(2913657,54,1,5,0,5,0)],
  [(944597,19,1,11,0,1,0),(1598113,29,1,110,0,1,1),(1637585,49,1,67,0,1,0),(1761334,29,0,62,0,5,1),(1829381,24,0,17711,0,1,0),(1985781,14,0,17947,0,1,0),(2384927,39,0,3938,0,1,0),(2562487,49,1,398,0,199,0),(2562788,44,1,16287,0,1,0),(2841479,19,1,596,0,298,1),(2992015,54,1,25,0,1,0),(3198594,29,0,375,0,2,0),(3316846,19,1,11,0,1,0),(3593485,9,0,386,0,1,0)],
  [(829926,19,1,11,0,1,0),(1147881,19,1,11,0,1,0),(1293717,29,0,27375,0,1,0),(1323708,34,0,287,0,53,0),(1428952,29,1,75,0,15,0),(1586319,19,1,11,0,1,0),(1784633,29,0,1507,0,1,0),(1793096,4,0,179,0,1,0),(2021254,29,1,110,0,1,0),(2238233,24,1,163,0,1,0),(2764747,19,1,524,0,1,0),(2875907,29,1,4425,0,15,0),(3130181,39,0,584,0,1,0),(3643050,29,1,110,0,1,0)],
  [(94866,29,0,894,0,1,1),(510562,34,0,1043,0,11,0),(690373,19,1,278,0,139,0),(837132,19,0,46,0,11,0),(1107194,54,0,5,1,5,1),(1124177,19,0,46,0,11,0),(1241883,9,0,314,0,1,0),(1404037,54,1,25,0,1,0),(1683736,19,0,46,0,11,0),(1721148,14,0,573,0,1,0),(1788366,29,0,4175,0,1,0),(1994555,4,0,131,0,1,0),(2075009,54,0,5,1,5,1),(2099933,39,0,584,0,1,0),(2420371,29,0,13425,0,2,0),(2645318,29,1,110,0,1,1),(2859824,29,0,274,1,274,1),(3079081,29,0,550,0,1,0)],
  [(65411,9,0,386,0,1,0),(140258,19,1,2116,0,1058,0),(479974,4,0,167,0,1,0),(490432,24,1,4819,0,1,0),(500937,29,1,110,0,1,0),(750013,4,0,167,0,1,0),(1906982,19,0,193,0,92,0),(2478686,29,0,197895,0,1,0),(3212404,29,1,110,0,1,0),(3429459,19,0,578036,0,1,0)],
  [(11522,24,0,191,0,1,0),(524089,19,1,107,0,107,0),(843507,19,0,139,0,92,1),(1779698,9,0,197,0,1,0),(1895555,9,0,386,0,1,0),(2135922,29,0,302,0,15,1),(2207552,9,1,382,0,382,0),(2339816,19,0,151,0,1,0),(2742330,49,0,131,0,2,1),(2972403,9,0,314,0,1,0),(2981734,29,0,62,0,5,1),(3091901,54,1,5,0,5,0),(3525598,19,0,193,0,46,1),(3598817,14,0,139,0,1,0)],
  [(10012,29,0,314,0,5,0),(916772,19,1,11,0,1,0),(1314703,29,1,110,0,1,0),(1559860,14,1,131,0,131,0),(1674840,24,0,671,0,1,0),(2003836,19,1,11,0,1,0),(2102391,29,1,110,0,1,0),(2696813,29,0,894,0,5,0),(2889203,54,1,5,0,5,0),(3194394,19,1,2116,0,1058,1),(3339906,24,0,167,0,1,0)],
  [(426961,54,1,4525,0,1,0),(434344,39,0,16262,0,1,0),(452093,29,0,111,0,1,1),(471840,19,0,46,0,11,0),(646411,19,1,5428,0,5428,0),(652172,19,0,3818,0,1,0),(798395,19,1,5428,0,5428,0),(901344,34,1,9559,0,121,0),(1070972,19,1,2116,0,92,0),(1297784,29,0,158,1,158,1),(1551138,19,0,46,0,11,0),(2094572,4,0,199,0,1,0),(2112862,44,1,31,0,1,0),(2850527,54,1,5,0,5,0),(3015291,34,1,3157,0,287,0),(3391569,29,1,1095,0,5,1),(3553636,14,1,597,0,597,0)],
  [(471860,9,1,2831,0,149,0),(1185251,29,1,310,0,310,0),(1292015,29,1,310,0,310,0),(1398841,14,0,167,0,1,0),(1714481,49,1,166,0,166,0),(2634619,14,0,489,0,1,0),(2656009,29,1,110,0,1,0),(2662483,49,0,139,0,1,1),(3176031,29,1,2445,0,2445,0),(3340239,54,0,5,1,5,1),(3490617,19,0,46,0,11,0),(3552740,29,1,110,0,1,0)],
  [(659805,39,0,584,0,1,0),(919322,4,0,167,0,1,0),(1259459,49,0,41,0,1,1),(1349558,34,1,1099,0,157,0),(1697556,24,0,4727,0,1,0),(1780427,29,1,75,0,15,1),(1960959,14,0,489,0,1,0),(2460298,19,1,167,0,1,0),(2602960,9,0,278,0,1,0),(2691466,29,1,110,0,1,1),(3361623,14,0,447,0,1,0)],
  [(114604,29,1,75,0,15,0),(794258,9,1,382,0,382,0),(1162912,54,1,5,0,5,0),(1294868,29,1,310,0,310,0),(1685250,64,0,1,1,403,1),(2151396,34,1,1337,0,191,0),(2236052,14,0,489,0,1,0),(2471715,39,0,1208,0,1,0),(2590846,49,1,67,0,1,0),(2821649,4,0,139,0,1,0),(3050201,29,1,110,0,1,0)],
  [(160690,19,1,262,0,1,0),(242304,49,1,67,0,1,0),(406768,29,1,1023,0,1,0),(618071,29,0,695,0,1,0),(687482,54,1,25,0,1,0),(765416,29,1,75,0,15,1),(1083568,59,1,85892,0,1,1),(2008354,54,1,745,0,1,0),(2084538,14,0,139,0,1,0),(2507017,19,0,151,0,1,0),(3162768,29,0,73630,0,1,0),(3458102,29,1,1110,0,1,0)],
  [(581634,29,1,75,0,15,1),(599565,19,1,11,0,1,0),(1124814,29,1,75,0,15,1),(1234881,19,1,11,0,1,0),(1384330,69,1,2786,0,2786,0),(1556362,29,0,869,0,1,0),(1637503,9,1,149,0,149,0),(1868036,29,1,110,0,1,1),(2093003,49,0,131,0,2,1),(2163507,29,1,110,0,1,1),(2179089,29,1,75,0,15,1),(2492624,9,0,197,0,1,0),(2893371,54,0,5,1,5,1),(3006533,39,1,1696,0,16,0),(3107802,29,1,110,0,1,1),(3161553,19,1,11,0,1,0),(3194475,29,0,62,0,5,1),(3400160,29,1,1705,0,1,1),(3569546,19,0,332,0,67,0)],
  [(173555,29,0,985,0,1,0),(686358,19,1,2101,0,1,0),(1088056,19,1,11,0,1,0),(1404532,29,1,110,0,1,0),(1434675,54,0,5,1,5,1),(1483342,49,0,37,1,37,1),(1563537,29,1,110,0,1,0),(2371586,29,0,550,0,1,0),(2523148,74,0,3477,0,1,0),(2649784,19,1,556,0,139,0),(2864386,29,0,550,0,1,0),(3077560,19,1,11,0,1,0),(3284979,9,0,278,0,1,0)]
]
private def certChunk34 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(493935,19,1,11,0,1,0),(534183,69,0,203,0,142,0),(730749,14,0,573,0,1,0),(952553,29,1,66,0,1,0),(1184954,29,1,75,0,15,1),(1349228,54,0,5,1,5,1),(1608192,74,1,7239,0,3,0),(1766963,54,0,5,1,5,1),(1881566,29,1,65490,0,1,0),(1888406,49,0,37,1,37,1),(2134729,29,1,75,0,15,1),(2484878,54,0,5,1,5,1),(2918599,4,0,139,0,1,0),(3278484,19,1,524,0,1,0),(3301598,39,0,584,0,1,0),(3545858,29,1,66,0,1,0)],
  [(84452,29,0,550,0,1,0),(401953,44,0,46287,0,1,0),(686320,69,1,779,0,779,0),(1147239,19,0,1,0,122,1),(1631310,54,0,5,1,5,1),(1896848,34,0,407,0,1,0),(1965284,49,0,41,0,1,1),(2111844,14,1,471,0,471,0),(2422551,24,0,191,0,1,0),(2614655,19,1,81862,0,1,0),(2728426,29,0,1245,0,2,0),(2743012,29,0,375,0,2,0),(3632081,54,1,5,0,5,0)],
  [(142182,19,0,1,0,236,1),(348008,19,0,1,0,122,1),(410933,54,0,5,1,5,1),(563691,9,0,314,0,1,0),(904267,19,0,1,0,122,1),(917042,9,0,179,0,1,0),(963639,19,0,2596,0,1,1),(1436741,9,1,274,0,274,0),(1569019,19,0,151,0,1,0),(2370141,34,0,4307,0,11,0),(2498282,29,0,314,0,1,1),(3619147,54,1,5,0,5,0)],
  [(986484,29,1,110,0,1,1),(1884378,29,1,2445,0,2445,1),(2124266,9,0,278,0,1,0),(2231919,29,1,2685,0,15,1),(2247169,29,0,62,0,5,1),(2254699,4,0,131,0,1,0),(2592817,34,1,4543,0,11,0),(2626830,29,1,835,0,1,1),(2678817,19,0,692,0,11,0),(2946424,9,1,5206,0,274,0),(3063438,29,1,545,0,1,1),(3105051,14,0,167,0,1,0),(3578034,19,0,332,0,1,1),(3578334,54,0,7379,0,1,1)],
  [(663285,29,1,6490,0,1,0),(1602997,34,1,197,0,1,0),(1719729,9,0,314,0,1,0),(2148604,29,1,110,0,1,0),(2442623,29,0,550,0,1,0),(2897965,19,1,139,0,139,0),(2909962,29,0,579,0,1,0),(2978769,49,1,67,0,1,0),(3274446,34,0,129437,0,1,0)],
  [(37443,54,1,5,0,5,0),(165482,9,1,2489,0,131,0),(390301,19,0,332,0,1,1),(731819,19,0,484,0,1,1),(1005648,29,1,66,0,1,0),(1777887,44,0,12231,0,1,0),(1962854,24,0,191,0,1,0),(2160170,29,1,5475,0,1,1),(2808697,9,0,314,0,1,0)],
  [(224467,29,0,173,0,1,0),(248777,29,1,110,0,1,1),(417784,19,0,236,0,1,1),(421411,29,0,894,0,1,1),(870643,29,1,75,0,15,1),(932152,29,1,110,0,1,1),(1035490,19,0,388,0,1,1),(1073947,54,0,5,1,5,1),(1850344,29,1,382910,0,1,1),(2040113,29,1,75,0,15,1),(2132280,44,0,2727,0,1,0),(2276732,9,1,21209,0,167,0),(2282834,29,0,150015,0,2,0),(2514920,9,1,131,0,131,0),(3585996,39,0,3392,0,1,0)],
  [(168307,54,0,1,0,71,1),(867940,14,0,167,0,1,0),(1515533,29,0,894,0,5,0),(1879849,14,0,181,0,1,0),(1881020,29,1,75,0,15,0),(2810872,9,0,278,0,1,0),(3492372,9,1,149,0,149,0),(3570619,19,1,262,0,1,1)],
  [(362971,9,1,382,0,382,0),(408236,29,1,66,0,1,0),(599171,24,1,979,0,1,0),(1145948,29,0,375,0,2,0),(1513112,54,1,5,0,5,0),(1552665,14,0,489,0,1,0),(2215530,29,1,1110,0,1,0),(2401227,29,1,66,0,1,0),(3156916,19,0,122,0,1,1),(3202107,9,1,151,0,1,0),(3367802,29,0,1245,0,2,0),(3579217,29,1,49830,0,1,0)],
  [(79868,9,1,2869,0,1,0),(165459,14,1,193,0,1,0),(340160,19,0,550,0,1,0),(571523,9,0,314,0,1,0),(757314,64,0,1,0,151,1),(853995,14,0,167,0,1,0),(1248386,19,1,55,0,1,0),(2195203,49,1,163,0,163,0),(2308528,19,0,332,0,1,1),(2775519,24,0,671,0,1,0),(3200034,44,0,131,0,1,0),(3323179,9,1,3173,0,167,0)],
  [(838663,29,0,173,0,1,0),(1125063,49,0,5494,0,1,1),(1594150,29,0,11,1,11,1),(1624474,9,1,316103,0,131,0),(1690749,79,1,183896,0,1,1),(1830878,29,1,537,0,179,0),(2267410,19,1,55,0,1,0),(2379566,19,1,55,0,1,0),(2663541,44,0,303,0,5,0),(2688600,19,0,3058,0,1,0),(2859739,34,0,763,0,53,0),(3078352,19,0,550,0,1,0),(3301779,4,0,163,0,1,0),(3492621,34,1,90739,0,1,0),(3549469,4,0,151,0,1,0)],
  [(36814,14,1,12283,0,173,0),(626453,19,1,25,0,25,0),(790486,49,0,1,0,41,1),(1578981,29,0,298,0,1,1),(1742865,19,0,151,0,1,0),(1879332,29,1,314,0,2,0),(2069490,9,1,2489,0,131,0),(2190793,19,1,25,0,25,0),(2211842,14,1,179,0,1,0),(2802976,29,0,66,0,1,1),(2822377,34,1,2627,0,37,0),(3136227,64,0,13,0,43,1),(3144576,49,1,358,0,179,1),(3206984,19,1,785,0,785,0),(3214324,44,1,75,0,1,0),(3641742,9,1,7258,0,382,0)],
  [(350034,4,0,191,0,1,0),(647757,74,1,159,0,1,0),(1569632,9,0,179,0,1,0),(2163032,84,1,8041,0,187,0),(2180404,4,0,151,0,1,0),(2676769,19,1,25,0,25,0)],
  [(54,49,0,1,0,41,1),(100923,19,1,785,0,785,0),(207672,54,0,103,1,103,1),(330825,19,0,550,0,1,0),(967339,4,0,179,0,1,0),(1033973,9,0,386,0,1,0),(1104156,44,1,75,0,1,0),(1313332,39,0,584,0,1,0),(1760916,49,1,134,0,67,0),(1905184,34,0,5983,0,1,0),(1953730,19,1,25,0,25,0),(2028841,89,0,1854,0,1,1),(2261600,19,0,550,0,1,0),(3241987,69,1,250,0,250,0)],
  [(393442,79,1,88,0,11,0),(704698,19,0,151,0,1,0),(845141,34,1,583,0,53,0),(1207604,19,1,55,0,1,0),(1682826,19,1,55,0,1,0),(2107249,39,0,1208,0,1,0),(2107905,29,1,22,0,11,0),(2422684,44,1,3375,0,1,0),(2847094,24,0,167,0,1,0),(3107128,19,0,550,0,1,0),(3454234,19,1,535,0,5,1)],
  [(366298,19,1,55,0,1,0),(669193,29,0,1,0,111,1),(781767,9,0,314,0,1,0),(1112508,49,1,134,0,67,0),(1202491,29,1,22,0,1,0),(1464349,14,0,139,0,1,0),(1598392,29,1,22,0,1,0),(1799791,24,0,27383,0,1,0),(1947884,19,1,25,0,25,0),(2956749,19,1,25,0,25,0),(3461828,34,0,7139,0,1,0)],
  [(127592,64,0,533,0,43,0),(368356,19,1,125,0,5,0),(883360,64,0,1,0,559,1),(1069029,54,1,167,0,167,0),(1242804,44,1,15255,0,1,0),(1885482,14,1,282083,0,1,0),(1893730,4,0,167,0,1,0),(2192447,19,1,55,0,1,0),(2525797,79,0,394,0,1,0),(2670440,4,0,163,0,1,0),(2734107,39,0,1208,0,1,0),(2742937,69,1,5845,0,5845,0),(3094215,14,0,139,0,1,0),(3158345,79,0,4,0,53,1),(3179180,19,1,55,0,1,0)],
  [(405852,34,1,163,0,1,0),(409305,9,0,179,0,1,0),(527318,19,1,25,0,25,0),(561080,9,0,197,0,1,0),(664703,19,1,25,0,25,0),(683031,19,1,55,0,1,0),(870100,29,0,6,0,167,1),(1406933,9,1,2489,0,131,0),(1994593,19,1,25,0,25,0),(2755542,29,1,597,0,597,0),(3066776,34,0,1393,0,1,0),(3316707,49,0,1,0,41,1)],
  [(1037394,29,1,1199,0,11,1),(1506970,59,0,1,0,93,1),(1697034,34,1,9779,0,11,0),(2161488,79,1,508,0,127,0),(2297645,44,1,15,0,5,0),(2311715,19,1,535,0,5,0),(3360657,49,0,1,0,139,1),(3516908,39,0,584,0,1,0)],
  [(92063,19,1,250,0,5,0),(139826,19,0,166,0,5,0),(185235,19,1,110,0,1,0),(457167,29,1,942,0,157,1),(681765,64,1,2171,0,1,0),(1261008,19,1,50,0,25,0),(2618400,4,0,139,0,1,0),(3001916,14,0,573,0,1,0),(3575468,19,0,550,0,1,0)]
]
private def certChunk35 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(492947,29,0,66,0,1,1),(547061,19,1,110,0,1,0),(1028749,19,1,50,0,25,0),(1154823,44,0,1891,0,1,0),(1513469,19,1,7375,0,5,0),(1623604,19,1,50,0,25,0),(2218572,29,0,66,0,1,1),(2836439,19,1,50,0,25,0),(3365448,19,1,110,0,1,0),(3528160,19,1,110,0,1,0)],
  [(362298,94,0,275,1,275,1),(366051,49,0,398,0,1,1),(569433,69,1,6265,0,1,0),(917632,14,1,193,0,1,0),(1133980,19,0,550,0,1,0),(1210359,64,0,9727,0,1,0),(1332519,19,1,110,0,1,0),(1445588,19,1,110,0,1,0),(1652097,44,0,2727,0,1,0),(1742008,79,0,22,0,1,1),(2220085,19,1,50,0,25,0),(2928034,9,0,386,0,1,0),(3092056,29,0,186,1,10974,1),(3335565,4,0,191,0,1,0),(3536314,19,1,110,0,1,0)],
  [(17923,19,1,110,0,1,0),(382032,9,1,346,0,346,0),(383012,9,0,179,0,1,0),(935714,34,1,1337,0,191,0),(1011908,64,0,191,0,1,0),(2372364,44,1,915,0,1,1),(2878945,39,0,1208,0,1,0),(3208006,19,1,250,0,5,0),(3228793,9,1,11023,0,1,0)],
  [(283221,19,0,19588,0,1,0),(715951,79,1,464,0,58,0),(1352303,74,0,47,0,3,1),(1365989,19,1,1475,0,25,0),(1388966,9,1,131,0,131,0),(1518598,34,0,407,0,1,0),(1717846,49,1,158,0,1,0),(2185475,14,1,179,0,1,0),(2279817,29,1,22,0,11,0),(2720074,4,0,199,0,1,0),(2861248,44,1,695,0,1,0),(2945207,29,1,22,0,11,0),(3013635,29,0,73,1,73,1),(3061854,19,1,250,0,5,0),(3501920,34,0,6391,0,1,0),(3578397,29,0,70179,0,1,0)],
  [(435960,19,1,50,0,25,0),(474431,29,1,942,0,157,1),(563852,29,0,1,0,111,1),(576312,34,1,8393,0,763,0),(746936,64,0,13,0,43,1),(810318,49,1,137,0,1,1),(963580,19,0,550,0,1,0),(1354655,19,1,50,0,25,0),(2340569,44,1,15,0,5,0),(2587593,29,1,22,0,1,0),(2613963,44,0,2619,0,1,1),(2703431,14,1,34081,0,173,0),(2960317,29,1,22,0,1,0),(3259994,19,0,3590,0,1,0)],
  [(46556,19,1,965,0,1,0),(504195,59,1,1812,0,604,0),(525768,9,0,197,0,1,0),(1210910,49,0,1,0,41,1),(1246319,24,0,2759,0,1,0),(2180647,44,1,15,0,5,0),(2488727,14,1,5017,0,173,0),(2596700,9,0,386,0,1,0),(2888588,19,1,50,0,25,0),(3393838,19,0,716,0,25,0)],
  [(181478,9,0,386,0,1,0),(182666,54,0,1,0,71,1),(482660,74,0,183,0,1,1),(542850,4,0,199,0,1,0),(733625,29,0,158,1,158,1),(1167088,44,1,2187,0,1,0),(2373789,19,1,1675,0,5,0),(2882939,19,1,50,0,25,0),(2894949,19,1,50,0,25,0),(3218524,19,0,550,0,1,0),(3600630,9,0,179,0,1,0)],
  [(54572,29,0,6882,0,11,1),(210035,19,1,25,0,5,0),(893866,19,1,220,0,1,0),(1144694,44,0,447,0,1,1),(1155435,19,0,550,0,1,0),(1200479,84,0,101303,0,1,0),(1234935,19,1,25,0,5,0),(1765947,59,0,4,1,244,1),(1875751,14,0,181,0,1,0),(2363047,69,1,250,0,250,0),(2501844,44,1,15,0,5,0),(3061876,44,1,75,0,1,0),(3119440,19,1,25,0,5,0),(3331615,19,1,25,0,5,0),(3475814,19,1,1070,0,5,0)],
  [(389056,4,0,131,0,1,0),(626231,19,1,25,0,5,0),(931927,44,1,75,0,1,0),(1153753,19,0,166,0,5,0),(1302946,19,1,4775,0,5,0),(1942054,9,1,346,0,346,0),(1987523,54,0,149,1,149,1),(2046471,19,0,550,0,1,0),(2254492,9,1,346,0,346,0),(2647267,4,0,163,0,1,0),(2766807,69,1,1435,0,1,0),(3099313,34,1,1099,0,157,0),(3111538,19,1,1070,0,5,0),(3632402,29,0,3,0,11,1)],
  [(139256,24,0,191,0,1,0),(205942,24,0,671,0,1,0),(328545,19,1,10670,0,1,0),(415963,19,1,25,0,5,0),(1103273,19,1,25,0,5,0),(1307698,14,1,597,0,597,0),(1460797,19,1,220,0,1,0),(1762594,14,1,471,0,471,0),(2201151,14,1,179,0,1,0),(2332603,19,1,13900,0,1,0),(2867953,9,1,274,0,274,0)],
  [(264201,19,1,220,0,1,0),(311543,44,1,15,0,5,0),(448483,49,0,1,0,41,1),(471073,19,1,596,0,298,1),(1042845,4,0,151,0,1,0),(1534722,39,0,584,0,1,0),(2295478,24,0,6527,0,1,0),(2309991,44,0,4575,0,1,0),(2539095,19,1,25,0,5,0),(2786246,34,1,1177,0,11,0),(2945164,19,0,398,0,1,0),(3118894,29,0,11,1,11,1),(3176957,19,0,835,0,1,0),(3489587,34,1,16789,0,1,0),(3532598,19,1,220,0,1,0)],
  [(501585,39,1,5764,0,1,0),(639942,9,1,131,0,131,0),(1058559,29,1,186,0,62,0),(1075938,19,1,220,0,1,0),(1468693,19,1,220,0,1,0),(1758362,29,0,66,0,1,1),(2458273,34,1,3157,0,287,0),(3389437,49,0,1,0,41,1),(3430068,44,0,243,0,1,1)],
  [(39117,19,1,125,0,1,0),(208876,44,0,2727,0,1,0),(211463,89,0,1,0,27,1),(351366,49,1,158,0,1,0),(648195,19,1,220,0,1,0),(750520,74,0,3,1,8493,1),(789364,4,0,191,0,1,0),(793735,19,1,596,0,298,1),(981831,19,0,166,0,5,0),(1606125,39,0,3392,0,1,0),(1625713,14,1,151,0,1,0),(2556805,14,1,131,0,131,0),(3282709,59,0,12,1,372,1),(3420954,19,1,220,0,1,0),(3423045,39,0,33968,0,1,0)],
  [(318872,19,0,1310,0,1,0),(785319,39,0,584,0,1,0),(2359753,19,1,25,0,5,0),(2980099,19,1,220,0,1,0),(3046861,79,1,583,0,583,0),(3111681,19,1,220,0,1,0),(3281982,74,0,47,0,1,1),(3300722,9,0,278,0,1,0),(3306555,34,1,803,0,11,0),(3490783,19,1,25,0,5,0),(3619180,14,0,181,0,1,0)],
  [(281848,69,0,137,0,1,0),(305131,19,1,25,0,5,0),(545383,19,1,220,0,1,0),(786671,19,1,125,0,1,0),(1120090,14,1,471,0,471,0),(1596717,44,1,75,0,1,0),(2182139,19,0,1177,0,1,0),(3282940,34,1,583,0,53,0),(3301816,19,1,13900,0,1,0)],
  [(28260,49,0,202,0,1,1),(195292,19,0,166,0,5,0),(509086,29,1,22,0,1,0),(712726,49,0,107,1,107,1),(838036,44,0,327,0,5,1),(1026321,69,0,1582,0,5,0),(1120389,29,1,22,0,1,0),(1149015,19,0,1310,0,1,0),(1612588,19,1,25,0,5,0),(1692449,19,1,220,0,1,0),(1946075,54,1,2101,0,2101,0),(2514512,19,1,220,0,1,0),(2570354,29,1,22,0,1,0),(2582075,49,1,137,0,1,1),(3107564,19,1,335,0,335,0),(3575791,49,1,163,0,163,0),(3635745,29,1,73,0,73,0)],
  [(507925,94,0,25,1,25,1),(525983,19,0,1648,0,5,0),(1014350,29,1,22,0,11,0),(1692728,24,0,11,0,1,1),(2230202,19,1,50,0,25,0),(2853675,19,0,128,0,5,0),(2963268,59,0,3,1,2928,1),(3017758,29,1,22,0,11,0),(3355942,19,0,6250,0,1,0),(3493479,49,1,3959,0,1,1),(3504120,24,0,11,0,1,1),(3586018,29,0,5973,0,1,0),(3597260,29,0,173,0,1,0)],
  [(118327,24,0,11,0,1,1),(699782,44,1,15,0,5,0),(1007925,19,1,64,0,32,0),(1426711,24,1,1111,0,1,0),(1916393,19,0,32,0,25,0),(2053499,19,1,3245,0,1,0),(2163729,54,1,149,0,149,0),(2491366,19,1,535,0,5,0),(2613081,14,1,131,0,131,0),(2813952,29,0,1,0,111,1),(3497480,19,0,968,0,1,0),(3521067,24,0,11,0,1,1)],
  [(62176,54,0,1,1,4489,1),(274146,9,0,179,0,1,0),(352026,4,0,167,0,1,0),(534274,44,0,2943,0,1,1),(701179,19,1,64,0,32,0),(929638,24,1,36487,0,1,0),(964812,59,0,2,1,16,1),(1449023,64,0,1,0,1339,1),(1549590,19,1,250,0,5,0),(2076507,19,0,151,0,1,0),(2313953,34,1,163,0,1,0),(2776766,19,0,835,0,1,0),(3515549,49,1,226,0,2,0)],
  [(1055226,19,0,32,0,25,0),(1057436,19,0,550,0,1,0),(1608410,14,0,447,0,1,0),(1619942,19,0,1952,0,5,0),(1723544,24,1,319,0,1,0),(1993691,19,1,50,0,25,0),(2090511,19,1,50,0,25,0),(2097221,19,1,250,0,5,0),(2475361,19,1,50,0,25,0),(2668282,19,0,664,0,1,0),(2863634,19,1,1888,0,32,0),(3079828,44,1,15,0,5,0)]
]
private def certChunk36 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(137742,19,1,535,0,5,0),(212209,19,0,29768,0,5,0),(284248,19,1,50,0,25,0),(618754,49,0,1,0,41,1),(830176,49,1,134,0,67,0),(1017362,19,1,110,0,1,0),(1385043,4,0,191,0,1,0),(1422253,19,1,50,0,25,0),(1705752,9,1,151,0,1,0),(1711726,19,1,110,0,1,0),(1754643,19,0,32,0,25,0),(1867573,19,1,50,0,25,0),(1893122,24,1,31,0,1,0),(2180226,14,0,181,0,1,0),(2596729,14,0,139,0,1,0),(2762133,19,1,50,0,25,0),(2833416,19,1,1432,0,716,0),(2909021,19,1,110,0,1,0),(3142453,19,1,50,0,25,0),(3221878,19,1,50,0,25,0),(3277161,24,0,11,0,1,1),(3406000,59,0,351816,0,1,0),(3487259,19,0,128,0,5,0),(3625391,19,0,398,0,1,0)],
  [(43394,54,0,121,1,121,1),(247327,24,0,11,0,1,1),(379572,29,0,11,1,11,1),(413801,19,1,64,0,32,0),(466213,19,1,110,0,1,0),(617906,24,0,11,0,1,1),(646668,14,1,151,0,1,0),(1415238,19,1,110,0,1,0),(1420774,14,1,137,0,1,0),(1493713,19,0,128,0,5,0),(1734747,24,0,11,0,1,1),(2124125,19,1,250,0,5,0),(2141756,19,1,535,0,5,0),(2150836,29,0,11,1,11,1),(2275558,94,1,25,0,25,0),(2456515,14,0,573,0,1,0),(2855469,94,1,55,0,55,0),(3003718,14,1,471,0,471,0),(3154557,14,0,447,0,1,0),(3202088,14,0,447,0,1,0)],
  [(313689,19,0,664,0,1,0),(470924,19,1,110,0,1,0),(848191,19,0,550,0,1,0),(1030761,19,1,7850,0,5,0),(1311036,14,1,471,0,471,0),(1398563,34,0,781,0,1,0),(1663858,29,0,66,0,1,1),(1873655,19,1,110,0,1,0),(2051883,29,0,66,0,1,1),(2330748,19,0,128,0,5,0),(2518935,9,0,197,0,1,0),(2891496,19,0,550,0,1,0),(3622100,19,1,64,0,32,0),(3635669,64,0,1,0,67,1)],
  [(259409,14,0,573,0,1,0),(310680,24,1,103,0,1,0),(499890,19,0,398,0,1,0),(539556,19,1,110,0,1,0),(542329,9,0,314,0,1,0),(1336111,19,1,64,0,32,0),(1879887,19,1,250,0,5,0),(2030794,59,1,52824,0,93,0),(2551863,19,0,512,0,1,0),(2626688,24,0,11,0,1,1),(2816614,24,1,31,0,1,0),(2989246,9,1,131,0,131,0)],
  [(436367,19,0,29768,0,5,0),(547766,24,0,179,0,1,1),(1165614,59,0,4,1,24,1),(1284313,9,1,346,0,346,0),(1311330,4,0,191,0,1,0),(2081685,24,0,11,0,1,1),(2258964,4,0,167,0,1,0),(2711999,59,0,8,1,16,1),(2837000,4,0,199,0,1,0),(3328531,19,1,1390,0,5,0)],
  [(79878,4,0,167,0,1,0),(169891,4,0,167,0,1,0),(934139,9,0,386,0,1,0),(1398024,19,1,25,0,5,0),(1630372,44,1,1335,0,5,0),(2882029,19,1,3350,0,5,0),(2974619,19,1,25,0,5,0),(3318303,24,1,31,0,1,0),(3606288,29,1,22,0,11,0)],
  [(276434,4,0,131,0,1,0),(795292,19,1,1070,0,5,0),(1239090,19,1,25,0,5,0),(1437307,34,0,24367,0,11,0),(1928788,19,0,664,0,1,0),(1932098,34,0,407,0,1,0),(2193667,4,0,199,0,1,0),(2324129,19,1,220,0,1,0),(2462053,29,1,22,0,1,0),(2535957,44,1,915,0,1,1),(2719436,9,0,278,0,1,0),(2946941,24,0,11,0,1,1),(3057590,19,1,25,0,5,0)],
  [(152538,24,1,79,0,1,0),(347897,19,0,550,0,1,0),(398892,9,0,314,0,1,0),(423961,19,1,3104,0,32,1),(470867,19,1,25,0,5,0),(1147542,19,0,550,0,1,0),(1242253,19,0,128,0,5,0),(1412058,24,1,103,0,1,0),(1857725,19,0,512,0,1,0),(1927836,44,1,695,0,1,1),(2265940,64,0,403,1,27001,1),(2444748,19,1,1930,0,1,0),(2712456,34,0,37,0,31,0),(2837852,19,1,25,0,5,0),(3533822,19,0,1310,0,1,0)],
  [(123907,19,1,220,0,1,0),(1003742,19,1,220,0,1,0),(1012534,24,1,319,0,1,0),(1075798,19,1,25,0,5,0),(1344877,4,0,199,0,1,0),(1379076,24,1,319,0,1,0),(1397607,29,0,393,1,393,1),(2216822,19,1,10670,0,1,0),(2361429,19,1,28792,0,488,1),(2715158,19,1,25,0,5,0)],
  [(716595,19,1,5350,0,1,0),(1263042,19,1,1930,0,1,0),(1629607,19,0,664,0,1,0),(2109987,44,1,15,0,5,0),(2239916,59,0,96,0,1,1),(2280411,19,1,2192,0,1096,1),(2868274,19,1,220,0,1,0),(2869941,19,0,128,0,5,0),(3116597,9,0,278,0,1,0),(3240171,24,1,79,0,1,0),(3243493,4,0,191,0,1,0),(3415578,4,0,163,0,1,0),(3574979,49,1,134,0,67,0),(3609895,19,1,25,0,5,0)],
  [(265177,19,1,25,0,5,0),(345865,29,1,242,0,11,1),(453148,19,1,905,0,905,0),(475890,19,1,220,0,1,0),(670094,24,1,199,0,1,0),(707982,19,1,25,0,5,0),(1107135,19,1,3104,0,32,1),(1112591,44,1,915,0,1,0),(1846029,24,1,31,0,1,0),(1911407,19,1,25,0,5,0),(2665908,29,0,11,1,11,1),(2699106,4,0,199,0,1,0),(2726386,29,0,11,1,11,1),(2995463,14,1,471,0,471,0),(3339174,19,1,335,0,335,0),(3351092,19,0,550,0,1,0),(3460570,29,0,10758,0,1,0)],
  [(807778,24,0,11,0,1,1),(850277,39,0,7526,0,1,0),(1518573,14,1,173,0,173,0),(2262887,19,0,128,0,5,0),(2377591,19,0,512,0,1,0),(2563783,19,0,128,0,5,0),(2812008,19,1,220,0,1,0),(2896464,19,1,25,0,5,0),(2982322,29,0,165966,0,1,0),(3003026,24,0,11,0,1,1),(3564950,24,0,11,0,1,1)],
  [(117523,54,0,1,0,71,1),(331292,29,1,398,0,1,0),(413824,19,1,220,0,1,0),(469284,44,1,515,0,1,0),(670046,24,0,2759,0,1,0),(848910,14,0,181,0,1,0),(1225855,9,1,346,0,346,0),(1231072,24,0,11,0,1,1),(3068355,19,0,550,0,1,0)],
  [(643309,19,1,220,0,1,0),(708748,14,1,173,0,173,0),(758380,19,0,14344,0,1,0),(760271,19,1,25,0,5,0),(1664934,19,1,220,0,1,0),(2000368,19,1,220,0,1,0),(2342543,24,1,31,0,1,0),(2510329,9,1,274,0,274,0),(2608897,24,1,199,0,1,0),(2610086,19,1,2500,0,1,0),(2918588,54,1,61,0,1,0),(2973396,19,1,25,0,5,0)],
  [(41676,19,0,550,0,1,0),(55569,19,1,55,0,1,0),(194642,9,1,5206,0,274,0),(626610,19,1,32,0,32,0),(635726,19,0,64,0,5,1),(1313714,4,0,131,0,1,0),(1564020,54,0,7991,0,1,0),(2078140,19,1,815,0,1,0),(2489408,59,0,12,1,24,1),(2519757,29,1,6882,0,6882,1),(2678764,19,0,835,0,1,0),(2893924,24,1,9487,0,1,0),(3060022,19,0,512,0,1,0),(3076931,19,1,25,0,25,0),(3246653,14,0,167,0,1,0),(3468317,14,1,137,0,1,0),(3631331,19,1,25,0,25,0)],
  [(5378,29,1,22,0,1,0),(50086,54,0,59,1,9617,1),(599898,29,1,537,0,537,0),(765681,19,1,55,0,1,0),(834836,19,1,695,0,5,0),(1244423,19,1,55,0,1,0),(1310448,19,0,64,0,5,1),(1490213,9,1,5206,0,274,0),(1672663,24,1,31,0,1,0),(2114500,19,1,32,0,32,0),(2135534,69,1,1250,0,50,0),(2545864,19,0,128,0,5,0),(2921373,19,1,55,0,1,0),(3210355,54,0,197,0,1,1),(3420268,19,1,32,0,32,0),(3477198,29,1,22,0,1,0)],
  [(914251,34,1,1177,0,11,0),(917394,19,1,125,0,5,0),(1022251,19,1,55,0,1,0),(1182456,59,0,12,1,24,1),(1565190,19,0,64,0,5,1),(1581236,19,1,944,0,944,0),(1695638,19,1,55,0,1,0),(1855955,24,0,11,0,1,1),(1899687,49,1,158,0,1,0),(2087248,64,1,179,0,1,1),(2108796,44,1,295,0,1,0),(2163874,19,1,1675,0,5,1),(2367771,19,1,55,0,1,0),(2607302,14,1,4379,0,1,0),(3094968,24,0,7031,0,1,0),(3499916,19,1,944,0,944,0)],
  [(32494,44,1,15,0,5,0),(638265,19,0,256,0,1,1),(1070752,14,1,151,0,1,0),(1093226,19,0,664,0,1,0),(1131188,59,1,2528,0,316,1),(1253059,24,1,319,0,1,0),(1521465,19,0,151,0,1,0),(1660216,29,0,3,0,11,1),(2117962,34,1,4543,0,11,0),(2717401,19,0,512,0,1,0),(2896833,14,1,137,0,1,0),(3213619,9,1,47291,0,131,0),(3480588,29,0,111,0,1,1),(3494884,14,1,173,0,173,0)],
  [(971216,19,1,965,0,1,1),(1344801,29,0,1826,0,1,0),(1347810,19,1,32,0,32,0),(1406978,19,1,55,0,1,0),(1683466,19,1,32,0,32,0),(1699034,19,1,32,0,32,0),(1829282,19,0,32,0,25,0),(1970354,9,0,179,0,1,0),(2550033,34,0,61537,0,37,0),(2689213,14,1,179,0,1,0),(3100933,19,1,1096,0,1096,0),(3156853,59,1,64,0,2,0),(3357717,19,1,125,0,5,0),(3413333,59,0,96,0,1,1),(3568866,19,1,535,0,5,1)],
  [(49538,44,1,15,0,5,0),(216551,9,1,2489,0,131,0),(455395,59,1,256,0,64,0),(605536,19,1,32,0,32,0),(669907,19,1,55,0,1,0),(787319,19,1,25,0,25,0),(1207786,19,1,944,0,944,0),(1624421,9,0,179,0,1,0),(1791770,9,1,308579,0,149,0),(1821467,24,0,11,0,1,1),(2152625,19,1,535,0,5,1),(3348155,39,0,111617,0,1,0),(3364803,29,0,11,1,11,1)]
]
private def certChunk37 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(209549,19,1,55,0,1,0),(488991,19,0,3776,0,5,0),(1285055,19,0,64,0,5,1),(1465125,19,1,25,0,25,0),(1534025,19,1,25,0,25,0),(1743070,19,0,550,0,1,0),(1825422,24,1,31,0,1,0),(1836172,44,1,15,0,5,0),(1862486,19,1,55,0,1,0),(1875497,39,1,9964,0,94,0),(2164131,19,1,32,0,32,0),(2821755,19,1,2675,0,1,1),(2901877,29,0,298,0,1,1),(3287501,44,1,28675,0,1,0),(3426439,19,0,151,0,1,0),(3591367,19,0,512,0,1,0)],
  [(46059,19,1,55,0,1,0),(101929,59,0,3,0,32,1),(149174,19,0,835,0,1,0),(235603,24,1,31,0,1,0),(270767,19,1,55,0,1,0),(282744,34,0,6391,0,1,0),(1216381,19,0,1192,0,5,0),(2027490,19,0,128,0,5,0),(2078925,19,1,55,0,1,0),(2166516,19,1,625,0,1,0),(2515549,59,1,32,0,2,0),(2763821,19,0,664,0,1,0),(2801239,19,1,488,0,488,0),(3271738,19,0,64,0,5,1)],
  [(409591,24,1,31,0,1,0),(872228,19,1,55,0,1,0),(1137889,9,0,314,0,1,0),(1258474,24,0,11,0,1,1),(2083482,9,1,6574,0,346,0),(2729676,24,0,191,0,1,0),(3315235,54,0,59,1,59,1),(3435162,19,0,550,0,1,0)],
  [(231020,19,0,550,0,1,0),(262919,14,1,151,0,1,0),(362421,29,1,22,0,11,0),(415983,14,0,167,0,1,0),(572976,19,1,535,0,5,0),(1358817,19,1,110,0,1,0),(1764995,19,1,50,0,25,0),(1802027,44,1,15,0,5,0),(1819333,49,1,254,0,2,0),(1861754,19,0,3776,0,5,0),(2027208,9,1,131,0,131,0),(2042129,24,0,11,0,1,1),(2225747,44,1,15,0,5,0),(2500494,44,1,695,0,1,1),(2695026,9,1,274,0,274,0)],
  [(17380,19,0,664,0,1,0),(80237,29,0,62,1,62,1),(136037,29,1,341,0,1,0),(273463,29,0,249,0,2,1),(438254,9,1,167,0,167,0),(1136303,19,0,664,0,1,0),(1868563,89,1,61,0,61,0),(2595916,19,0,32,0,25,0),(3424240,34,1,902791,0,149,0),(3534039,44,1,15,0,5,0)],
  [(250927,24,1,163,0,1,1),(503360,19,1,110,0,1,0),(929723,19,1,6950,0,1,0),(2408504,39,0,7526,0,1,0),(2573456,9,0,197,0,1,0),(2746962,19,1,64,0,32,0),(2802130,19,1,64,0,32,0),(2819482,19,0,128,0,5,0),(3529713,19,0,550,0,1,0)],
  [(437009,19,0,32,0,25,0),(1161098,49,1,166,0,166,0),(1810590,24,1,31,0,1,0),(1960102,39,1,772,0,1,0),(2000909,19,0,6208,0,5,0),(2281964,19,0,550,0,1,0),(2380456,39,1,772,0,1,0),(2451277,19,1,64,0,32,0),(2579094,19,1,1475,0,25,0),(2957109,19,0,512,0,1,0),(3258181,19,1,110,0,1,0),(3266426,29,0,3,0,11,1),(3474475,4,0,199,0,1,0)],
  [(547483,19,1,110,0,1,0),(614208,29,0,579,0,1,0),(855954,19,0,6592,0,1,0),(952575,19,0,664,0,1,0),(1030364,24,0,11,0,1,1),(1784455,19,1,110,0,1,0),(2442852,24,0,11,0,1,1),(3283621,19,1,50,0,25,0),(3345884,24,1,31,0,1,0)],
  [(265067,24,0,11,0,1,1),(363922,49,1,398,0,199,0),(686840,19,0,1310,0,1,0),(904893,14,1,131,0,131,0),(1149577,24,0,11,0,1,1),(2602565,49,0,37,1,37,1),(3483830,89,1,129042,0,603,1)],
  [(341043,19,0,128,0,5,0),(479609,14,1,471,0,471,0),(914264,19,1,50,0,25,0),(1136545,14,1,137,0,1,0),(1189167,24,1,79,0,1,0),(1294227,19,1,110,0,1,0),(1506107,19,1,64,0,32,0),(1751852,24,0,11,0,1,1),(2037343,19,1,110,0,1,0),(2729771,19,1,110,0,1,0),(2763104,14,0,167,0,1,0),(3227949,19,1,250,0,5,0),(3244360,14,0,573,0,1,0),(3297028,29,0,219,0,2,1)],
  [(759122,24,1,31,0,1,0),(878585,19,1,50,0,25,0),(997681,19,0,835,0,1,0),(1224368,69,0,1582,0,5,0),(1792507,24,1,5983,0,1,0),(1957410,19,0,32,0,25,0),(2221101,19,1,110,0,1,0),(2433896,19,1,110,0,1,0),(2603779,49,1,79,0,79,0),(3086367,59,0,3,0,16,1),(3125568,24,0,11,0,1,1),(3195443,24,0,2759,0,1,0),(3540298,14,0,573,0,1,0),(3635316,19,1,110,0,1,0)],
  [(642030,44,0,243,0,1,1),(1247680,14,1,471,0,471,0),(1712135,24,1,6943,0,1,0),(2110876,9,0,278,0,1,0),(2179591,19,1,50,0,25,0),(2365609,19,0,128,0,5,0),(2611000,44,1,915,0,1,1),(2979940,24,1,163,0,1,1),(3042011,19,1,1250,0,1,0),(3222897,14,1,471,0,471,0)],
  [(122236,19,0,128,0,5,0),(518321,29,1,341,0,11,0),(547432,19,0,550,0,1,0),(1170244,19,1,64,0,32,1),(1253528,29,1,22,0,11,0),(1696165,24,0,11,0,1,1),(1834166,19,0,1192,0,5,0),(1931293,29,1,242,0,1,0),(1936507,19,1,25,0,5,0),(2063012,19,0,550,0,1,0),(2118007,19,0,29768,0,5,0),(2127632,19,1,25,0,5,0),(2174717,14,0,181,0,1,0),(3071449,29,1,474,0,1,0),(3445581,59,0,3,0,16,1),(3497951,19,1,220,0,1,0),(3521226,59,0,4,1,24,1)],
  [(59493,19,1,25,0,5,0),(668978,14,1,131,0,131,0),(1009299,24,0,11,0,1,1),(1487414,19,0,3776,0,5,0),(1806168,19,1,25,0,5,0),(1824086,19,1,64,0,32,1),(1971190,19,1,64,0,32,1),(2284821,34,0,1529,0,1,0),(2617540,19,0,3685,0,1,0),(2867439,14,0,139,0,1,0),(3019271,19,1,220,0,1,0),(3064966,19,0,335,0,32,1),(3091540,14,0,167,0,1,0),(3567081,29,0,1,0,5766,1)],
  [(173644,19,1,64,0,32,1),(417068,19,0,1952,0,5,0),(877498,29,0,579,0,1,0),(938925,9,1,131,0,131,0),(1396101,29,1,1441,0,1441,1),(1509682,9,1,149,0,149,0),(1545716,19,0,512,0,1,0),(1644553,14,1,3799,0,131,0),(1910874,59,1,2568,0,1,0),(2034050,19,1,125,0,1,0),(2499911,9,0,314,0,1,0),(2894136,74,1,19,0,1,0),(2969534,59,0,8,0,93,1),(3589033,19,0,3685,0,1,0)],
  [(422708,19,1,220,0,1,0),(740166,19,1,25,0,5,0),(761968,14,0,181,0,1,0),(1437593,19,0,151,0,1,0),(1657470,59,0,381,0,32,0),(2113672,19,1,220,0,1,0),(2573085,4,0,167,0,1,0),(2693406,19,1,125,0,1,0),(2909653,29,0,314,0,1,1),(3258140,29,0,3,0,11,1),(3455970,44,0,835,0,1,0),(3471764,54,0,737,0,1,1),(3475363,24,1,3103,0,1,0),(3603160,19,1,517495,0,1,0)],
  [(127950,54,0,1727,0,1,0),(303553,19,1,25,0,5,0),(357885,49,0,139,0,1,1),(1192576,59,1,8,0,8,0),(1289342,19,0,151,0,1,0),(1470227,14,0,181,0,1,0),(1553200,9,1,149,0,149,0),(1777091,29,0,894,1,894,1),(1827138,19,1,25,0,5,0),(2119995,49,1,382,0,1,1),(2367491,14,0,167,0,1,0),(2492008,19,1,9050,0,5,0),(2761973,19,1,125,0,1,0),(2819033,19,1,25,0,5,0),(2915354,9,1,151,0,1,0),(3108080,9,0,314,0,1,0),(3243355,74,0,1083,0,1,1),(3381301,49,1,358,0,179,1)],
  [(21648,29,0,11,1,11,1),(91421,29,0,11,1,11,1),(288984,19,0,1192,0,5,0),(435022,19,0,1576,0,1,0),(696839,9,1,274,0,274,0),(1295965,19,1,25,0,5,0),(1296883,19,1,220,0,1,0),(1813721,24,1,79,0,1,0),(1829845,14,1,151,0,1,0),(1863945,19,1,25,0,5,0),(1931034,14,1,193,0,1,0),(2326195,19,0,664,0,1,0),(2619235,19,1,125,0,1,0),(2769418,19,1,64,0,32,1),(3294264,9,1,131,0,131,0),(3329235,19,1,125,0,1,0)],
  [(17673,49,0,131,0,2,1),(428285,9,0,278,0,1,0),(1568532,29,0,298,0,1,1),(2424990,14,0,573,0,1,0),(2434108,44,1,695,0,1,1),(2447352,29,1,186,0,62,0),(2584558,29,1,186,0,62,0),(2791547,4,0,199,0,1,0),(3294762,49,1,254,0,2,0),(3418477,19,0,512,0,1,0),(3426863,24,0,11,0,1,1),(3443503,19,1,220,0,1,0)],
  [(238678,4,0,167,0,1,0),(497727,19,1,25,0,5,0),(643069,44,1,695,0,1,1),(824866,24,0,191,0,1,0),(1066203,24,1,31,0,1,0),(1140835,14,1,131,0,131,0),(1402258,19,1,220,0,1,0),(1414854,74,1,57,0,3,0),(1706301,24,0,11,0,1,1),(2060155,14,1,173,0,173,0),(2453980,14,1,151,0,1,0),(2668281,14,0,489,0,1,0),(2757689,19,0,14344,0,1,0),(2786289,19,1,220,0,1,0),(2874663,19,1,220,0,1,0),(3218337,19,1,25,0,5,0),(3531592,4,0,131,0,1,0),(3539300,19,0,119072,0,1,0)]
]
private def certChunk38 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(245830,19,0,398,0,1,0),(287766,24,0,11,0,1,1),(449837,19,1,220,0,1,0),(996635,19,1,64,0,32,1),(1257416,24,0,11,0,1,1),(1894149,14,0,489,0,1,0),(2155915,19,0,968,0,1,0),(2479852,19,1,785,0,5,0),(2546459,19,1,220,0,1,0),(2841568,19,1,25,0,5,0),(3276637,4,0,179,0,1,0)],
  [(187178,29,0,98106,0,1,0),(907125,19,0,13375,0,1,0),(1079684,19,1,55,0,1,0),(1195799,19,0,835,0,1,0),(1460312,29,1,22,0,1,0),(1836226,14,0,573,0,1,0),(1952369,19,1,55,0,1,0),(1995490,14,1,137,0,1,0),(2209812,29,0,81663,0,1,0),(2507803,19,0,398,0,1,0),(2621150,19,1,125,0,5,0),(2791708,19,1,488,0,488,0),(2826347,4,0,163,0,1,0),(2916690,9,1,2489,0,131,0),(3124994,9,1,3173,0,167,0),(3148201,19,1,55,0,1,0),(3307689,29,0,1,0,894,1),(3617731,19,1,32,0,32,0)],
  [(291395,19,1,944,0,944,0),(355659,9,1,7258,0,382,0),(464470,54,1,517,0,517,1),(609022,19,0,550,0,1,0),(1117124,49,1,386,0,193,0),(1248499,24,0,11,0,1,1),(1277810,19,0,664,0,1,0),(1371135,19,1,55,0,1,0),(1385084,44,0,1359,0,1,1),(1481662,4,0,199,0,1,0),(1636487,19,1,625,0,1,0),(1753551,39,1,1903,0,1,0),(1958461,19,0,64,0,5,1),(1963629,19,0,64,0,5,1),(2010788,24,1,583,0,1,0),(2144017,19,0,550,0,1,0),(2243774,44,1,15,0,5,0),(2303215,94,1,125,0,5,0),(3080987,19,1,625,0,1,0),(3095076,59,0,93,0,1,1),(3347002,19,1,25,0,25,0),(3413933,19,0,64,0,5,1),(3605662,19,1,125,0,5,0)],
  [(637021,14,0,181,0,1,0),(698730,19,1,55,0,1,0),(936872,14,1,137,0,1,0),(1243536,19,0,512,0,1,0),(1633960,19,0,64,0,5,1),(1841886,24,1,319,0,1,0),(1968614,19,1,55,0,1,0),(2297586,24,1,3103,0,1,0),(2540120,19,0,64,0,5,1),(3513232,19,0,512,0,1,0)],
  [(166451,14,0,447,0,1,0),(194492,9,0,197,0,1,0),(649141,19,1,55,0,1,0),(943237,19,1,55,0,1,0),(1176564,29,0,222,0,11,1),(1262191,29,0,173,0,1,0),(1380915,19,1,25,0,25,0),(1632305,19,0,32,0,25,0),(1957061,19,0,64,0,5,1),(2134565,19,0,4825,0,1,0),(2177317,14,1,137,0,1,0),(2450315,19,1,25,0,25,0),(2577065,19,0,32,0,25,0),(2638095,19,0,550,0,1,0),(2777158,4,0,139,0,1,0),(2806253,19,0,7808,0,1,0),(3074123,14,0,573,0,1,0),(3146097,19,1,55,0,1,0)],
  [(362256,19,1,55,0,1,0),(549719,19,1,32,0,32,0),(590457,19,1,25,0,25,0),(682373,19,0,1648,0,5,0),(744924,19,1,55,0,1,0),(755751,19,1,32,0,32,0),(1279577,19,1,25,0,25,0),(1440906,29,0,1,0,362,1),(2498641,9,0,278,0,1,0),(2754113,24,1,31,0,1,0),(3178523,19,0,64,0,5,1),(3487598,19,0,968,0,1,0),(3495345,24,0,11,0,1,1)],
  [(854,9,1,2869,0,1,0),(498522,19,1,32,0,32,0),(533447,29,0,66,0,1,1),(861764,9,1,5206,0,274,0),(1034956,24,0,11,0,1,1),(1041089,44,1,75,0,1,0),(1442997,59,0,4,1,128,1),(1491448,19,1,25,0,25,0),(1649716,29,0,66,0,1,1),(1903074,19,1,32,0,32,0),(2277370,19,1,55,0,1,0),(2331655,14,0,181,0,1,0),(3233408,19,1,25,0,25,0),(3278195,94,1,605,0,11,1),(3322657,59,0,4,1,96,1),(3342938,19,0,628975,0,1,0),(3415436,29,0,66,0,1,1),(3501384,19,1,55,0,1,0),(3641458,9,1,6574,0,346,0)],
  [(976875,29,0,186,1,186,1),(1235962,24,0,11,0,1,1),(1477885,19,1,32,0,32,0),(1699962,29,1,358,0,179,0),(1866401,19,0,64,0,5,1),(1987566,59,0,8,0,1,1),(2434250,9,1,2831,0,149,0),(2830982,64,0,151,1,6493,1)],
  [(436620,19,0,3776,0,5,0),(936996,14,0,489,0,1,0),(1026268,4,0,179,0,1,0),(1152269,19,0,1432,0,5,1),(2236213,24,1,31,0,1,0),(2347711,54,1,59,0,59,0),(2600270,4,0,191,0,1,0),(2839364,4,0,163,0,1,0),(2951259,24,0,2759,0,1,0),(3582317,19,1,55,0,1,0)],
  [(173179,19,1,179225,0,1,0),(488345,9,1,137902,0,382,0),(892826,29,1,22,0,11,0),(962504,19,1,25,0,25,0),(1049923,79,1,29,0,1,0),(1647646,14,0,139,0,1,0),(1700427,44,1,15,0,5,0),(2161068,24,1,1111,0,1,0),(2162894,19,1,25,0,25,0),(3050638,9,1,2831,0,149,0),(3430441,19,1,32,0,32,0)],
  [(336294,19,0,332,0,1,1),(1099114,54,1,4453,0,1,0),(1269106,9,1,4579,0,1,0),(1479548,19,0,550,0,1,0),(1773775,19,0,596,0,5,1),(2023829,59,1,39804,0,186,1),(2250989,9,1,6574,0,346,0),(2365293,9,0,314,0,1,0),(2650617,29,1,139,0,1,1),(2741370,39,0,1208,0,1,0),(3005510,44,1,15,0,5,0),(3086076,19,1,55,0,1,0),(3608021,19,1,535,0,5,1)],
  [(432456,49,0,41,0,1,1),(880731,9,1,29616611,0,131,0),(1200930,19,1,1675,0,5,1),(1435574,34,1,4543,0,11,0),(1763261,29,0,11,1,11,1),(1794264,19,1,55,0,1,0),(1972737,44,0,243,0,1,1),(1994498,49,1,79,0,79,0),(2179560,19,1,125,0,5,0),(2203134,19,1,55,0,1,0),(2477873,69,1,1090,0,1,0),(2494659,69,1,1090,0,1,0),(2616942,49,0,37,1,37,1),(2806479,29,0,11,1,11,1),(2881521,29,1,803,0,11,0),(3406909,64,0,559,0,137,1)],
  [(16194,19,1,55,0,1,0),(351981,14,1,179,0,1,0),(792485,29,0,219,0,2,1),(1050728,29,0,66,0,1,1),(1328453,19,0,332,0,1,1),(1474453,19,1,55,0,1,0),(1892885,34,1,1829,0,1,0),(2184110,4,0,151,0,1,0),(2355320,44,1,15,0,5,0),(2689602,44,0,4575,0,1,0),(3099757,49,0,7979,0,1,1),(3269376,19,1,25,0,25,0),(3280797,94,1,605,0,11,0)],
  [(28660,19,1,55,0,1,0),(1279242,19,1,4525,0,5,1),(1462959,44,1,15,0,5,0),(1600640,79,1,4384,0,32,1),(1617415,19,1,535,0,5,1),(1655669,54,1,59,0,59,0),(1794369,19,1,55,0,1,0),(1849012,19,1,3475,0,1,0),(1978696,19,1,55,0,1,0),(2232453,29,0,186,1,186,1),(2635879,14,1,179,0,1,0),(2697230,14,1,137,0,1,0),(2931603,54,0,59,0,517,1),(3136111,64,0,1,0,167,1),(3369245,29,1,242,0,11,1),(3553388,34,1,803,0,11,0),(3602775,4,0,167,0,1,0)],
  [(11534,44,0,7303,0,1,0),(485576,4,0,167,0,1,0),(1076565,19,1,695,0,5,0),(1543823,19,1,25,0,25,0),(1865422,49,1,202,0,101,0),(2012611,89,0,1,0,27,1),(2544792,19,1,55,0,1,0),(2688956,19,1,52595,0,5,1),(2936552,44,1,1515,0,1,0),(3010478,19,1,125,0,5,0),(3114543,19,1,25,0,25,0),(3299622,49,1,202,0,101,0)],
  [(633118,19,1,535,0,5,1),(1240343,19,1,535,0,5,1),(1759933,14,1,173,0,173,0),(3023295,29,1,197,0,1,1),(3078297,14,1,471,0,471,0),(3258913,29,0,73,1,73,1),(3319800,19,0,412,0,335,1),(3404510,19,1,55,0,1,0),(3413077,9,0,179,0,1,0)],
  [(170716,34,1,21497,0,37,0),(263666,29,0,62,1,62,1),(369648,29,0,579,0,1,0),(576921,29,0,62,1,62,1),(605031,39,0,584,0,1,0),(662039,14,1,173,0,173,0),(770829,34,0,1529,0,1,0),(878766,59,1,642,0,321,0),(940043,89,1,1314,0,73,0),(996859,19,1,55,0,1,0),(1332193,69,1,730,0,10,0),(1361400,44,0,1359,0,1,1),(1517008,64,0,13,1,559,1),(2219463,44,1,13275,0,1,0),(2316772,19,1,25,0,25,0),(2649208,29,1,22,0,1,0),(2829777,19,0,8150,0,1,0),(2897077,19,1,25,0,25,0),(3058381,49,0,41,0,1,1),(3187845,29,1,22,0,1,0),(3475357,19,0,550,0,1,0)],
  [(474775,4,0,499,0,1,0),(685951,69,1,250,0,250,0),(1066286,19,1,55,0,1,0),(1345884,19,0,550,0,1,0),(1411244,19,1,25,0,25,0),(2468105,19,1,535,0,5,1),(2668670,49,0,139,0,1,1),(2731043,29,0,1826,0,1,0),(3160730,14,1,5597,0,1,0),(3387072,29,0,6882,0,11,1),(3413555,44,1,8175,0,1,1)],
  [(42192,79,1,4796,0,11,1),(394278,59,1,37,0,1,0),(1305406,29,0,314,0,1,1),(2189073,29,1,249,0,249,0),(2277109,9,1,2489,0,131,0),(2520356,49,0,37,1,37,1),(2693316,29,0,3,0,11,1),(2882013,44,1,15,0,5,0),(3068468,44,1,20115,0,1,0)],
  [(87118,54,0,59,1,59,1),(1487060,29,1,242,0,11,1),(1977201,34,0,1903,0,1,0),(2046619,19,1,250,0,5,0),(2078061,29,0,3,0,191,1),(2272364,19,1,50,0,25,0),(2447550,44,1,13275,0,1,0),(2490320,19,1,110,0,1,0),(2519017,44,1,15,0,5,0),(2960591,9,1,274,0,274,0),(3354373,54,0,89,0,1,1),(3455208,94,1,2755,0,29,0)]
]
private def certChunk39 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(704504,4,0,163,0,1,0),(1049915,4,0,151,0,1,0),(2051974,44,0,131,0,1,0),(2055480,29,0,11,1,11,1),(2088474,19,1,110,0,1,0),(2276705,4,0,167,0,1,0),(2321663,19,1,110,0,1,0),(2500634,94,1,57475,0,11,1),(2566793,9,1,346,0,346,0),(2645759,59,1,1308,0,1,0),(2771577,99,0,332,0,1,1),(3292610,39,0,584,0,1,0),(3418795,24,0,1199,0,1,0),(3600342,29,0,11,1,11,1)],
  [(57803,29,0,537,1,537,1),(200748,29,1,222,0,1,0),(450434,19,1,110,0,1,0),(845447,19,1,50,0,25,0),(969326,19,1,110,0,1,0),(1130952,19,1,1675,0,5,0),(1432623,44,0,16895,0,1,0),(1509003,29,0,66,0,1,1),(2641897,14,1,131,0,131,0),(2653899,19,1,110,0,1,0),(2852846,39,0,2222,0,1,0),(3244972,19,1,50,0,25,0),(3416827,19,1,50,0,25,0),(3515884,49,0,358,0,83,0),(3544987,19,0,550,0,1,0)],
  [(88758,19,1,50,0,25,0),(517307,29,1,166,0,1,0),(926155,89,1,477,0,53,0),(1020636,34,0,917,0,1,0),(1418162,19,1,110,0,1,0),(1556244,44,0,12099,0,1,0),(1725965,64,1,163,0,1,0),(1850526,34,0,407,0,1,0),(2396138,19,1,50,0,25,0),(2666074,4,0,179,0,1,0),(2740120,9,1,149,0,149,0),(2938049,9,1,151,0,1,0),(3483676,19,1,110,0,1,0)],
  [(11529,19,0,550,0,1,0),(90587,54,0,67,1,67,1),(2820484,19,1,1675,0,5,0),(3537780,14,0,167,0,1,0),(3636567,44,0,303,0,5,0)],
  [(23640,29,0,218,1,218,1),(325125,29,1,22,0,11,0),(353981,29,1,906,0,453,0),(468833,14,1,471,0,471,0),(615621,79,0,1342,0,1,0),(867807,19,1,50,0,25,0),(1246721,19,1,110,0,1,0),(1620116,19,1,110,0,1,0),(1721542,19,1,50,0,25,0),(1964821,29,0,218,1,218,1),(2046435,69,1,710,0,710,0),(2085694,69,0,7175,0,1,0),(2105904,29,1,22,0,11,0),(2189706,9,0,278,0,1,0),(2346555,29,1,474,0,1,0),(2428270,29,1,22,0,11,0),(2461229,44,1,15,0,5,0),(2572155,19,1,110,0,1,0),(2593483,29,0,166,0,1,1),(2720304,19,1,1390,0,5,0),(3018832,19,0,550,0,1,0),(3129304,24,0,167,0,1,0),(3381912,19,1,50,0,25,0),(3604637,9,1,274,0,274,0)],
  [(1374257,29,1,22,0,1,0),(1496786,9,0,278,0,1,0),(2320580,14,1,193,0,1,0),(2486266,14,0,447,0,1,0),(2713435,19,1,110,0,1,0),(3126903,19,0,550,0,1,0),(3574811,94,1,63125,0,101,1),(3601254,39,1,73000582,0,1,0)],
  [(187951,19,1,110,0,1,0),(250574,19,1,110,0,1,0),(437333,44,1,695,0,1,1),(557837,19,1,21010,0,1,0),(595559,54,1,193,0,193,0),(976113,14,1,5017,0,173,0),(1027799,9,1,274,0,274,0),(1113956,69,0,51611,0,1,0),(1221026,34,1,163,0,1,0),(1397982,44,1,363735,0,1,0),(1465046,9,0,278,0,1,0),(1515189,14,1,13659,0,471,0),(1620306,94,1,1045,0,11,0),(1909768,44,1,15,0,5,0),(1929494,99,0,2,0,961,1),(2285044,14,0,447,0,1,0),(2918810,9,1,274,0,274,0),(3114843,74,0,249,0,1,1)],
  [(508959,49,1,226,0,226,0),(902072,9,0,278,0,1,0),(1289173,44,1,15,0,5,0),(1380181,19,1,50,0,25,0),(2107006,19,0,166,0,5,0),(2330122,29,0,3,0,11,1),(2576409,9,1,382,0,382,0),(2665537,44,1,75,0,1,0),(3324255,4,0,167,0,1,0),(3548034,29,0,111,0,1,1),(3612076,14,1,193,0,1,0)],
  [(95648,34,1,583,0,53,0),(304319,74,1,2641,0,19,0),(669541,19,1,25,0,5,0),(717018,9,1,131,0,131,0),(746961,19,1,125,0,1,0),(841901,19,0,550,0,1,0),(1053321,19,0,550,0,1,0),(1122433,14,1,173,0,173,0),(1346920,44,1,15,0,5,0),(1446539,9,1,274,0,274,0),(1559833,39,0,328,0,101,0),(1640544,44,0,2595,0,1,0),(2091108,74,1,19,0,1,0),(3104489,19,1,3260,0,1,0),(3589699,19,1,93605,0,1,0)],
  [(852715,29,0,11,1,11,1),(900151,29,1,27886,0,1,0),(1087010,64,0,80327,0,1,1),(1385361,54,1,59,0,59,0),(1702911,44,0,2727,0,1,0),(1853011,29,0,11,1,11,1),(2222872,59,0,54102,0,1,0),(2762309,19,1,10670,0,1,0),(3002649,74,0,1,1,57,1),(3299736,19,1,220,0,1,0)],
  [(274550,44,1,23175,0,1,0),(349198,19,1,220,0,1,0),(353255,34,0,117469,0,1,0),(485750,9,0,314,0,1,0),(817566,19,0,32204,0,1,0),(1601788,44,1,15,0,5,0),(1788870,4,0,191,0,1,0),(1862810,39,0,584,0,1,0),(1903094,19,1,25,0,5,0),(2184829,19,1,125,0,1,0),(2772090,34,0,917,0,1,0),(3131561,64,0,13,0,43,1),(3383766,44,1,15,0,5,0),(3461327,14,0,167,0,1,0),(3503382,19,0,28556,0,1,0)],
  [(12021,29,1,222,0,111,0),(466031,34,1,2035691,0,173,0),(665042,34,0,407,0,1,0),(723037,64,1,4891,0,73,0),(957358,19,1,220,0,1,0),(1708601,34,1,803,0,11,0),(2066964,29,1,222,0,111,0),(2180569,19,1,220,0,1,0),(2495469,49,1,214,0,1,0),(2861052,4,0,179,0,1,0),(3304934,9,0,314,0,1,0)],
  [(147441,19,1,125,0,1,0),(647574,64,0,1,0,559,1),(1065701,19,1,3350,0,5,0),(1066421,19,1,25,0,5,0),(1191123,44,0,2727,0,1,0),(1793920,44,1,15,0,5,0),(1845291,19,1,2500,0,1,0),(2350503,29,1,942,0,157,0),(2727678,64,1,131,0,1,0),(2888290,19,1,220,0,1,0),(3015871,19,1,25,0,5,0),(3425599,19,1,695,0,1,0),(3488713,49,1,13778,0,2,0)],
  [(1236821,4,0,151,0,1,0),(1552485,19,1,220,0,1,0),(1700447,64,0,13,0,107,1),(1805304,19,1,25,0,5,0),(2058002,54,0,1,0,89,1),(2518077,59,0,36579,0,1,0),(2568324,19,0,550,0,1,0),(2711278,44,1,15,0,5,0),(2772190,49,1,254,0,2,0),(2788950,4,0,151,0,1,0),(2970417,14,0,573,0,1,0),(3168022,19,1,220,0,1,0),(3444550,9,0,314,0,1,0),(3471819,9,1,274,0,274,0),(3535244,19,1,25,0,5,0)],
  [(27524,14,1,137,0,1,0),(59201,24,0,1991,0,1,0),(72305,19,1,13900,0,1,0),(162729,64,0,163,0,37,1),(446162,29,1,22,0,1,0),(866431,34,1,1177,0,11,0),(1081702,29,0,62,1,62,1),(1498954,69,0,965,0,1,0),(1588339,9,1,131,0,131,0),(1865162,29,1,834,0,1,0),(1899914,44,1,915,0,1,1),(2142821,24,0,671,0,1,0),(2152991,34,0,32333,0,1,0),(2258709,29,1,22,0,1,0),(2374121,29,0,23837,0,1,0),(2596271,19,1,220,0,1,0),(2793370,19,1,25,0,5,0)],
  [(105821,39,0,656,0,163,0),(159084,19,1,220,0,1,0),(232884,19,0,1538,0,1,0),(290137,19,0,4825,0,1,0),(374442,14,1,3799,0,131,0),(437341,9,1,382,0,382,0),(747210,19,1,200860,0,1,0),(1076064,34,0,917,0,1,0),(1281373,59,0,411,0,2,0),(1710442,19,0,1310,0,1,0),(1877756,54,1,121,0,121,0),(2680272,19,0,44402,0,1,0),(2699809,9,1,167,0,167,0),(3254615,4,0,131,0,1,0),(3289283,4,0,311,0,1,0),(3339249,4,0,331,0,1,0),(3372832,19,0,1310,0,1,0),(3411201,14,1,5191,0,1,0),(3459970,44,0,31415,0,1,0),(3465397,19,1,25,0,5,0)],
  [(417774,19,1,25,0,5,0),(932738,39,1,772,0,1,0),(1361432,19,1,220,0,1,0),(1477892,29,0,314,0,1,1),(1971546,9,1,21209,0,167,0),(2878192,9,0,278,0,1,0),(3178470,49,0,37,1,37,1),(3324799,9,0,278,0,1,0),(3466497,29,0,3,0,11,1),(3482771,19,1,6490,0,1,0)],
  [(343088,34,1,6109,0,149,0),(381669,24,1,31,0,1,0),(592799,19,1,535,0,5,1),(906200,29,0,222,0,11,1),(1100829,54,0,8909,0,1,0),(1237196,9,0,179,0,1,0),(1357467,19,0,128,0,5,0),(1685633,24,1,151,0,1,0),(2567500,19,0,398,0,1,0),(2823527,9,1,2489,0,131,0),(3346250,24,0,11,0,1,1),(3455887,19,1,32,0,32,0)],
  [(36330,24,1,31,0,1,0),(47667,14,1,471,0,471,0),(59750,19,1,55,0,1,0),(159673,14,1,137,0,1,0),(396584,9,0,278,0,1,0),(710656,24,0,11,0,1,1),(761869,19,1,55,0,1,0),(765729,19,0,512,0,1,0),(965678,19,1,25,0,25,0),(1039410,4,0,167,0,1,0),(1463254,14,0,447,0,1,0),(1655609,19,0,64,0,5,1),(1926481,19,0,4768,0,1,0),(2003362,19,1,55,0,1,0),(2159230,44,0,639,0,1,1),(2254932,19,1,55,0,1,0),(2873138,19,1,25,0,25,0),(2953091,19,1,55,0,1,0)],
  [(313160,9,0,278,0,1,0),(511193,19,0,17270,0,1,0),(530009,9,1,5206,0,274,0),(974830,44,1,13275,0,1,0),(1015293,19,0,151,0,1,0),(1187738,19,1,1552,0,1552,0),(1431995,19,1,488,0,488,0),(1559857,59,0,16,0,3,1),(2114545,24,0,11,0,1,1),(2729192,9,0,314,0,1,0),(2772363,54,1,517,0,517,0),(2776974,19,1,25,0,25,0),(3077428,9,0,386,0,1,0),(3312509,19,1,25,0,25,0),(3561780,19,0,64,0,5,1)]
]
private def certChunk40 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(121884,14,0,447,0,1,0),(421765,19,1,25,0,25,0),(480471,19,0,256,0,1,1),(557245,19,1,125,0,5,0),(638615,19,0,256,0,1,1),(721053,34,1,163,0,1,0),(742502,14,0,181,0,1,0),(970499,14,1,131,0,131,0),(990513,24,0,11,0,1,1),(1050405,19,0,550,0,1,0),(1148751,19,0,64,0,5,1),(1275237,9,1,5206,0,274,0),(1995029,14,1,151,0,1,0),(2013750,19,0,4825,0,1,0),(2220881,19,0,835,0,1,0),(2550481,29,0,10758,0,1,0),(2590106,44,1,1395,0,1,0),(2986023,19,0,128,0,5,0),(3004313,14,1,151,0,1,0),(3006733,19,1,55,0,1,0),(3139920,19,1,125,0,5,0),(3174464,24,0,11,0,1,1),(3220549,29,0,186,1,186,1),(3268752,79,0,1,1,107,1),(3372522,4,0,131,0,1,0),(3379808,94,1,5,0,1,0)],
  [(451959,44,0,1891,0,1,0),(1105931,19,0,50264,0,1,1),(1163062,19,0,1888,0,5,1),(1339124,29,1,17301,0,73,0),(1569948,24,1,31,0,1,0),(1625643,4,0,163,0,1,0),(1826368,34,1,1177,0,11,0),(2544164,19,0,3685,0,1,0),(2616138,19,0,64,0,5,1),(2936628,9,0,179,0,1,0),(3247601,19,0,664,0,1,0),(3454560,24,0,11,0,1,1),(3501450,14,1,42387,0,597,0),(3559683,14,0,139,0,1,0)],
  [(327204,19,0,550,0,1,0),(656132,19,0,398,0,1,0),(799833,19,0,1432,0,5,1),(1434244,19,0,550,0,1,0),(1941067,19,1,488,0,488,0),(1977865,19,0,151505,0,1,0),(2059373,54,0,121,1,121,1),(2357770,19,0,128,0,5,0),(2513688,24,0,671,0,1,0),(2938624,19,1,125,0,5,0)],
  [(299714,19,0,1310,0,1,0),(377458,19,0,976,0,5,1),(927916,19,0,7552,0,1,1),(1057268,19,0,64,0,5,1),(1202825,19,1,25,0,25,0),(1250975,19,1,25,0,25,0),(1629039,19,1,55,0,1,0),(1761610,19,1,23875,0,5,0),(1942254,19,0,2864,0,5,0),(2221839,29,1,109,0,1,0),(2229276,14,0,573,0,1,0),(3491448,19,1,32,0,32,0),(3559023,4,0,191,0,1,0)],
  [(463808,19,1,25,0,25,0),(1040149,69,0,202,0,5,0),(1104723,14,1,4379,0,1,0),(1199656,14,0,167,0,1,0),(1207183,19,0,32,0,25,0),(1305201,89,1,1002,0,2,0),(1373247,14,0,139,0,1,0),(1834037,19,1,2768,0,2768,0),(2134315,19,0,64,0,5,1),(2301526,24,1,2263,0,1,0),(2822492,14,0,181,0,1,0),(3104915,19,0,256,0,1,1),(3113244,49,0,74,1,11026,1),(3199038,19,1,25,0,25,0),(3306593,19,0,1552,0,25,0),(3429502,14,0,489,0,1,0)],
  [(399767,74,0,41,0,3,1),(452797,19,0,968,0,1,0),(556841,4,0,139,0,1,0),(571683,29,0,158,1,158,1),(928366,19,0,128,0,5,0),(1112831,59,0,287152,0,1,0),(1296729,19,1,125,0,5,0),(1401811,19,1,55,0,1,0),(1799197,19,1,55,0,1,0),(1915027,19,1,55,0,1,0),(2192948,29,0,3,0,11,1),(2547511,29,0,894,0,1,1),(3139363,24,1,319,0,1,0),(3289711,24,1,319,0,1,0)],
  [(40709,29,0,219,1,219,1),(244197,19,1,110,0,1,0),(495152,49,1,107,0,107,0),(982011,19,1,110,0,1,0),(1096399,19,1,1888,0,32,0),(1112947,19,0,128,0,5,0),(1427994,19,1,535,0,5,0),(1564098,19,0,1177,0,1,0),(1666572,34,1,9779,0,11,0),(2221439,14,0,447,0,1,0),(2321300,19,1,250,0,5,0),(2344152,19,1,110,0,1,0),(2470952,14,1,471,0,471,0),(2721887,29,0,3,0,11,1),(2841182,29,0,3,0,11,1),(3234245,19,1,50,0,25,0),(3573350,19,0,664,0,1,0)],
  [(91547,19,1,50,0,25,0),(242742,19,1,7375,0,5,0),(340716,79,0,157,0,1,0),(343771,24,0,11,0,1,1),(382700,24,0,11,0,1,1),(599634,9,1,149,0,149,0),(841474,19,1,3245,0,1,0),(875294,14,0,181,0,1,0),(1622290,24,0,11,0,1,1),(2076813,24,0,131,0,1,1),(2203019,4,0,179,0,1,0),(2266041,44,0,2595,0,1,0),(2717794,29,1,242,0,11,1),(3149702,19,1,50,0,25,0),(3438533,24,0,11,0,1,1),(3519301,44,1,15,0,5,0),(3539368,19,1,64,0,32,0)],
  [(330562,44,0,303,0,5,0),(455359,9,0,278,0,1,0),(694982,4,0,191,0,1,0),(933725,24,0,131,0,1,1),(1025057,24,1,31,0,1,0),(1307947,59,0,8,0,1,1),(1772519,19,1,50,0,25,0),(1862910,19,0,835,0,1,0),(1970694,19,0,512,0,1,0),(2340354,19,1,250,0,5,0),(2720697,9,1,151,0,1,0),(2763829,19,0,550,0,1,0),(2770979,19,0,550,0,1,0),(2831983,9,1,382,0,382,0),(2995885,19,1,110,0,1,0),(3198404,19,1,250,0,5,0)],
  [(235939,29,0,66,0,1,1),(697202,29,0,66,0,1,1),(786461,19,1,110,0,1,0),(880638,29,0,66,0,1,1),(1333104,44,0,243,0,1,1),(2046390,19,0,550,0,1,0),(2154644,24,0,11,0,1,1),(2849514,24,0,11,0,1,1),(3108144,14,1,179,0,1,0),(3123090,19,1,50,0,25,0),(3134612,4,0,139,0,1,0),(3465919,24,1,139,0,1,1)],
  [(4057,54,1,103,0,103,0),(19003,44,1,15,0,5,0),(55781,19,0,664,0,1,0),(925656,19,0,32,0,25,0),(1080112,14,1,151,0,1,0),(1241150,29,0,186,1,186,1),(1922775,19,1,3245,0,1,0),(2544637,49,1,107,0,107,0),(2719077,94,1,5,0,1,0),(2883997,14,1,12283,0,173,0),(3336215,4,0,199,0,1,0)],
  [(25870,44,1,15,0,5,0),(368204,14,1,137,0,1,0),(1007786,39,0,16262,0,1,0),(1093098,29,1,1837,0,11,0),(1195283,39,1,455356,0,1,0),(1445480,24,0,11,0,1,1),(1572646,14,1,131,0,131,0),(1916431,19,0,11456,0,1,0),(2107801,19,0,835,0,1,0),(2166764,29,1,3751,0,11,0),(2229406,24,1,103,0,1,0),(2311133,19,1,110,0,1,0),(2473312,14,1,471,0,471,0),(2528543,14,0,447,0,1,0),(3133491,34,0,407,0,1,0)],
  [(10675,19,1,2675,0,1,0),(263088,14,1,42387,0,597,0),(305460,19,1,2675,0,1,0),(437599,19,0,128,0,5,0),(962511,19,1,1630,0,1,0),(1166773,19,0,835,0,1,0),(1776750,19,1,50,0,25,0),(2028207,19,0,664,0,1,0),(2284019,24,1,31,0,1,0),(2292205,19,1,50,0,25,0),(2599181,19,0,968,0,1,0)],
  [(748526,99,0,83,0,16,0),(866303,49,1,137,0,1,1),(894566,24,0,11,0,1,1),(973674,19,1,64,0,32,0),(1456435,24,0,11,0,1,1),(1514284,24,0,11,0,1,1),(1848724,74,0,31,0,3,1),(2251064,24,0,11,0,1,1),(2329018,9,0,179,0,1,0),(2477947,19,0,550,0,1,0),(2488983,24,0,11,0,1,1),(2495370,19,1,64,0,32,0),(2591624,24,0,1199,0,1,0),(2821461,29,1,341,0,1,0),(2898983,19,1,110,0,1,0),(3154390,9,1,167,0,167,0),(3380484,29,0,62,1,62,1)],
  [(147351,14,1,3973,0,1,0),(489588,59,1,13764,0,93,1),(646814,19,0,1310,0,1,0),(1376203,49,0,11618,1,11618,1),(1597931,14,0,489,0,1,0),(1606729,19,1,50,0,25,0),(1849094,19,0,550,0,1,0),(2004736,9,1,382,0,382,0),(2177554,4,0,163,0,1,0),(2230828,24,1,31,0,1,0),(2259125,29,1,13189,0,1,1),(2614881,14,1,5017,0,173,0),(3057675,19,1,3245,0,1,0),(3400086,24,1,583,0,1,0),(3422490,19,1,110,0,1,0)],
  [(350778,24,1,583,0,1,0),(382003,24,1,163,0,1,1),(450482,24,0,11,0,1,1),(733463,44,1,15,0,5,0),(998014,19,1,25,0,5,0),(1518258,9,0,278,0,1,0),(1834156,19,0,835,0,1,0),(2015758,29,0,1,0,111,1),(2666215,14,0,181,0,1,0),(3395108,19,1,64,0,32,1),(3398606,9,1,149,0,149,0),(3613692,19,0,128,0,5,0)],
  [(31957,19,1,220,0,1,0),(48940,29,0,222,1,222,1),(60538,19,1,64,0,32,1),(261610,19,1,64,0,32,1),(555038,24,0,131,0,1,1),(724361,19,1,125,0,1,0),(740985,59,1,10112,0,79,1),(1121363,19,1,1070,0,5,0),(1247037,29,0,222,1,222,1),(1498343,19,0,664,0,1,0),(1838420,54,0,1,0,89,1),(2076426,19,1,25,0,5,0),(2760694,19,0,151,0,1,0),(3141128,24,0,107,0,1,1),(3260933,24,1,583,0,1,0),(3363024,24,0,11,0,1,1),(3385398,4,0,167,0,1,0)],
  [(137016,29,0,3,0,11,1),(190399,29,0,3,0,11,1),(590436,14,1,597,0,597,0),(1225119,14,1,131,0,131,0),(1267292,19,1,125,0,1,0),(2013858,29,0,3,0,11,1),(2123303,39,1,5764,0,1,0),(2252646,29,0,3,0,11,1),(2271599,29,0,1507,0,1,0),(2377273,24,1,319,0,1,0),(2494555,24,1,319,0,1,0),(2751072,9,1,382,0,382,0),(2967412,19,1,25,0,5,0),(3231111,19,1,335,0,335,0),(3278412,19,0,550,0,1,0),(3479910,19,1,220,0,1,0),(3529420,29,1,186,0,186,0),(3610457,14,1,137,0,1,0)],
  [(1103236,44,1,15,0,5,0),(1155552,19,0,1310,0,1,0),(1307885,9,1,274,0,274,0),(1766379,19,1,25,0,5,0),(2033596,19,1,220,0,1,0),(2857352,29,1,222,0,222,0),(2945255,24,0,107,0,1,1),(3062272,19,1,220,0,1,0),(3359721,14,0,489,0,1,0),(3359809,19,1,125,0,1,0),(3603800,14,0,139,0,1,0)],
  [(116896,9,1,149,0,149,0),(353494,4,0,191,0,1,0),(478773,59,0,16,0,3,1),(512852,19,1,220,0,1,0),(670735,19,1,6490,0,1,0),(1046369,29,1,14278,0,11,1),(1226543,19,0,968,0,1,0),(1322176,4,0,167,0,1,0),(1410176,19,0,128,0,5,0),(1746753,4,0,151,0,1,0),(2079951,19,1,25,0,5,0),(2107957,29,0,1826,0,1,0),(2730909,14,1,193,0,1,0),(2739197,19,1,220,0,1,0),(2807810,29,0,11,1,11,1),(3027264,19,0,128,0,5,0),(3190955,59,0,321,0,2,1),(3545099,14,0,573,0,1,0)]
]
private def certChunk41 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(114570,24,0,11,0,1,1),(425415,19,1,1888,0,32,1),(486434,29,1,3441,0,1,0),(488488,24,1,103,0,1,0),(744822,19,1,25,0,5,0),(810697,19,1,25,0,5,0),(826476,19,1,220,0,1,0),(1389776,29,0,579,0,1,0),(1886118,9,0,197,0,1,0),(2271527,19,0,113125,0,1,0),(2311496,14,0,167,0,1,0),(2405524,24,1,103,0,1,0),(2440023,29,0,219,0,2,1),(2712858,24,1,79,0,1,0),(3255862,19,1,25,0,5,0),(3334215,4,0,167,0,1,0)],
  [(81133,9,1,131,0,131,0),(173452,24,1,79,0,1,0),(314594,19,1,220,0,1,0),(933664,59,0,24,1,744,1),(951231,59,1,16,0,8,0),(954805,19,1,220,0,1,0),(1037993,19,1,25,0,5,0),(1108100,74,0,3,0,19,1),(2019594,19,1,220,0,1,0),(2153498,19,0,4384,0,5,0),(2392483,19,0,550,0,1,0),(2458646,14,0,167,0,1,0),(2588097,59,0,471,0,1,0),(2681882,19,0,151,0,1,0)],
  [(125026,24,0,11,0,1,1),(400297,19,1,64,0,32,1),(441527,29,0,579,0,1,0),(474659,19,0,1310,0,1,0),(1489034,19,0,550,0,1,0),(1739405,19,1,220,0,1,0),(2112407,24,0,11,0,1,1),(2786542,19,0,1192,0,5,0),(2987394,19,0,1192,0,5,0),(3119046,74,1,57,0,3,0),(3382478,24,1,583,0,1,0)],
  [(74161,14,0,573,0,1,0),(94545,14,1,137,0,1,0),(282086,19,0,835,0,1,0),(375149,29,1,341,0,11,0),(593679,9,1,151,0,1,0),(621758,14,0,573,0,1,0),(914960,14,1,131,0,131,0),(946203,29,1,22,0,11,0),(1599006,24,0,11,0,1,1),(1730199,24,1,31,0,1,0),(2204928,4,0,163,0,1,0),(2683681,19,1,64,0,32,1),(3004732,19,1,5350,0,1,0),(3189331,24,0,11,0,1,1),(3430905,19,0,128,0,5,0),(3492552,19,1,25,0,5,0)],
  [(164953,4,0,151,0,1,0),(326907,39,0,3392,0,1,0),(589508,19,1,250,0,5,0),(846362,34,1,1043,0,149,0),(945821,19,1,110,0,1,0),(1474523,4,0,179,0,1,0),(1697331,74,1,123,0,1,0),(2144673,19,1,50,0,25,0),(2174588,19,1,50,0,25,0),(2515278,19,1,2675,0,1,0),(2861488,19,1,50,0,25,0),(2922960,19,1,1570,0,785,0),(3146666,19,1,596,0,298,0),(3297976,24,1,273691,0,1,0),(3306090,19,1,1390,0,5,0),(3416405,29,1,22,0,11,0),(3444505,4,0,163,0,1,0),(3572261,24,0,1199,0,1,0)],
  [(120716,44,1,15,0,5,0),(268097,19,1,535,0,5,0),(331674,19,1,50,0,25,0),(500727,59,1,489,0,1,0),(710291,29,1,22,0,1,0),(806139,19,0,550,0,1,0),(839277,29,1,22,0,1,0),(1640184,14,1,151,0,1,0),(1983425,19,1,110,0,1,0),(2056963,44,1,755,0,1,0),(2123205,89,0,453,0,1,1),(2429679,19,1,50,0,25,0),(2439967,44,1,15,0,5,0),(2573438,29,1,22,0,1,0),(2962546,19,1,110,0,1,0),(3560516,29,0,62,1,62,1),(3581779,9,1,274,0,274,0)],
  [(23036,19,1,50,0,25,0),(94726,19,1,50,0,25,0),(150598,14,0,447,0,1,0),(263470,39,0,115868,0,1,0),(472601,9,1,149,0,149,0),(525577,9,0,179,0,1,0),(731513,79,1,88,0,22,0),(1022293,44,1,15,0,5,0),(1023445,4,0,151,0,1,0),(1165612,34,1,8393,0,763,0),(1231723,54,0,979,0,47,0),(1297878,19,1,110,0,1,0),(1489565,14,1,5597,0,1,0),(1660844,44,1,2895,0,1,0),(1999567,89,1,438,0,73,0),(2304422,19,0,1310,0,1,0),(2887135,84,0,27047,0,1,0),(3142320,44,1,1515,0,1,0),(3202176,19,0,550,0,1,0),(3348981,19,1,250,0,5,0),(3604929,89,1,3551,0,1,0)],
  [(1449065,19,1,110,0,1,0),(1710233,29,0,3,0,11,1),(1778403,4,0,163,0,1,0),(2639583,34,0,22673,0,73,0),(2820892,19,1,50,0,25,0)],
  [(22090,79,0,1,0,32,1),(165684,19,1,50,0,25,0),(876039,19,1,50,0,25,0),(971486,44,0,131,0,1,0),(981609,19,0,151,0,1,0),(1006207,9,1,274,0,274,0),(1438914,19,1,50,0,25,0),(1717264,19,1,50,0,25,0),(1802967,19,0,3685,0,1,0),(1841850,34,1,3157,0,287,0),(2265443,29,0,471,0,1,1),(2286274,19,0,550,0,1,0),(2766711,94,0,14935,0,11,0),(3566322,19,1,110,0,1,0),(3583018,29,1,222,0,222,0),(3609233,19,1,110,0,1,0)],
  [(1032884,79,0,656,0,1,1),(1520279,19,1,596,0,298,0),(1765304,14,1,173,0,173,0),(1887866,19,1,250,0,5,0),(1918102,54,1,4307,0,59,1),(2303031,19,1,50,0,25,0),(2398511,19,1,50,0,25,0),(3019884,74,0,1,1,89,1),(3146395,44,1,447,0,1,0),(3246542,29,0,5973,0,1,0)],
  [(621146,74,0,1,0,47,1),(806487,19,1,50,0,25,0),(856171,19,0,166,0,5,0),(1419206,44,1,15,0,5,0),(2166746,19,1,110,0,1,0),(2727125,29,0,66,0,1,1),(2732413,14,1,471,0,471,0),(3484483,69,0,965,0,1,0),(3503186,19,1,965,0,1,0),(3542445,29,0,66,0,1,1)],
  [(349122,14,1,597,0,597,0),(405714,19,1,50,0,25,0),(557687,54,1,131,0,131,0),(879756,69,1,250,0,250,0),(914260,34,1,24367,0,3481,0),(1975730,29,0,579,0,1,0),(2090321,29,1,137,0,1,0),(2665532,44,1,15,0,5,0),(2841199,14,1,597,0,597,0),(2996788,19,1,110,0,1,0),(3590618,44,0,183,0,1,1)],
  [(42857,4,0,139,0,1,0),(183316,74,0,67,0,1,1),(238269,49,0,11234,0,1,1),(410942,9,1,14279,0,131,0),(472776,34,0,275807,0,1,0),(763041,34,1,163,0,1,0),(921067,24,0,191,0,1,0),(1396588,19,1,110,0,1,0),(1411724,19,1,110,0,1,0),(1483104,9,1,151,0,1,0),(1565895,19,1,50,0,25,0),(1900204,24,1,1243,0,1,0),(2723821,9,0,179,0,1,0),(2847467,64,0,13,0,43,1),(3000834,19,0,835,0,1,0),(3025086,14,0,447,0,1,0),(3394497,44,1,2895,0,1,1),(3496409,4,0,151,0,1,0)],
  [(225644,74,0,2071,0,1,0),(238376,19,0,835,0,1,0),(331816,14,1,151,0,1,0),(729421,9,1,151,0,1,0),(1285823,14,0,573,0,1,0),(1381312,4,0,131,0,1,0),(1666479,19,1,695,0,1,0),(2098127,44,1,75,0,1,0),(2226090,14,1,471,0,471,0),(2328808,29,1,222,0,111,0),(2998675,29,0,186,1,186,1),(3073377,19,1,1070,0,5,0),(3330491,19,1,25,0,5,0),(3580734,69,1,1435,0,1,0)],
  [(332652,19,1,125,0,1,0),(1302732,19,1,25,0,5,0),(1380612,4,0,167,0,1,0),(1777903,59,0,1,1,148,1),(1890714,14,0,139,0,1,0),(2002234,19,1,220,0,1,0),(2260198,4,0,191,0,1,0),(2532118,59,1,20274,0,1,0),(2716904,19,1,220,0,1,0)],
  [(295311,19,1,6490,0,1,0),(451313,14,1,173,0,173,0),(592699,29,0,73,1,73,1),(1270228,34,0,129437,0,1,0),(1598677,9,1,274,0,274,0),(1833715,19,1,25,0,5,0),(2245590,19,1,25,0,5,0)],
  [(16631,19,1,25,0,5,0),(308073,29,1,22,0,1,0),(579666,19,1,25,0,5,0),(841675,9,0,278,0,1,0),(1284185,19,1,220,0,1,0),(2189651,19,0,166,0,5,0),(2441991,19,1,25,0,5,0)],
  [(869049,44,1,3375,0,1,0),(1873086,94,1,25,0,25,0),(2538423,19,1,125,0,1,0),(3532305,19,1,220,0,1,0)],
  [(122878,44,1,257655,0,1,1),(487861,34,1,3937,0,1,0),(561690,14,0,167,0,1,0),(837894,19,1,25,0,5,0),(1630771,19,1,3260,0,1,0),(2170265,29,1,197,0,1,1),(2565354,19,1,125,0,1,0),(2818667,29,0,3,0,11,1),(2989505,49,0,1517,0,2,0)],
  [(347049,54,0,59,1,59,1),(399891,19,1,25,0,5,0),(1225976,19,1,25,0,5,0),(1251237,19,1,220,0,1,0),(1848932,29,1,274,0,1,0),(2518773,9,1,149,0,149,0),(2561415,34,1,10619,0,259,0),(2581080,34,1,1331,0,121,0),(2977583,29,0,222,0,11,1),(3018795,29,0,471,0,1,1),(3617710,44,1,915,0,1,0)]
]
private def certChunk42 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(323444,19,1,25,0,5,0),(565527,29,1,249,0,1,0),(854615,44,1,75,0,1,0),(1564338,9,0,314,0,1,0),(1707392,19,1,220,0,1,0),(1734793,4,0,139,0,1,0),(1978772,4,0,163,0,1,0),(2202193,89,1,1174,0,2,0),(2848654,9,1,151,0,1,0),(2870915,4,0,199,0,1,0),(3024663,44,0,12099,0,1,0)],
  [(123855,9,0,197,0,1,0),(246749,19,1,10670,0,1,0),(718454,19,1,785,0,5,0),(1220744,19,1,220,0,1,0),(1484519,29,0,66,0,1,1),(1782734,19,1,220,0,1,0),(1871972,24,1,163,0,1,0),(2612926,19,0,835,0,1,0),(2848072,19,0,398,0,1,0),(2900582,29,0,66,0,1,1),(3322091,29,0,66,0,1,1),(3333886,19,0,394,0,5,0)],
  [(366634,19,1,55,0,1,0),(467628,29,1,139,0,1,1),(699955,49,1,24287,0,1,0),(719930,14,0,139,0,1,0),(869762,19,1,625,0,1,0),(990630,44,1,104095,0,1,0),(1552473,29,0,1826,0,1,0),(1692320,54,0,1331,0,1,1),(1833891,19,1,55,0,1,0),(2135407,19,1,25,0,25,0),(2879964,9,1,6574,0,346,0),(3221518,54,0,121,1,121,1),(3282894,19,0,151,0,1,0)],
  [(2316,29,1,22,0,1,0),(145907,9,0,278,0,1,0),(496656,4,0,139,0,1,0),(539056,69,1,1435,0,1,0),(642656,54,1,8131,0,8131,1),(690531,19,0,151,0,1,0),(784930,9,1,2831,0,149,0),(1524141,44,0,835,0,1,0),(2077766,44,1,200979,0,1,0),(2195515,44,0,46287,0,1,0),(2301445,19,1,785,0,785,0),(2387553,19,1,25,0,25,0),(2757197,54,1,61,0,1,0),(2878247,44,1,15,0,5,0),(2961146,89,1,1269,0,27,0),(3312791,44,1,15,0,5,0)],
  [(226539,4,0,179,0,1,0),(286071,24,0,167,0,1,0),(350895,9,1,47291,0,131,0),(605433,44,1,1395,0,1,0),(959580,4,0,151,0,1,0),(1522676,29,1,1441,0,1441,1),(1705918,54,0,1727,0,1,0),(1726938,44,1,999,0,1,0),(1816437,44,0,835,0,1,0),(2339407,44,1,15,0,5,0),(3396936,44,1,3375,0,1,0),(3406022,44,1,15,0,5,0),(3603400,19,1,25,0,25,0)],
  [(610213,39,1,2332,0,1,0),(1197182,34,0,5677,0,1,0),(1756195,24,0,167,0,1,0),(2078073,64,1,4667,0,1,0),(2800752,19,1,55,0,1,0),(3136948,4,0,163,0,1,0),(3457341,19,1,125,0,5,0),(3607590,79,0,584,0,1,1)],
  [(251944,74,0,411,0,1,1),(823887,29,1,166,0,2,0),(838283,19,1,625,0,1,0),(1050726,24,1,1891,0,1,0),(1148033,4,0,163,0,1,0),(1404531,14,1,131,0,131,0),(1583831,29,1,20294,0,1,1),(1772408,19,0,6250,0,1,0),(1806340,19,1,55,0,1,0),(2344243,19,1,25,0,25,0),(2713321,44,1,603,0,1,0),(3070153,19,1,25,0,25,0)],
  [(164250,19,1,25,0,25,0),(204395,19,1,625,0,1,0),(481691,14,1,137,0,1,0),(642436,19,1,55,0,1,0),(661269,14,1,151,0,1,0),(825993,19,1,55,0,1,0),(1021609,64,1,179,0,1,1),(1043238,29,0,11,1,11,1),(1287281,54,0,103,1,103,1),(1602057,59,1,316,0,316,0),(1607719,19,0,398,0,1,0),(2157409,19,1,716,0,716,0),(2471668,14,1,471,0,471,0),(2987741,29,0,11,1,11,1),(3171127,19,1,55,0,1,0),(3377081,64,1,403,0,1,0),(3459613,19,0,398,0,1,0),(3637011,4,0,167,0,1,0)],
  [(321242,29,1,186,0,62,0),(408546,19,0,550,0,1,0),(734900,29,0,66,0,1,1),(755078,24,1,163,0,1,0),(1039366,14,1,137,0,1,0),(1428621,19,1,25,0,25,0),(1722605,44,0,131,0,1,0),(1793130,79,0,157,0,1,0),(1838908,29,0,219,0,2,1),(2329958,34,1,3157,0,287,0),(2704431,19,1,25,0,25,0),(3073450,19,1,55,0,1,0),(3158423,29,0,298,0,1,1),(3217141,4,0,179,0,1,0),(3413092,19,0,596,0,5,1),(3529615,14,1,137,0,1,0)],
  [(647149,9,1,2869,0,1,0),(728462,19,0,550,0,1,0),(984222,19,1,25,0,25,0),(2005821,4,0,199,0,1,0),(2235967,19,0,8150,0,1,0),(2606369,44,1,15,0,5,0),(2795654,14,1,137,0,1,0),(3469806,69,0,137,0,1,0)],
  [(40297,34,1,197,0,1,0),(144484,44,1,75,0,1,0),(332287,44,1,15,0,5,0),(623734,19,1,55,0,1,0),(789692,39,0,584,0,1,0),(865501,34,0,6391,0,1,0),(934817,4,0,131,0,1,0),(1658142,4,0,151,0,1,0),(2175331,69,1,710,0,710,0),(2451427,54,1,151,0,1,1),(2501506,29,0,1507,0,1,0),(3083010,19,0,1310,0,1,0),(3322000,59,1,1308,0,436,0)],
  [(110036,14,0,573,0,1,0),(572250,44,0,835,0,1,0),(1328770,29,1,6882,0,6882,1),(1441839,44,1,603,0,1,0),(1503671,19,1,50,0,25,0),(1812239,29,1,22,0,11,0),(1898809,29,0,1826,0,1,0),(2365191,19,1,50,0,25,0),(2415531,19,1,50,0,25,0),(2987517,19,1,110,0,1,0),(3086474,24,1,163,0,1,0),(3415692,19,1,110,0,1,0),(3430259,79,0,1,0,11,1),(3449231,19,0,550,0,1,0),(3601312,29,0,10758,0,1,0)],
  [(66681,34,0,407,0,1,0),(215699,74,1,31,0,31,0),(369915,29,1,22,0,1,0),(564076,29,1,22,0,1,0),(600461,79,0,16984,0,1,0),(684562,19,1,250,0,5,0),(744339,39,0,3938,0,1,0),(809398,29,1,22,0,1,0),(1091930,29,1,1182,0,1,0),(1239843,79,0,157,0,1,0),(1373745,44,1,695,0,1,1),(1535412,4,0,163,0,1,0),(1586573,39,0,56744,0,1,0),(1960768,19,0,54605,0,1,0),(1987190,29,1,22,0,1,0),(2128554,39,0,584,0,1,0),(2217908,34,1,163,0,1,0),(2407164,19,1,110,0,1,0),(2733984,9,1,274,0,274,0),(2801545,34,0,11627,0,1,0),(2945008,69,0,1582,0,5,0),(3092030,29,1,22,0,1,0),(3148471,29,1,22,0,1,0),(3334874,69,0,26425,0,2,0),(3564744,14,1,597,0,597,0)],
  [(144976,9,1,346,0,346,0),(218446,39,0,584,0,1,0),(310250,19,0,394,0,5,0),(446924,9,1,17161,0,1,0),(622937,19,0,184679,0,1,0),(814744,19,0,550,0,1,0),(1163626,64,0,191,0,1,0),(1255360,19,1,110,0,1,0),(1337753,79,1,2816,0,1,0),(1355813,9,0,197,0,1,0),(1644252,9,1,149,0,149,0),(2101544,19,0,166,0,5,0),(2377590,54,0,1529,0,1,1),(2523516,19,0,166,0,5,0),(2563384,19,1,50,0,25,0),(2589936,29,1,573,0,191,0),(3018575,79,0,724,0,1,1),(3257784,19,0,1310,0,1,0),(3572744,19,1,50,0,25,0),(3585045,34,1,41251,0,71,0)],
  [(433256,19,1,110,0,1,0),(721347,34,1,1099,0,157,0),(1031370,19,0,550,0,1,0),(1621251,9,1,274,0,274,0),(2184092,59,0,158,1,316,1),(2659973,44,1,15,0,5,0),(3007526,29,0,3,0,11,1),(3640029,34,1,583,0,53,0)],
  [(873976,44,1,591,0,1,0),(1249015,19,1,110,0,1,0),(1822236,19,1,110,0,1,0),(2569960,24,0,167,0,1,0),(2629279,69,1,29225,0,1169,0),(2898113,19,1,110,0,1,0),(3295874,4,0,139,0,1,0),(3548124,59,0,1002,0,1,0),(3550653,9,0,314,0,1,0)],
  [(460632,79,0,1,0,22,1),(742426,39,1,4399,0,1,0),(1003930,19,1,110,0,1,0),(1263822,29,0,11,1,11,1),(1306563,34,0,80759,0,59,0),(1702847,19,1,965,0,1,0),(2155551,39,0,584,0,1,0),(2199545,34,1,1099,0,157,0),(2314878,74,0,47,0,3,1),(2738663,14,0,573,0,1,0),(2834275,14,1,179,0,1,0),(3048000,29,0,11,1,11,1),(3063702,19,1,110,0,1,0),(3187626,9,0,179,0,1,0),(3195103,19,0,123670,0,1,0),(3315589,19,1,50,0,25,0),(3557151,19,1,110,0,1,0)],
  [(565564,4,0,139,0,1,0),(1001475,19,1,1475,0,25,0),(1346933,14,1,471,0,471,0),(2158906,4,0,151,0,1,0),(2331235,19,0,4825,0,1,0),(2517451,29,0,66,0,1,1),(2600226,19,1,535,0,5,0),(2735460,19,1,50,0,25,0),(3097533,74,0,1,0,123,1),(3249930,14,1,471,0,471,0),(3406409,34,1,1369,0,37,0),(3485753,19,0,9955,0,1,0),(3623795,19,1,50,0,25,0),(3640815,19,1,250,0,5,0)],
  [(39916,19,1,50,0,25,0),(157980,59,1,5673,0,93,0),(375736,19,1,50,0,25,0),(651495,24,1,163,0,1,0),(1339018,14,1,471,0,471,0),(1359663,14,0,447,0,1,0),(1652321,19,1,1250,0,1,0),(2254062,4,0,151,0,1,0),(2283459,4,0,131,0,1,0),(2315978,9,1,167,0,167,0),(2499084,14,1,173,0,173,0),(2613894,19,0,166,0,5,0),(2823984,74,0,961,0,1,0),(3051751,14,1,151,0,1,0),(3207481,19,1,50,0,25,0),(3256121,19,1,250,0,5,0),(3404686,19,0,550,0,1,0)],
  [(1115705,14,1,137,0,1,0),(1186111,94,0,19,0,5,1),(1597887,19,1,50,0,25,0),(1667669,9,0,179,0,1,0),(1852698,69,1,730,0,10,0),(1887366,9,1,274,0,274,0),(1992630,19,1,110,0,1,0),(2449221,29,0,906,0,109,0),(2943028,44,1,3121875,0,1,0),(3224298,9,1,346,0,346,0),(3391905,44,1,295,0,1,0),(3438495,4,0,131,0,1,0),(3449358,14,1,193,0,1,0)]
]
private def certChunk43 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(100255,9,0,386,0,1,0),(290369,4,0,131,0,1,0),(465422,64,1,1963,0,1,0),(568239,14,0,489,0,1,0),(887458,19,1,25,0,5,0),(2000570,44,1,1395,0,1,0),(2071269,4,0,151,0,1,0),(2443556,9,0,197,0,1,0),(2616782,4,0,139,0,1,0),(2652493,19,1,125,0,1,0),(2904910,29,1,22,0,11,0),(3227941,19,1,220,0,1,0),(3416440,69,0,1582,0,5,0),(3446182,14,1,193,0,1,0),(3557885,29,1,382,0,2,0),(3606685,19,0,166,0,5,0),(3610775,29,0,398,0,1,1)],
  [(567862,19,1,220,0,1,0),(1018656,69,1,250,0,250,0),(1252417,69,1,5285,0,35,0),(1428530,19,1,3260,0,1,0),(1572669,19,1,25,0,5,0),(1896630,74,1,141,0,3,0),(2123240,14,1,193,0,1,0),(2199766,34,1,8897,0,217,0),(2537589,14,0,167,0,1,0),(2559250,19,1,596,0,298,1),(2960569,19,1,25,0,5,0),(2985947,54,1,517,0,517,1)],
  [(88148,74,1,4503,0,19,0),(513461,19,1,25,0,5,0),(547540,19,1,220,0,1,0),(922234,29,1,158,0,2,0),(1212922,34,0,917,0,1,0),(1384022,14,1,3799,0,131,0),(1531658,24,0,1727,0,1,0),(1585818,54,1,21901,0,21901,0),(2210127,74,0,1,1,57,1),(2453487,74,0,3,0,1501,1),(3586223,44,1,915,0,1,0)],
  [(63334,19,1,220,0,1,0),(221685,29,0,3,0,11,1),(377449,69,1,250,0,250,0),(415269,19,0,151,0,1,0),(826523,29,1,186,0,186,0),(1584098,64,0,1,0,79,1),(2202810,9,0,386,0,1,0),(2397045,29,0,111,0,1,1),(2662899,29,0,219,1,219,1),(2834449,24,0,4031,0,1,0),(3478668,54,1,61,0,1,0)],
  [(97509,19,1,25,0,5,0),(395083,9,1,274,0,274,0),(493630,19,1,1070,0,5,0),(554819,19,1,112225,0,1,0),(1066913,9,0,278,0,1,0),(1202570,19,1,10670,0,1,0),(1386654,19,1,25,0,5,0),(1438039,19,1,125,0,1,0),(1477565,74,1,339,0,113,0),(2839580,9,0,278,0,1,0),(2930263,19,1,220,0,1,0),(3136546,19,1,220,0,1,0),(3622683,74,0,3401,0,3,0)],
  [(151760,14,0,181,0,1,0),(186583,19,0,835,0,1,0),(285729,74,1,1767,0,1,0),(372374,9,1,274,0,274,0),(432434,9,0,386,0,1,0),(2092328,19,1,35845,0,1,0),(2104755,74,0,3,1,57,1),(2235640,49,1,37742,0,334,0),(2975713,24,1,1243,0,1,0),(2999198,74,1,19,0,19,0),(3157484,74,1,19,0,19,0)],
  [(52914,14,0,447,0,1,0),(86937,14,0,181,0,1,0),(147713,34,1,1099,0,157,0),(190996,64,0,1,1,403,1),(199338,14,0,181,0,1,0),(411834,39,1,1903,0,1,0),(672745,39,0,1208,0,1,0),(675205,29,0,16761,0,1,0),(832890,19,1,1070,0,5,0),(1428784,29,1,222,0,1,0),(1751370,49,0,11269,0,1,0),(2607252,19,1,25,0,5,0),(2795411,49,0,1517,0,2,0),(2968442,4,0,131,0,1,0),(3085430,19,1,785,0,5,0),(3345763,74,0,19,1,1083,1),(3480281,24,1,139,0,1,0)],
  [(437,59,1,109,0,109,0),(48009,44,1,75,0,1,0),(134747,14,0,573,0,1,0),(496139,19,1,596,0,298,1),(1043939,74,0,3,0,19,1),(1938382,19,1,695,0,1,0),(1942804,29,1,137,0,1,0),(2294695,19,1,220,0,1,0),(2902047,44,1,15,0,5,0),(3054232,44,1,999,0,1,0),(3117391,14,1,131,0,131,0),(3396312,19,1,220,0,1,0)],
  [(113807,34,1,1337,0,191,0),(207934,59,0,3,1,1158,1),(299896,19,1,3260,0,1,0),(320794,74,0,1,1,57,1),(335214,19,1,220,0,1,0),(490874,74,1,589,0,1,0),(633524,84,0,17051,0,1,0),(1051020,19,1,125,0,1,0),(1138165,19,1,25,0,5,0),(1951359,29,0,134994,0,1,0),(1972952,79,1,11,0,11,0),(2047463,19,1,220,0,1,0),(2122327,44,1,15,0,5,0),(2222990,19,0,550,0,1,0),(2483663,4,0,199,0,1,0),(2692099,44,1,755,0,1,0),(2866727,74,0,1,1,57,1),(3017960,9,1,151,0,1,0)],
  [(125743,19,0,151,0,1,0),(803719,79,0,116,0,11,1),(1385650,19,1,25,0,25,0),(2117885,19,1,25,0,25,0),(2337147,44,1,15,0,5,0),(2509341,39,0,1208,0,1,0),(2592605,19,1,125,0,5,0),(2785449,29,0,5973,0,1,0),(2893015,14,0,471,0,131,0),(3061124,54,0,121,1,121,1),(3181419,44,1,15,0,5,0),(3295065,19,1,25,0,25,0)],
  [(47406,19,0,788,0,1,1),(336081,19,0,412,0,25,0),(437517,29,1,22,0,1,0),(521524,29,1,22,0,1,0),(743387,29,1,109,0,1,0),(1004201,19,1,25,0,25,0),(1311965,44,1,27135,0,1,0),(1803420,4,0,199,0,1,0),(2081473,29,0,17427,0,2,0),(2146408,29,0,1,0,111,1),(2351303,69,0,7175,0,1,0),(2439435,29,1,73,0,73,0),(3259531,19,1,25,0,25,0),(3334953,44,1,15,0,5,0)],
  [(178638,19,1,25,0,25,0),(394607,4,0,983,0,1,0),(498743,19,0,550,0,1,0),(1506177,59,0,764,0,3,0),(2069599,69,1,1435,0,1,0),(2121378,19,1,125,0,5,0),(2373468,19,1,25,0,25,0),(2803070,69,1,3650,0,2,0),(2923837,44,0,31415,0,1,0),(3291765,34,1,163,0,1,0),(3510362,64,1,179,0,1,1),(3585569,29,1,121,0,11,0)],
  [(155901,29,0,894,0,1,1),(359162,29,0,3,0,11,1),(483283,29,1,186,0,186,0),(689585,19,1,55,0,1,0),(1546959,19,1,23875,0,5,0),(1787989,19,1,25,0,25,0),(2058490,59,0,471,0,1,0),(2099626,29,0,3,0,11,1),(2237489,19,1,25,0,25,0),(2260160,29,1,2662,0,1,1),(2386685,44,1,3375,0,1,0),(2400997,74,0,1,1,79,1),(2732957,79,0,328,0,1,1),(3116494,19,1,25,0,25,0)],
  [(16384,19,1,55,0,1,0),(161299,9,0,386,0,1,0),(176184,9,1,2869,0,1,0),(342587,14,1,179,0,1,0),(436035,4,0,179,0,1,0),(605253,19,1,32332,0,32332,0),(767067,9,1,5206,0,274,0),(784106,19,1,25,0,25,0),(1103623,14,0,139,0,1,0),(1118463,19,1,55,0,1,0),(1367605,79,1,44,0,1,0),(1408025,19,0,332,0,1,1),(1539190,89,0,1,0,54,1),(1660860,44,1,15,0,5,0),(1876836,19,0,550,0,1,0),(2272413,39,0,3392,0,1,0),(2428453,19,0,3685,0,1,0),(2569600,64,0,559,0,1,1),(2631117,19,1,55,0,1,0),(2765945,69,1,1090,0,1,0),(2787433,69,0,965,0,1,0),(2895238,19,1,55,0,1,0),(3431433,19,1,55,0,1,0),(3639204,14,1,131,0,131,0)],
  [(15057,34,1,803,0,11,0),(194112,29,0,11,1,11,1),(423213,19,1,125,0,5,0),(643608,9,1,2831,0,149,0),(915671,44,0,243,0,1,1),(1497986,29,0,11,1,11,1),(2040506,29,0,11,1,11,1),(2296586,9,1,7258,0,382,0),(2830647,29,0,11,1,11,1),(2846514,19,1,55,0,1,0),(3256562,54,0,179,0,1,1)],
  [(6714,19,1,25,0,25,0),(31953,9,1,2489,0,131,0),(149603,19,1,55,0,1,0),(400681,44,1,183,0,1,0),(877677,29,0,66,0,1,1),(1224315,9,1,2489,0,131,0),(1239049,14,1,131,0,131,0),(1295738,29,1,222,0,1,0),(1675557,79,1,1952,0,1,0),(2750630,19,1,55,0,1,0),(2859375,54,0,11,0,61,1),(3471568,34,0,407,0,1,0),(3638523,29,0,66,0,1,1)],
  [(183904,19,1,55,0,1,0),(261592,19,1,22445,0,335,1),(683651,14,0,573,0,1,0),(742153,39,0,3392,0,1,0),(757692,69,0,1582,0,5,0),(1181515,19,0,332,0,1,1),(1802549,29,0,1826,0,1,0),(2572238,24,0,1991,0,1,0),(2714993,19,1,55,0,1,0),(3004497,4,0,191,0,1,0),(3479133,4,0,151,0,1,0)],
  [(28553,44,0,2943,0,5,0),(528144,9,1,2869,0,1,0),(535814,19,0,835,0,1,0),(665717,54,0,1,0,737,1),(1419873,9,0,197,0,1,0),(1509419,64,1,23491,0,1,0),(1510279,24,1,979,0,1,0),(1591000,59,0,2,0,111,1),(1931164,64,0,13,0,43,1),(1990977,54,1,67,0,67,0),(2375383,39,1,772,0,1,0),(2403314,24,0,55583,0,1,0),(2544354,39,1,2332,0,1,0),(2772481,19,1,125,0,5,0),(2983353,39,1,2332,0,1,0)],
  [(31900,19,1,55,0,1,0),(97977,19,1,55,0,1,0),(142110,19,1,32,0,32,0),(318658,14,1,137,0,1,0),(486572,44,1,15,0,5,0),(910347,9,1,2489,0,131,0),(1072357,19,1,55,0,1,0),(1222398,19,1,32,0,32,0),(1505381,44,1,999,0,1,0),(1554442,19,0,64,0,5,1),(1614888,19,1,55,0,1,0),(1952751,44,1,15,0,5,0),(2310460,34,0,193,0,11,0),(2390354,19,0,6592,0,1,0),(2422485,19,1,488,0,488,0),(2558512,19,1,55,0,1,0),(2667833,24,0,11,0,1,1),(2907301,59,1,96,0,1,0),(3068335,19,1,785,0,785,0),(3146021,39,0,41612,0,1,0)],
  [(202559,24,1,103,0,1,0),(1148108,19,1,32,0,32,0),(1170332,19,1,32,0,32,0),(1526317,9,0,346,0,167,0),(1623224,19,0,256,0,1,1),(1707905,9,1,2869,0,1,0),(2246579,54,1,61,0,1,0),(2383984,9,1,2489,0,131,0),(2434075,19,1,55,0,1,0),(2859830,19,1,55,0,1,0),(3019934,24,1,31,0,1,0),(3399730,14,1,173,0,173,0)]
]
private def certChunk44 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(690284,9,1,2831,0,149,0),(976578,19,1,55,0,1,0),(1196192,9,1,2869,0,1,0),(2054237,19,0,550,0,1,0),(2308516,24,0,11,0,1,1),(2392353,19,0,976,0,5,1),(2607826,24,1,583,0,1,0),(2720120,44,1,15,0,5,0),(3405972,19,0,550,0,1,0),(3451424,19,1,55,0,1,0),(3570179,19,0,256,0,1,1),(3581043,19,0,128,0,5,0),(3639754,49,1,358,0,179,0)],
  [(217130,19,1,55,0,1,0),(322796,19,1,55,0,1,0),(337229,74,0,31,0,3,1),(550540,19,1,55,0,1,0),(617991,9,1,2489,0,131,0),(674736,19,0,976,0,5,1),(704858,9,0,278,0,1,0),(788979,9,1,6574,0,346,0),(806596,44,1,15,0,5,0),(904356,94,1,121,0,1,0),(1008591,19,1,55,0,1,0),(1258008,19,0,944,0,25,0),(1560042,19,1,32,0,32,0),(1875445,44,1,2235,0,1,0),(1939730,19,0,968,0,1,0),(1954537,24,1,79,0,1,0),(2064432,29,1,3938,0,1,1),(2259795,44,1,15,0,5,0),(2593141,4,0,151,0,1,0),(2706673,19,1,25,0,25,0),(2873543,19,1,25,0,25,0),(2916233,19,0,550,0,1,0),(3009457,24,1,31,0,1,0),(3187441,4,0,199,0,1,0)],
  [(136861,19,1,32,0,32,0),(197908,14,1,597,0,597,0),(371211,59,0,8,0,489,1),(757926,19,1,55,0,1,0),(873482,9,1,2831,0,149,0),(948235,19,0,2864,0,5,0),(948400,19,0,824,0,5,1),(1810657,9,0,314,0,1,0),(2335739,19,1,25,0,25,0),(2539937,19,0,398,0,1,0),(2578558,19,1,55,0,1,0),(3427335,59,0,1,0,8,1)],
  [(563146,29,1,22,0,11,0),(631368,29,1,1298,0,11,0),(725492,9,0,278,0,1,0),(750248,29,0,166,0,1,1),(1094606,59,1,372,0,93,0),(1227123,49,1,137,0,1,0),(1396323,54,0,1133,0,1,0),(1524506,59,1,174858,0,1,0),(1768221,19,1,32,0,32,0),(1892919,19,1,55,0,1,0),(1993777,19,0,256,0,1,1),(2161413,19,1,32,0,32,0),(2881600,19,1,488,0,488,0),(3071403,74,1,2501,0,1,1),(3079291,19,0,968,0,1,0),(3268591,39,1,2332,0,1,0),(3492922,14,0,573,0,1,0)],
  [(865287,19,1,32,0,32,0),(869352,9,0,278,0,1,0),(1001291,19,0,64,0,5,1),(1050984,9,1,6574,0,346,0),(1412215,14,0,181,0,1,0),(1747835,19,0,64,0,5,1),(2297771,19,0,64,0,5,1),(2349283,19,0,550,0,1,0),(2420651,19,1,55,0,1,0),(2489982,24,1,31,0,1,0),(2710111,19,1,32,0,32,0),(2789876,24,1,31,0,1,0)],
  [(727339,19,1,55,0,1,0),(763781,19,1,32,0,32,0),(805053,19,1,32,0,32,0),(849482,19,0,664,0,1,0),(853972,4,0,179,0,1,0),(957699,44,1,15,0,5,0),(1831904,9,1,5206,0,274,0),(1930133,9,1,5206,0,274,0),(2294713,19,0,128,0,5,0)],
  [(494075,14,1,173,0,173,0),(536999,14,1,193,0,1,0),(586878,24,1,31,0,1,0),(775818,29,1,35223,0,597,0),(951624,19,1,32,0,32,0),(1110745,4,0,199,0,1,0),(2031096,19,1,625,0,1,0),(2949103,14,1,597,0,597,0),(3014099,19,1,55,0,1,0),(3169792,19,0,398,0,1,0),(3292267,14,1,193,0,1,0),(3497076,4,0,191,0,1,0),(3503586,14,1,137,0,1,0)],
  [(539553,19,1,976,0,488,0),(1062918,19,0,664,0,1,0),(1186063,4,0,139,0,1,0),(1462075,19,0,32,0,25,0),(1593874,24,0,11,0,1,1),(1801431,19,0,128,0,5,0),(1909603,4,0,151,0,1,0),(1925513,9,0,179,0,1,0),(2274818,9,1,346,0,346,0),(2345911,19,0,128,0,5,0),(2412101,9,0,386,0,1,0),(2650394,29,0,222,0,11,1),(2920725,19,1,50,0,25,0),(3160392,19,1,110,0,1,0),(3201093,9,0,314,0,1,0),(3335402,19,1,110,0,1,0)],
  [(15108,29,0,11,1,11,1),(254032,19,1,2675,0,1,0),(401101,19,0,128,0,5,0),(788436,14,0,68403,0,1,0),(952433,24,1,31,0,1,0),(1108211,19,0,1648,0,5,0),(1391047,19,1,250,0,5,0),(1463803,59,0,4,1,24,1),(2432097,19,1,250,0,5,0),(2466334,24,1,79,0,1,0),(2722970,44,1,15,0,5,0),(2872226,29,1,803,0,11,0),(3086752,9,1,274,0,274,0),(3542968,59,1,12576,0,786,0)],
  [(452453,19,0,1310,0,1,0),(706912,19,1,64,0,32,0),(1241362,54,1,59,0,59,0),(1676324,14,1,131,0,131,0),(1845481,39,1,772,0,1,0),(2454864,4,0,131,0,1,0),(2477695,9,1,167,0,167,0),(2480139,19,1,110,0,1,0),(2765686,44,1,15,0,5,0),(3113687,24,0,11,0,1,1),(3202288,19,0,32,0,25,0)],
  [(68954,19,1,50,0,25,0),(443106,4,0,131,0,1,0),(477109,19,1,250,0,5,0),(515595,19,1,64,0,32,0),(543502,14,1,597,0,597,0),(805640,29,0,186,1,186,1),(883330,24,0,11,0,1,1),(896602,34,1,3869,0,1,0),(984044,19,1,50,0,25,0),(1150672,59,0,1,0,8,1),(1881368,19,1,110,0,1,0),(1951774,19,1,50,0,25,0),(2345288,9,1,131,0,131,0),(2549968,44,1,15,0,5,0),(2556213,24,1,103,0,1,0),(2585657,24,0,11,0,1,1),(2884150,19,1,110,0,1,0),(3079049,14,0,447,0,1,0),(3127657,19,0,968,0,1,0)],
  [(241294,4,0,191,0,1,0),(579046,19,1,64,0,32,0),(811588,4,0,163,0,1,0),(1828076,19,1,110,0,1,0),(1901122,9,0,314,0,1,0),(2015341,59,0,3,0,32,1),(2365388,19,1,976,0,488,0),(2429306,24,0,11,0,1,1),(2486722,99,1,13144,0,31,0),(2565401,19,0,664,0,1,0),(2728238,19,0,151,0,1,0),(2884461,19,1,110,0,1,0)],
  [(84821,59,1,6976,0,16,0),(115733,19,0,664,0,1,0),(254429,19,1,21010,0,1,0),(265186,79,0,4,1,116,1),(800171,59,0,1,0,8,1),(1111629,24,0,11,0,1,1),(1628559,54,1,151,0,1,1),(1706792,19,1,110,0,1,0),(1712280,54,1,131,0,131,1),(2225750,19,1,110,0,1,0),(2573118,19,0,32,0,25,0),(2699760,44,1,15,0,5,0),(3060917,24,0,11,0,1,1),(3271037,24,0,2759,0,1,0),(3385632,44,1,15,0,5,0),(3611188,19,1,250,0,5,0)],
  [(454958,24,1,9559,0,1,0),(780839,4,0,139,0,1,0),(874781,19,1,110,0,1,0),(1114851,9,0,197,0,1,0),(1233315,4,0,151,0,1,0),(1261552,4,0,151,0,1,0),(1266239,19,1,50,0,25,0),(1337623,29,1,341,0,1,0),(1519126,29,0,1,0,111,1),(1526776,19,0,512,0,1,0),(1865276,19,0,968,0,1,0),(1916173,19,1,110,0,1,0),(2017008,19,1,64,0,32,0),(2340039,19,1,50,0,25,0),(2905886,24,0,107,0,1,1),(2934772,14,0,727,0,1,0),(3220551,19,0,664,0,1,0),(3222214,19,0,550,0,1,0),(3413964,19,1,1675,0,5,0)],
  [(171424,14,0,489,0,1,0),(173293,44,1,15,0,5,0),(779316,19,1,1675,0,5,0),(794609,94,1,475,0,1,0),(1199337,29,1,121,0,11,0),(1322955,64,0,1,0,7267,1),(1619177,9,1,131,0,131,0),(2395041,19,1,50,0,25,0),(2409101,19,1,50,0,25,0),(3346573,9,0,386,0,1,0)],
  [(270427,19,1,50,0,25,0),(372165,44,1,15,0,5,0),(458980,19,1,824,0,412,0),(874719,4,0,163,0,1,0),(912947,19,1,50,0,25,0),(1028252,19,1,50,0,25,0),(1473130,29,0,3,0,11,1),(1538124,59,0,3,0,32,1),(1571577,19,0,128,0,5,0),(1589106,34,0,407,0,1,0),(1612758,19,1,110,0,1,0),(2092335,29,0,111,0,1,1),(2229817,19,0,128,0,5,0),(2498938,19,1,1432,0,716,0),(2988567,19,1,250,0,5,0),(3137246,39,0,292,0,59,0),(3186925,14,1,131,0,131,0)],
  [(775137,19,0,4768,0,1,0),(876953,19,0,3776,0,5,0),(1036706,24,1,103,0,1,0),(1114395,14,0,167,0,1,0),(1516187,9,0,179,0,1,0),(1564949,19,1,220,0,1,0),(1925409,19,0,128,0,5,0),(2069946,24,0,2759,0,1,0),(2995817,14,0,167,0,1,0),(3059448,29,1,242,0,11,1),(3212068,14,0,181,0,1,0)],
  [(204971,59,0,488,0,3,1),(299723,24,1,31,0,1,0),(486766,4,0,151,0,1,0),(828638,24,1,5671,0,1,0),(961814,4,0,167,0,1,0),(1160887,19,0,128,0,5,0),(1686475,19,1,3104,0,32,1),(2171988,34,0,6731,0,1,0),(2250277,19,0,3058,0,1,0),(2298881,29,0,11,1,11,1),(3038128,34,0,52451,0,11,0),(3179249,19,0,550,0,1,0)],
  [(391861,29,0,173,0,1,0),(492468,14,0,181,0,1,0),(504392,29,1,186,0,62,0),(1174590,19,0,550,0,1,0),(1569116,14,1,151,0,1,0),(1593721,9,0,278,0,1,0),(2535333,34,0,4181,0,1,0),(2839001,54,1,151,0,1,1),(3160057,19,1,220,0,1,0),(3231453,19,0,151,0,1,0)],
  [(25896,19,0,550,0,1,0),(146184,9,1,131,0,131,0),(575866,19,1,25,0,5,0),(628182,24,0,11,0,1,1),(978730,24,0,11,0,1,1),(1318187,4,0,179,0,1,0),(1424832,19,1,220,0,1,0),(1774910,24,0,11,0,1,1),(2206744,74,1,19,0,1,0),(2293271,4,0,199,0,1,0),(2334609,19,1,220,0,1,0),(2380588,24,1,79,0,1,0),(2520702,49,1,382,0,1,0),(3017620,9,1,149,0,149,0),(3055790,24,1,103,0,1,0),(3180452,29,0,69222,0,1,0),(3585238,54,0,26549,0,1,1)]
]
private def certChunk45 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(193625,39,1,15826,0,1,0),(278128,19,1,64,0,32,1),(444381,44,1,1395,0,1,0),(728899,74,1,57,0,3,0),(1095358,9,0,278,0,1,0),(1125704,19,0,128,0,5,0),(2042827,19,1,25,0,5,0),(2388009,24,1,103,0,1,0),(2542394,24,0,11,0,1,1),(2684213,54,1,979,0,1,0),(2758113,24,0,167,0,1,0),(2822903,44,0,3475,0,1,0),(3154871,19,0,3685,0,1,0),(3191155,14,0,167,0,1,0)],
  [(91112,9,0,179,0,1,0),(237429,34,1,1177,0,11,0),(290003,24,0,11,0,1,1),(335595,19,0,550,0,1,0),(674093,9,1,274,0,274,0),(958063,19,1,220,0,1,0),(963309,54,1,517,0,517,1),(1083186,4,0,199,0,1,0),(1823656,19,1,64,0,32,1),(1862484,59,0,31,0,8,1),(2046800,19,0,128,0,5,0),(2137470,19,1,25,0,5,0),(2220116,39,0,2222,0,1,0),(2905779,54,0,12851,0,1,0),(3055926,24,1,79,0,1,0),(3057424,19,1,220,0,1,0),(3540319,29,1,22,0,11,0)],
  [(994,19,0,664,0,1,0),(509887,29,0,62,1,62,1),(803796,19,1,25,0,5,0),(845330,19,0,128,0,5,0),(1022782,29,0,62,1,62,1),(1109312,4,0,179,0,1,0),(1616970,19,1,220,0,1,0),(1870020,29,0,10758,0,1,0),(1904323,19,1,220,0,1,0),(1999138,19,0,128,0,5,0),(2159829,19,0,835,0,1,0),(2340870,39,0,2222,0,1,0),(2639408,29,0,1,0,111,1),(2729733,4,0,167,0,1,0),(2730594,19,0,15104,0,1,0),(2876106,19,1,25,0,5,0),(2967857,29,0,6142,0,1,1),(3011460,19,1,976,0,488,1),(3066916,19,1,125,0,1,0),(3092300,59,0,4,1,8,1),(3106560,24,0,11,0,1,1),(3237796,9,0,179,0,1,0),(3476257,74,0,1,1,57,1),(3634357,34,1,4543,0,11,0)],
  [(72544,19,0,550,0,1,0),(153631,69,1,250,0,250,0),(896142,59,1,3088,0,1544,0),(1550196,9,0,314,0,1,0),(1871792,19,1,220,0,1,0),(1962608,19,1,3355,0,1,0),(2058776,14,0,447,0,1,0),(2317306,24,1,583,0,1,0),(2905826,9,0,179,0,1,0)],
  [(468700,19,1,25,0,5,0),(573402,14,1,137,0,1,0),(742041,9,1,149,0,149,0),(1874647,24,1,319,0,1,0),(2044176,19,1,220,0,1,0),(2523698,9,0,179,0,1,0),(2723792,24,0,36047,0,1,0)]
]
private def allCerts : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  (((((certChunk0 ++ certChunk1) ++ (certChunk2 ++ (certChunk3 ++ certChunk4))) ++ ((certChunk5 ++ (certChunk6 ++ certChunk7)) ++ (certChunk8 ++ (certChunk9 ++ certChunk10)))) ++ (((certChunk11 ++ (certChunk12 ++ certChunk13)) ++ (certChunk14 ++ (certChunk15 ++ certChunk16))) ++ ((certChunk17 ++ (certChunk18 ++ certChunk19)) ++ (certChunk20 ++ (certChunk21 ++ certChunk22))))) ++ ((((certChunk23 ++ certChunk24) ++ (certChunk25 ++ (certChunk26 ++ certChunk27))) ++ ((certChunk28 ++ (certChunk29 ++ certChunk30)) ++ (certChunk31 ++ (certChunk32 ++ certChunk33)))) ++ (((certChunk34 ++ (certChunk35 ++ certChunk36)) ++ (certChunk37 ++ (certChunk38 ++ certChunk39))) ++ ((certChunk40 ++ (certChunk41 ++ certChunk42)) ++ (certChunk43 ++ (certChunk44 ++ certChunk45))))))

private def runCheck : Bool :=
  withNat (mkStream M6 43 340796454 17) fun s43 =>
  withNat (mkStream M6 47 1241303925602 17) fun s47 =>
  withNat (mkStream M6 59 2323434605418366 16) fun s59 =>
  withNat (mkStream M6 41 1316410451454 17) fun s41 =>
  withNat (mkStream M6 89 46402192222904349991804926 16) fun s89 =>
  withNat (mkStream M6 73 797138963237194087294 16) fun s73 =>
  withNat (mkStream M6 67 3660127134787025566 16) fun s67 =>
  withNat (mkStream M6 11 1594 19) fun s11 =>
  withNat (mkStream M6 37 12048781294 17) fun s37 =>
  withNat (mkStream M6 31 1916651182 17) fun s31 =>
  withNat (mkStream M6 53 1199953646909870 17) fun s53 =>
  withNat (mkStream M6 83 1257535800131589224216510 16) fun s83 =>
  withNat (mkStream M6 97 13273207686545552178548833278 16) fun s97 =>
  withNat (mkStream M6 107 1455017929978556743660452241406 16) fun s107 =>
  withNat (mkStream M6 61 1985382850338213886 16) fun s61 =>
  withNat (mkStream M6 103 216860567636961620407049125886 16) fun s103 =>
  withNat (mkStream M6 109 130843201112486896233670779338750 16) fun s109 =>
  withNat (mkStream M6 127 4621942462016224766375262665568673790 15) fun s127 =>
  withNat (mkStream M6 101 2182831562552451984409652883198 16) fun s101 =>
  withNat (mkStream M6 79 90262783041431104121598 16) fun s79 =>
  withNat (mkStream M6 113 2086600993532989567688276864622206 15) fun s113 =>
  withNat (mkStream M6 71 1904538357533391683582 16) fun s71 =>
  let st : Streams := { s43 := s43, s47 := s47, s59 := s59, s41 := s41, s89 := s89, s73 := s73, s67 := s67, s11 := s11, s37 := s37, s31 := s31, s53 := s53, s83 := s83, s97 := s97, s107 := s107, s61 := s61, s103 := s103, s109 := s109, s127 := s127, s101 := s101, s79 := s79, s113 := s113, s71 := s71 }
  let r0 : List Nat := [1]
  let r1 := extendPruned M0 5 25 33486847 true pruneRules1 r0
  let r2 := extendPruned M1 7 49 562949412356095 true pruneRules2 r1
  let r3 := extendPruned M2 2 2 0 false pruneRules3 r2
  let r4 := extendPruned M3 23 23 82 true pruneRules4 r3
  let r5 := extendPruned M4 19 19 3206 true pruneRules5 r4
  let r6 := extendPruned M5 29 29 6588774 true pruneRules6 r5
  verifyRemsCert st r6 allCerts

private theorem runCheck_true : runCheck = true := by
  decide +kernel

private theorem main_proof :
    ∀ p : Nat, 100000000000000000 < p → p ≤ 1000000000000000000 → p % 278460 = 1 →
      p % 25 ≠ 11 → p % 25 ≠ 16 → p % 49 ≠ 22 → p % 49 ≠ 29 →
      ([(11,1594),(19,3206),(23,82),(29,6588774),(31,1916651182),(37,12048781294),(41,1316410451454),(43,340796454),(47,1241303925602),(53,1199953646909870),(59,2323434605418366),(61,1985382850338213886),(67,3660127134787025566),(71,1904538357533391683582),(73,797138963237194087294),(79,90262783041431104121598),(83,1257535800131589224216510),(89,46402192222904349991804926),(97,13273207686545552178548833278),(101,2182831562552451984409652883198),(103,216860567636961620407049125886),(107,1455017929978556743660452241406),(109,130843201112486896233670779338750),(113,2086600993532989567688276864622206),(127,4621942462016224766375262665568673790)] : List (Nat × Nat)).all (fun v => v.2.testBit (p % v.1)) = true →
      ∃ x : Nat, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : Nat,
        a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b) := by
  intro p hlow hhigh hbase hn25_11 hn25_16 hn49_22 hn49_29 hmasks
  have hm25 : (33486847 : Nat).testBit (p % 25) = true := by
    have tab : ∀ i : Fin 25, i.val ≠ 11 → i.val ≠ 16 → Nat.testBit 33486847 i.val = true := by decide +kernel
    exact tab ⟨p % 25, Nat.mod_lt p (by decide)⟩ hn25_11 hn25_16
  have hm49 : (562949412356095 : Nat).testBit (p % 49) = true := by
    have tab : ∀ i : Fin 49, i.val ≠ 22 → i.val ≠ 29 → Nat.testBit 562949412356095 i.val = true := by decide +kernel
    exact tab ⟨p % 49, Nat.mod_lt p (by decide)⟩ hn49_22 hn49_29
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm11, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm19, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm23, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm29, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm31, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm37, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm41, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm43, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm47, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm53, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm59, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm61, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm67, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm71, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm73, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm79, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm83, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm89, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm97, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm101, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm103, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm107, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm109, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm113, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm127, _⟩
  have hr0 : ∃ c ∈ ([1] : List Nat), c < M0 ∧ p % M0 = c := ⟨1, .head _, by decide, hbase⟩
  rcases sound_extendPruned M0 5 25 33486847 true pruneRules1 _ p hlow (by decide) (by decide) (fun _ => hm25) hr0 with hg | hr1
  · exact hg
  rcases sound_extendPruned M1 7 49 562949412356095 true pruneRules2 _ p hlow (by decide) (by decide) (fun _ => hm49) hr1 with hg | hr2
  · exact hg
  rcases sound_extendPruned M2 2 2 0 false pruneRules3 _ p hlow (by decide) (by decide) (fun h => nomatch h) hr2 with hg | hr3
  · exact hg
  rcases sound_extendPruned M3 23 23 82 true pruneRules4 _ p hlow (by decide) (by decide) (fun _ => hm23) hr3 with hg | hr4
  · exact hg
  rcases sound_extendPruned M4 19 19 3206 true pruneRules5 _ p hlow (by decide) (by decide) (fun _ => hm19) hr4 with hg | hr5
  · exact hg
  rcases sound_extendPruned M5 29 29 6588774 true pruneRules6 _ p hlow (by decide) (by decide) (fun _ => hm29) hr5 with hg | hr6
  · exact hg
  rcases hr6 with ⟨c, hcmem, hclt, hpc⟩
  change c < M6 at hclt
  change p % M6 = c at hpc
  have hrun := runCheck_true
  unfold runCheck at hrun
  repeat rw [withNat_eq] at hrun
  change verifyRemsCert canonicalStreams _ allCerts = true at hrun
  let kStart := (LOW - c) / M6 + 1
  let p0 := c + M6 * kStart
  have hMval : M6 = 247024650600 := rfl
  have hLOW : LOW = 100000000000000000 := rfl
  have hHIGH : HIGH = 1000000000000000000 := rfl
  have hp_div : p = c + M6 * (p / M6) := by
    have hd := Nat.div_add_mod p M6
    omega
  have hk_ge : kStart ≤ p / M6 :=
    Nat.not_lt.mp fun hlt => by
      dsimp [kStart] at hlt
      have hle : p / M6 ≤ (LOW - c) / M6 := by omega
      have hmul : M6 * (p / M6) ≤ M6 * ((LOW - c) / M6) :=
        Nat.mul_le_mul_left _ hle
      have hdiv_le : M6 * ((LOW - c) / M6) ≤ LOW - c :=
        Nat.mul_div_le (LOW - c) M6
      omega
  let j := p / M6 - kStart
  have hp_eq : p0 + M6 * j = p := by
    dsimp [p0, j]
    have hsub : M6 * kStart + M6 * (p / M6 - kStart) = M6 * (p / M6) := by
      rw [← Nat.mul_add]
      have hkadd : kStart + (p / M6 - kStart) = p / M6 := by omega
      rw [hkadd]
    omega
  have hp0_le : p0 ≤ HIGH := by omega
  let nSteps := (HIGH - p0) / M6 + 1
  have hj_lt : j < nSteps := by
    dsimp [nSteps]
    have hmj : M6 * j ≤ HIGH - p0 := by omega
    have hdiv1 : (M6 * j) / M6 ≤ (HIGH - p0) / M6 :=
      Nat.div_le_div_right hmj
    rw [Nat.mul_div_right j (by omega : 0 < M6)] at hdiv1
    omega
  have hn_bound : nSteps ≤ 3643363 := by
    dsimp [nSteps]
    have hmin : LOW < p0 := by
      dsimp [p0, kStart]
      have he := Nat.div_add_mod (LOW - c) M6
      have hs := Nat.mod_lt (LOW - c) (show 0 < M6 by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hle1 : HIGH - p0 ≤ 900000000000000000 := by omega
    have hdiv2 : (HIGH - p0) / M6 ≤ 900000000000000000 / M6 := Nat.div_le_div_right hle1
    have hWM : 900000000000000000 / M6 = 3643361 := rfl
    omega
  have hsieve := sound_sieveBits p0 nSteps j hj_lt hn_bound (by rw [hp_eq]; exact hm43) (by rw [hp_eq]; exact hm47) (by rw [hp_eq]; exact hm59) (by rw [hp_eq]; exact hm41) (by rw [hp_eq]; exact hm89) (by rw [hp_eq]; exact hm73) (by rw [hp_eq]; exact hm67) (by rw [hp_eq]; exact hm11) (by rw [hp_eq]; exact hm37) (by rw [hp_eq]; exact hm31) (by rw [hp_eq]; exact hm53) (by rw [hp_eq]; exact hm83) (by rw [hp_eq]; exact hm97) (by rw [hp_eq]; exact hm107) (by rw [hp_eq]; exact hm61) (by rw [hp_eq]; exact hm103) (by rw [hp_eq]; exact hm109) (by rw [hp_eq]; exact hm127) (by rw [hp_eq]; exact hm101) (by rw [hp_eq]; exact hm79) (by rw [hp_eq]; exact hm113) (by rw [hp_eq]; exact hm71)
  have hg := sound_verifyRemsCert canonicalStreams _ allCerts hrun c hcmem hp0_le j hsieve
  change Goal (p0 + M6 * j) at hg
  rw [hp_eq] at hg
  exact hg

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1.H1 :=
  main_proof
