import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1

/-! Finite verification of Sierpinski R2.H2.R1.H2.R1.H2.R1.H1 on (10^17, 4*10^17] via
shrunken masks, pruned CRT progressions, and hex-packed windowed certificates. -/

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

private def canonicalStreams : Streams := { s43 := mkStream M6 43 340796454 15, s47 := mkStream M6 47 1241303925602 15, s59 := mkStream M6 59 2323434605418366 15, s41 := mkStream M6 41 1316410451454 15, s89 := mkStream M6 89 46402192222904349991804926 14, s73 := mkStream M6 73 797138963237194087294 15, s67 := mkStream M6 67 3660127134787025566 15, s11 := mkStream M6 11 1594 17, s37 := mkStream M6 37 12048781294 16, s31 := mkStream M6 31 1916651182 16, s53 := mkStream M6 53 1199953646909870 15, s83 := mkStream M6 83 1257535800131589224216510 14, s97 := mkStream M6 97 13273207686545552178548833278 14, s107 := mkStream M6 107 1455017929978556743660452241406 14, s61 := mkStream M6 61 1985382850338213886 15, s103 := mkStream M6 103 216860567636961620407049125886 14, s109 := mkStream M6 109 130843201112486896233670779338750 14, s127 := mkStream M6 127 4621942462016224766375262665568673790 14, s101 := mkStream M6 101 2182831562552451984409652883198 14, s79 := mkStream M6 79 90262783041431104121598 14, s113 := mkStream M6 113 2086600993532989567688276864622206 14, s71 := mkStream M6 71 1904538357533391683582 15 }

private theorem sound_sieveBits (p0 nSteps j : Nat)
    (hj : j < nSteps) (hn : nSteps ≤ 1214455)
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
    exact sound_stream_shift M6 43 340796454 15 18 p0 j (by decide) (by omega) rfl hm43
  have hstep0 := and_true_bit _ _ j hinit hbit43
  have hbit47 : (canonicalStreams.s47 >>> (((p0 % 47) * 14) % 47)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 47 1241303925602 15 14 p0 j (by decide) (by omega) rfl hm47
  have hstep1 := and_true_bit _ _ j hstep0 hbit47
  have hbit59 : (canonicalStreams.s59 >>> (((p0 % 59) * 55) % 59)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 59 2323434605418366 15 55 p0 j (by decide) (by omega) rfl hm59
  have hstep2 := and_true_bit _ _ j hstep1 hbit59
  have hbit41 : (canonicalStreams.s41 >>> (((p0 % 41) * 21) % 41)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 41 1316410451454 15 21 p0 j (by decide) (by omega) rfl hm41
  have hstep3 := and_true_bit _ _ j hstep2 hbit41
  have hbit89 : (canonicalStreams.s89 >>> (((p0 % 89) * 11) % 89)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 89 46402192222904349991804926 14 11 p0 j (by decide) (by omega) rfl hm89
  have hstep4 := and_true_bit _ _ j hstep3 hbit89
  have hbit73 : (canonicalStreams.s73 >>> (((p0 % 73) * 7) % 73)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 73 797138963237194087294 15 7 p0 j (by decide) (by omega) rfl hm73
  have hstep5 := andGuard_testBit _ _ j hstep4 hbit73
  have hbit67 : (canonicalStreams.s67 >>> (((p0 % 67) * 55) % 67)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 67 3660127134787025566 15 55 p0 j (by decide) (by omega) rfl hm67
  have hstep6 := andGuard_testBit _ _ j hstep5 hbit67
  have hbit11 : (canonicalStreams.s11 >>> (((p0 % 11) * 6) % 11)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 11 1594 17 6 p0 j (by decide) (by omega) rfl hm11
  have hstep7 := andGuard_testBit _ _ j hstep6 hbit11
  have hbit37 : (canonicalStreams.s37 >>> (((p0 % 37) * 28) % 37)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 37 12048781294 16 28 p0 j (by decide) (by omega) rfl hm37
  have hstep8 := andGuard_testBit _ _ j hstep7 hbit37
  have hbit31 : (canonicalStreams.s31 >>> (((p0 % 31) * 8) % 31)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 31 1916651182 16 8 p0 j (by decide) (by omega) rfl hm31
  have hstep9 := andGuard_testBit _ _ j hstep8 hbit31
  have hbit53 : (canonicalStreams.s53 >>> (((p0 % 53) * 20) % 53)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 53 1199953646909870 15 20 p0 j (by decide) (by omega) rfl hm53
  have hstep10 := andGuard_testBit _ _ j hstep9 hbit53
  have hbit83 : (canonicalStreams.s83 >>> (((p0 % 83) * 47) % 83)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 83 1257535800131589224216510 14 47 p0 j (by decide) (by omega) rfl hm83
  have hstep11 := andGuard_testBit _ _ j hstep10 hbit83
  have hbit97 : (canonicalStreams.s97 >>> (((p0 % 97) * 19) % 97)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 97 13273207686545552178548833278 14 19 p0 j (by decide) (by omega) rfl hm97
  have hstep12 := andGuard_testBit _ _ j hstep11 hbit97
  have hbit107 : (canonicalStreams.s107 >>> (((p0 % 107) * 79) % 107)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 107 1455017929978556743660452241406 14 79 p0 j (by decide) (by omega) rfl hm107
  have hstep13 := andGuard_testBit _ _ j hstep12 hbit107
  have hbit61 : (canonicalStreams.s61 >>> (((p0 % 61) * 46) % 61)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 61 1985382850338213886 15 46 p0 j (by decide) (by omega) rfl hm61
  have hstep14 := andGuard_testBit _ _ j hstep13 hbit61
  have hbit103 : (canonicalStreams.s103 >>> (((p0 % 103) * 64) % 103)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 103 216860567636961620407049125886 14 64 p0 j (by decide) (by omega) rfl hm103
  have hstep15 := andGuard_testBit _ _ j hstep14 hbit103
  have hbit109 : (canonicalStreams.s109 >>> (((p0 % 109) * 103) % 109)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 109 130843201112486896233670779338750 14 103 p0 j (by decide) (by omega) rfl hm109
  have hstep16 := andGuard_testBit _ _ j hstep15 hbit109
  have hbit127 : (canonicalStreams.s127 >>> (((p0 % 127) * 42) % 127)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 127 4621942462016224766375262665568673790 14 42 p0 j (by decide) (by omega) rfl hm127
  have hstep17 := andGuard_testBit _ _ j hstep16 hbit127
  have hbit101 : (canonicalStreams.s101 >>> (((p0 % 101) * 5) % 101)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 101 2182831562552451984409652883198 14 5 p0 j (by decide) (by omega) rfl hm101
  have hstep18 := andGuard_testBit _ _ j hstep17 hbit101
  have hbit79 : (canonicalStreams.s79 >>> (((p0 % 79) * 51) % 79)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 79 90262783041431104121598 14 51 p0 j (by decide) (by omega) rfl hm79
  have hstep19 := andGuard_testBit _ _ j hstep18 hbit79
  have hbit113 : (canonicalStreams.s113 >>> (((p0 % 113) * 15) % 113)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 113 2086600993532989567688276864622206 14 15 p0 j (by decide) (by omega) rfl hm113
  have hstep20 := andGuard_testBit _ _ j hstep19 hbit113
  have hbit71 : (canonicalStreams.s71 >>> (((p0 % 71) * 70) % 71)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 71 1904538357533391683582 15 70 p0 j (by decide) (by omega) rfl hm71
  have hstep21 := andGuard_testBit _ _ j hstep20 hbit71
  exact hstep21

private def LOW : Nat := 100000000000000000
private def HIGH : Nat := 400000000000000000

private def checkPackedMask (p0 M : Nat) : Nat → Nat → Nat → Option Nat
  | 0, code, acc => if code == 0 then some acc else none
  | fuel + 1, code, acc =>
    if code == 0 then some acc
    else
      let j := code &&& 0x3fffff
      let r := (code >>> 22) &&& 0xff
      let ta := (code >>> 30) &&& 1
      let ua := (code >>> 31) &&& 0xfffffff
      let tb := (code >>> 59) &&& 1
      let ub := (code >>> 60) &&& 0x1fffff
      let k := (code >>> 81) &&& 1
      if acceptsRule (p0 + M * j) r ta ua tb ub k then
        checkPackedMask p0 M fuel (code >>> 82) (acc ||| (1 <<< j))
      else
        none

private theorem sound_checkPackedMask (p0 M : Nat) :
    ∀ (fuel code acc clearMask : Nat),
      checkPackedMask p0 M fuel code acc = some clearMask →
      ∀ j, clearMask.testBit j = true →
      acc.testBit j = true ∨ Goal (p0 + M * j)
  | 0, code, acc, clearMask, h, j, hbit => by
    simp only [checkPackedMask] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl hbit
    · nomatch h
  | fuel + 1, code, acc, clearMask, h, j, hbit => by
    simp only [checkPackedMask] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl hbit
    · split at h
      · next _ hok =>
        rcases sound_checkPackedMask p0 M fuel (code >>> 82) _ clearMask h j hbit with hacc | hg
        · rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true] at hacc
          rcases hacc with ha | hj0
          · exact Or.inl ha
          · have hjeq : j = code &&& 0x3fffff := of_decide_eq_true hj0
            subst hjeq
            exact Or.inr (sound_acceptsRule (p0 + M * (code &&& 0x3fffff)) _ _ _ _ _ _ hok)
        · exact Or.inr hg
      · nomatch h

private def verifyRemsCert (st : Streams) : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => false
  | r0 :: rs, ws :: wss =>
    let p0 := r0 + M6 * ((LOW - r0) / M6 + 1)
    if HIGH < p0 then
      verifyRemsCert st rs wss
    else
      let nSteps := (HIGH - p0) / M6 + 1
      let bits := sieveBits st p0 nSteps
      match checkPackedMask p0 M6 14 ws 0 with
      | none => false
      | some clearMask =>
        ((bits ||| clearMask) == clearMask) && verifyRemsCert st rs wss

private theorem sound_verifyRemsCert (st : Streams) :
    ∀ (rs : List Nat) (wss : List Nat),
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
        cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 14 ws 0 with
        | none =>
          rw [hcm] at hv
          nomatch hv
        | some clearMask =>
          rw [hcm] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          have hcm_bit : clearMask.testBit j = true := by
            rw [← hv.1, Nat.testBit_or, hbit]
            rfl
          rcases sound_checkPackedMask _ M6 14 ws 0 clearMask hcm j hcm_bit with h0 | hg
          · simp at h0
          · exact hg
      | tail _ htl =>
        by_cases hgt : HIGH < r + M6 * ((LOW - r) / M6 + 1)
        · simp only [hgt, ↓reduceIte] at hv
          exact ih wss2 hv r0 htl hp0 j hbit
        · simp only [hgt, ↓reduceIte] at hv
          cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 14 ws 0 with
          | none =>
            rw [hcm] at hv
            nomatch hv
          | some clearMask =>
            rw [hcm] at hv
            simp only [Bool.and_eq_true] at hv
            exact ih wss2 hv.2 r0 htl hp0 j hbit

private theorem stepPrunedAux_append (M q modQ mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) (r0 : Nat) :
    ∀ (n : Nat) (a b : List Nat),
      stepPrunedAux M q modQ mask useMask rules r0 n (a ++ b) =
      stepPrunedAux M q modQ mask useMask rules r0 n a ++ b
  | 0, _, _ => rfl
  | j + 1, a, b => by
    simp only [stepPrunedAux]
    split
    · exact stepPrunedAux_append M q modQ mask useMask rules r0 j a b
    · split
      · exact stepPrunedAux_append M q modQ mask useMask rules r0 j a b
      · exact stepPrunedAux_append M q modQ mask useMask rules r0 j ((M * j + r0) :: a) b

private theorem extendPruned_append (M q modQ mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) :
    ∀ (a b : List Nat),
      extendPruned M q modQ mask useMask rules (a ++ b) =
      extendPruned M q modQ mask useMask rules a ++ extendPruned M q modQ mask useMask rules b
  | [], _ => rfl
  | r0 :: rs, b => by
    simp only [List.cons_append, extendPruned,
      extendPruned_append M q modQ mask useMask rules rs b]
    exact stepPrunedAux_append M q modQ mask useMask rules r0 q
      (extendPruned M q modQ mask useMask rules rs)
      (extendPruned M q modQ mask useMask rules b)

private def r1Lit : List Nat := [1,556921,835381]
private def r2Lit : List Nat := [1,4176901,5569201,556921,1949221,6126121,7518421,2227681,3619981,6404581,7796881]
private def r3Lit : List Nat := [1,9746101,4176901,13923001,5569201,15315301,556921,10303021,1949221,11695321,6126121,15872221,7518421,17264521,2227681,11973781,3619981,13366081,6404581,16150681,7796881,17542981]
private def r4Lit : List Nat := [1,350859601,389844001,126699301,165683701,224160301,62653501,101637901,160114501,286813801,325798201,384274801,5569201,64045801,414905401,190745101,229729501,288206101,312432121,351416521,409893121,88271821,127256221,185732821,216363421,255347821,313824421,31187521,89664121,440523721,25618321,376477921,415462321,152317621,191302021,249778621,280409221,319393621,377870221,56248921,95233321,153709921,294610681,70450381,198541981,422702281,6404581,230564881,358656481,134496181]
private def r5s0 : List Nat := [1,448320601,2689923601,4034885401,4483206001,2592462601,3040783201,6627348001,7075668601,2183126401,6666332401,7114653001,2368302301,6851508301,7299828901,2407286701,2855607301,4259045701,4707366301,8293931101,3200897701]
private def r5s1 : List Nat := [3649218301,7235783101,7274767501,7723088101,608435101,1056755701,4643320501,2976737401,3425058001,7459943401,7908264001,3015721801,3464042401,7050607201,384274801,832595401,4867480801,5315801401,7557404401,1798851601,2247172201]
private def r5s2 : List Nat := [5833737001,3650610601,4098931201,6340534201,7685496001,8133816601,1759867201,2208187801,6243073201,6691393801,1984027501,2432348101,6018912901,6057897301,6506217901,3426450301,7909656301,8357976901,2105714521,2554035121,6140599921]
private def r5s3 : List Nat := [6588920521,1696378321,6179584321,6627904921,2203175521,3548137321,3996457921,8031343321,8479663921,1881554221,6364760221,6813080821,1920538621,2368859221,3772297621,4220618221,7807183021,664684021,5147890021,5596210621,703668421]
private def r5s4 : List Nat := [1151989021,2555427421,3003748021,6590312821,479508121,4962714121,5411034721,986305321,2331267121,2779587721,6814473121,7262793721,888844321,1337164921,4923729721,5372050321,3163862521,3612183121,5853786121,7198747921,7647068521]
private def r5s5 : List Nat := [1273119121,1721439721,5756325121,6204645721,1312103521,1760424121,5346988921,1497279421,1945600021,5532164821,5571149221,6019469821,2939702221,7422908221,7871228821,280409221,728729821,4315294621,4354279021,4802599621,1722832021]
private def r5s6 : List Nat := [6206038021,6654358621,56248921,504569521,4539454921,4987775521,95233321,543553921,4130118721,1946992321,2395312921,4636915921,5981877721,6430198321,2087893081,6571099081,7019419681,2312053381,2760373981,6346938781,1095183181]
private def r5s7 : List Nat := [1543503781,5130068581,871022881,5354228881,5802549481,2696328181,7179534181,7627854781,2920488481,3368809081,6955373881,1703618281,2151938881,5738503681,1479457981,5962663981,6410984581]
private def r6s0 : List Nat := [1,59626639801,68144731201,119253279601,136289462401,144807553801,221470376401,229988467801,238506559201,448320601,8966412001,17484503401,26002594801,85629234601,94147326001,145255874401,162292057201,170810148601,28244197801,45280380601,53798472001,130461294601,138979386001,147497477401,156015568801,224160300001,46625342401,55143433801,106251982201,123288165001,131806256401,208469079001,216987170401,225505261801,234023353201,4483206001,13001297401,72627937201,81146028601,132254577001,149290759801,157808851201,234471673801,242989765201,28146736801,36664828201,45182919601,53701011001,121845742201,172954290601,189990473401,198508564801,54149331601,62667423001,71185514401,79703605801,147848337001,198956885401,215993068201,224511159601,15145439401,23663530801,32181622201,40699713601,108844444801,159952993201,176989176001,185507267401,41148034201,49666125601,58184217001,66702308401,134847039601,185955588001,202991770801,211509862201,2183126401,10701217801,19219309201,87364040401,138472588801,155508771601,164026863001,240689685601,6666332401,15184423801,23702515201,32220606601,100365337801,151473886201,168510069001,177028160401,32668927201,41187018601,49705110001,58223201401,126367932601,177476481001,194512663801,203030755201,36440667901,53476850701,61994942101,138657764701,147175856101,155693947501,164212038901,232356770101,49441965301,66478148101,74996239501,151659062101,160177153501,168695244901,177213336301,245358067501,24336011701,75444560101,92480742901,100998834301,177661656901,186179748301,194697839701,203215931101,27961560901,44997743701,53515835101,130178657701,138696749101,147214840501,155732931901,223877663101,2855607301,53964155701,71000338501,79518429901,156181252501,164699343901,173217435301,181735526701,12777137101,21295228501,97958051101,106476142501,114994233901,123512325301,183138965101,191657056501,242765604901,21743549101,38779731901,47297823301,123960645901,132478737301,140996828701,149514920101,209141559901,217659651301,8293931101,84956753701,93474845101,101992936501,110511027901,170137667701,178655759101,229764307501,246800490301,45791354701,54309446101,62827537501,71345628901,139490360101,190598908501,207635091301,216153182701]
private def r6s1 : List Nat := [71793949501,80312040901,88830132301,97348223701,165492954901,216601503301,233637686101,242155777501,32790057301,41308148701,49826240101,58344331501,126489062701,177597611101,194633793901,203151885301,24310950301,32829041701,41347133101,49865224501,118009955701,169118504101,186154686901,194672778301,50313545101,58831636501,67349727901,75867819301,144012550501,195121098901,212157281701,220675373101,608435101,9126526501,17644617901,77271257701,85789349101,136897897501,153934080301,162452171701,239114994301,18092938501,26611029901,35129121301,43647212701,103273852501,111791943901,162900492301,179936675101,188454766501,4643320501,64269960301,72788051701,123896600101,140932782901,149450874301,226113696901,234631788301,243149879701,2976737401,54085285801,71121468601,79639560001,156302382601,164820474001,173338565401,181856656801,28979332201,80087880601,97124063401,105642154801,182304977401,190823068801,199341160201,207859251601,15978034801,67086583201,84122766001,92640857401,169303680001,177821771401,186339862801,194857954201,41980629601,93089178001,110125360801,118643452201,195306274801,203824366201,212342457601,220860549001,45606178801,62642361601,71160453001,147823275601,156341367001,164859458401,173377549801,241522281001,20500225201,71608773601,88644956401,97163047801,173825870401,182343961801,190862053201,199380144601,32604881401,49641064201,58159155601,134821978201,143340069601,151858161001,160376252401,228520983601,384274801,17420457601,25938549001,102601371601,111119463001,119637554401,128155645801,187782285601,196300377001,26386869601,43423052401,51941143801,128603966401,137122057801,145640149201,154158240601,213784880401,222302971801,13385572201,30421755001,38939846401,115602669001,124120760401,132638851801,141156943201,200783583001,209301674401,39388167001,56424349801,64942441201,141605263801,150123355201,158641446601,167159538001,226786177801,235304269201,24593587201,33111678601,41629770001,50147861401,118292592601,169401141001,186437323801,194955415201,10316943001,27353125801,35871217201,112534039801,121052131201,129570222601,138088314001,206233045201,36319537801,53355720601,61873812001,138536634601,147054726001,155572817401,164090908801,232235640001]
private def r6s2 : List Nat := [14351828401,22869919801,99532742401,108050833801,116568925201,125087016601,193231747801,244340296201,3650610601,80313433201,88831524601,97349616001,105867707401,165494347201,174012438601,225120987001,242157169801,4098931201,21135114001,29653205401,106316028001,114834119401,123352210801,131870302201,191496942001,200015033401,6340534201,14858625601,83003356801,134111905201,151148088001,159666179401,236329002001,244847093401,67312135801,75830227201,84348318601,92866410001,152493049801,161011141201,212119689601,229155872401,237673963801,8133816601,16651908001,93314730601,101832822001,110350913401,118869004801,178495644601,187013736001,238122284401,18796050001,35832232801,44350324201,121013146801,129531238201,138049329601,146567421001,214712152201,44798644801,61834827601,70352919001,147015741601,155533833001,164051924401,172570015801,240714747001,31797347401,48833530201,57351621601,134014444201,142532535601,151050627001,159568718401,227713449601,6691393801,57799942201,74836125001,83354216401,160017039001,168535130401,177053221801,185571313201,10502118901,19020210301,27538301701,36056393101,104201124301,155309672701,172345855501,180863946901,36504713701,45022805101,53540896501,62058987901,130203719101,181312267501,198348450301,206866541701,6018912901,14537004301,23055095701,91199826901,142308375301,159344558101,167862649501,244525472101,6057897301,14575988701,82720719901,133829268301,150865451101,159383542501,236046365101,244564456501,15024309301,23542400701,32060492101,40578583501,108723314701,159831863101,176868045901,185386137301,28980724501,37498815901,88607364301,105643547101,114161638501,190824461101,199342552501,207860643901,216378735301,41982021901,50500113301,101608661701,118644844501,127162935901,203825758501,212343849901,220861941301,229380032701,8357976901,67984616701,76502708101,127611256501,144647439301,153165530701,229828353301,238346444701,246864536101,36178080121,138395176921,62180674921,164397771721,23176782721,125393879521]
private def r6s3 : List Nat := [49179377521,151396474321,1696378321,103913475121,14697675721,116914772521,40700270521,142917367321,138492637921,240709734721,71692868521,131319508321,216500422321,97695463321,157322103121,242503017121,84694165921,144320805721,229501719721,8479663921,110696760721,170323400521,1881554221,146689108021,14882851621,159690405421,40885446421,185693000221,138210001021,240427097821,19405042021,164212595821,20808480421,105989394421,208206491221,46811075221,131991989221,234209086021,7807183021,92988097021,195205193821,111399872221,213616969021,124401169621,226618266421,5596210621,150403764421,102920765221,205137862021]
private def r6s4 : List Nat := [128923360021,231140456821,70700158621,172917255421,232543895221,11521839421,96702753421,198919850221,57698861221,159915958021,219542597821,68624239321,213431793121,81625536721,226433090521,5411034721,107628131521,103203402121,205420498921,36403632721,96030272521,181211186521,62406227521,122032867321,207213781321,49404930121,109031569921,194212483921,75407524921,135034164721,220215078721,888844321,103105941121,26891439121,129108535921,90104643721,234912197521,13890141721,116107238521,3163862521,88344776521,190561873321,29166457321,114347371321,216564468121,99552791521,244360345321,75343479121,177560575921,237187215721,16165159921,101346073921,203563170721]
private def r6s5 : List Nat := [129044490121,231261586921,10239531121,155047084921,142045787521,244262884321,23240828521,168048382321,120565383121,222782479921,1760424121,146567977921,107564085721,209781182521,18533462221,120750559021,44536057021,146753153821,5532164821,107749261621,99270154621,244077708421,23055652621,125272749421,54048250621,113674890421,198855804421,67049548021,126676187821,211857101821,93052142821,152678782621,237859696621,85461323221,230268877021,9246821221,111463918021,72460025821,217267579621,63980918821,208788472621,89983513621,234791067421,18759014821,78385654621,163566568621]
private def r6s6 : List Nat := [31760312221,91386952021,176567866021,57762907021,117389546821,202570460821,93755254321,195972351121,119757849121,221974945921,106756551721,208973648521,132759146521,234976243321,85276147321,187493244121,111278742121,213495838921,72274849921,174491946721,53055540721,155272637521,214899277321,79058135521,181275232321,240901872121,64263555721,209071109521,40054243321,142271340121,201897979921,66056838121,168273934921,227900574721,36160258681,53196441481,61714532881,70232624281,78750715681,146895446881,198003995281,215040178081,223558269481,49161556081,66197738881,74715830281,83233921681,91752013081,159896744281,211005292681,228041475481,236559566881,7019419681,15537511081,75164150881,92200333681,100718425081,109236516481,117754607881,185899339081,237007887481,36384418981,87492967381,104529150181,113047241581,172673881381,189710064181,198228155581,206746246981,215264338381,62387013781,113495562181,130531744981,139049836381,198676476181,215712658981,224230750381,232748841781,241266933181,23383121581,74491669981,91527852781,100045944181,159672583981,176708766781,185226858181,193744949581,202263040981,1095183181,52203731581,69239914381,77758005781,137384645581,154420828381,162938919781,171457011181,179975102581]
private def r6s7 : List Nat := [27097777981,78206326381,95242509181,103760600581,163387240381,180423423181,188941514581,197459605981,205977697381,39202434181,56238616981,64756708381,124383348181,141419530981,149937622381,158455713781,166973805181,235118536381,871022881,17907205681,26425297081,34943388481,43461479881,111606211081,162714759481,179750942281,188269033681,13872320281,30908503081,39426594481,47944685881,56462777281,124607508481,175716056881,192752239681,201270331081,39874915081,56911097881,65429189281,73947280681,82465372081,150610103281,201718651681,218754834481,227272925881,53804876581,70841059381,79359150781,87877242181,96395333581,164540064781,215648613181,232684795981,241202887381,7179534181,66806173981,83842356781,92360448181,100878539581,109396630981,177541362181,228649910581,245686093381,7627854781,24664037581,33182128981,92808768781,109844951581,118363042981,126881134381,135399225781,203543956981,54029036881,105137585281,122173768081,130691859481,190318499281,207354682081,215872773481,224390864881,232908956281,3368809081,11886900481,80031631681,131140180081,148176362881,156694454281,216321094081,233357276881,241875368281,41027739481,92136287881,109172470681,117690562081,177317201881,194353384681,202871476081,211389567481,219907658881,18739801081,69848349481,86884532281,95402623681,155029263481,172065446281,180583537681,189101629081,197619720481,44742395881,95850944281,112887127081,121405218481,181031858281,198068041081,206586132481,215104223881,223622315281,5738503681,56847052081,73883234881,82401326281,142027966081,159064148881,167582240281,176100331681,184618423081,18515640781,35551823581,44069914981,52588006381,61106097781,129250828981,180359377381,197395560181,205913651581,31516938181,48553120981,57071212381,65589303781,74107395181,142252126381,193360674781,210396857581,218914948981,57519532981,74555715781,83073807181,91591898581,100109989981,168254721181,219363269581,236399452381,244917543781]
private def remChunk0 : List Nat := [1,59626639801,68144731201,119253279601,136289462401,144807553801,221470376401,229988467801,238506559201,448320601,8966412001,17484503401,26002594801,85629234601,94147326001,145255874401,162292057201,170810148601,28244197801,45280380601]
private def remChunk1 : List Nat := [53798472001,130461294601,138979386001,147497477401,156015568801,224160300001,46625342401,55143433801,106251982201,123288165001,131806256401,208469079001,216987170401,225505261801,234023353201,4483206001,13001297401,72627937201,81146028601,132254577001]
private def remChunk2 : List Nat := [149290759801,157808851201,234471673801,242989765201,28146736801,36664828201,45182919601,53701011001,121845742201,172954290601,189990473401,198508564801,54149331601,62667423001,71185514401,79703605801,147848337001,198956885401,215993068201,224511159601]
private def remChunk3 : List Nat := [15145439401,23663530801,32181622201,40699713601,108844444801,159952993201,176989176001,185507267401,41148034201,49666125601,58184217001,66702308401,134847039601,185955588001,202991770801,211509862201,2183126401,10701217801,19219309201,87364040401]
private def remChunk4 : List Nat := [138472588801,155508771601,164026863001,240689685601,6666332401,15184423801,23702515201,32220606601,100365337801,151473886201,168510069001,177028160401,32668927201,41187018601,49705110001,58223201401,126367932601,177476481001,194512663801,203030755201]
private def remChunk5 : List Nat := [36440667901,53476850701,61994942101,138657764701,147175856101,155693947501,164212038901,232356770101,49441965301,66478148101,74996239501,151659062101,160177153501,168695244901,177213336301,245358067501,24336011701,75444560101,92480742901,100998834301]
private def remChunk6 : List Nat := [177661656901,186179748301,194697839701,203215931101,27961560901,44997743701,53515835101,130178657701,138696749101,147214840501,155732931901,223877663101,2855607301,53964155701,71000338501,79518429901,156181252501,164699343901,173217435301,181735526701]
private def remChunk7 : List Nat := [12777137101,21295228501,97958051101,106476142501,114994233901,123512325301,183138965101,191657056501,242765604901,21743549101,38779731901,47297823301,123960645901,132478737301,140996828701,149514920101,209141559901,217659651301,8293931101,84956753701]
private def remChunk8 : List Nat := [93474845101,101992936501,110511027901,170137667701,178655759101,229764307501,246800490301,45791354701,54309446101,62827537501,71345628901,139490360101,190598908501,207635091301,216153182701,71793949501,80312040901,88830132301,97348223701,165492954901]
private def remChunk9 : List Nat := [216601503301,233637686101,242155777501,32790057301,41308148701,49826240101,58344331501,126489062701,177597611101,194633793901,203151885301,24310950301,32829041701,41347133101,49865224501,118009955701,169118504101,186154686901,194672778301,50313545101]
private def remChunk10 : List Nat := [58831636501,67349727901,75867819301,144012550501,195121098901,212157281701,220675373101,608435101,9126526501,17644617901,77271257701,85789349101,136897897501,153934080301,162452171701,239114994301,18092938501,26611029901,35129121301,43647212701]
private def remChunk11 : List Nat := [103273852501,111791943901,162900492301,179936675101,188454766501,4643320501,64269960301,72788051701,123896600101,140932782901,149450874301,226113696901,234631788301,243149879701,2976737401,54085285801,71121468601,79639560001,156302382601,164820474001]
private def remChunk12 : List Nat := [173338565401,181856656801,28979332201,80087880601,97124063401,105642154801,182304977401,190823068801,199341160201,207859251601,15978034801,67086583201,84122766001,92640857401,169303680001,177821771401,186339862801,194857954201,41980629601,93089178001]
private def remChunk13 : List Nat := [110125360801,118643452201,195306274801,203824366201,212342457601,220860549001,45606178801,62642361601,71160453001,147823275601,156341367001,164859458401,173377549801,241522281001,20500225201,71608773601,88644956401,97163047801,173825870401,182343961801]
private def remChunk14 : List Nat := [190862053201,199380144601,32604881401,49641064201,58159155601,134821978201,143340069601,151858161001,160376252401,228520983601,384274801,17420457601,25938549001,102601371601,111119463001,119637554401,128155645801,187782285601,196300377001,26386869601]
private def remChunk15 : List Nat := [43423052401,51941143801,128603966401,137122057801,145640149201,154158240601,213784880401,222302971801,13385572201,30421755001,38939846401,115602669001,124120760401,132638851801,141156943201,200783583001,209301674401,39388167001,56424349801,64942441201]
private def remChunk16 : List Nat := [141605263801,150123355201,158641446601,167159538001,226786177801,235304269201,24593587201,33111678601,41629770001,50147861401,118292592601,169401141001,186437323801,194955415201,10316943001,27353125801,35871217201,112534039801,121052131201,129570222601]
private def remChunk17 : List Nat := [138088314001,206233045201,36319537801,53355720601,61873812001,138536634601,147054726001,155572817401,164090908801,232235640001,14351828401,22869919801,99532742401,108050833801,116568925201,125087016601,193231747801,244340296201,3650610601,80313433201]
private def remChunk18 : List Nat := [88831524601,97349616001,105867707401,165494347201,174012438601,225120987001,242157169801,4098931201,21135114001,29653205401,106316028001,114834119401,123352210801,131870302201,191496942001,200015033401,6340534201,14858625601,83003356801,134111905201]
private def remChunk19 : List Nat := [151148088001,159666179401,236329002001,244847093401,67312135801,75830227201,84348318601,92866410001,152493049801,161011141201,212119689601,229155872401,237673963801,8133816601,16651908001,93314730601,101832822001,110350913401,118869004801,178495644601]
private def remChunk20 : List Nat := [187013736001,238122284401,18796050001,35832232801,44350324201,121013146801,129531238201,138049329601,146567421001,214712152201,44798644801,61834827601,70352919001,147015741601,155533833001,164051924401,172570015801,240714747001,31797347401,48833530201]
private def remChunk21 : List Nat := [57351621601,134014444201,142532535601,151050627001,159568718401,227713449601,6691393801,57799942201,74836125001,83354216401,160017039001,168535130401,177053221801,185571313201,10502118901,19020210301,27538301701,36056393101,104201124301,155309672701]
private def remChunk22 : List Nat := [172345855501,180863946901,36504713701,45022805101,53540896501,62058987901,130203719101,181312267501,198348450301,206866541701,6018912901,14537004301,23055095701,91199826901,142308375301,159344558101,167862649501,244525472101,6057897301,14575988701]
private def remChunk23 : List Nat := [82720719901,133829268301,150865451101,159383542501,236046365101,244564456501,15024309301,23542400701,32060492101,40578583501,108723314701,159831863101,176868045901,185386137301,28980724501,37498815901,88607364301,105643547101,114161638501,190824461101]
private def remChunk24 : List Nat := [199342552501,207860643901,216378735301,41982021901,50500113301,101608661701,118644844501,127162935901,203825758501,212343849901,220861941301,229380032701,8357976901,67984616701,76502708101,127611256501,144647439301,153165530701,229828353301,238346444701]
private def remChunk25 : List Nat := [246864536101,36178080121,138395176921,62180674921,164397771721,23176782721,125393879521,49179377521,151396474321,1696378321,103913475121,14697675721,116914772521,40700270521,142917367321,138492637921,240709734721,71692868521,131319508321,216500422321]
private def remChunk26 : List Nat := [97695463321,157322103121,242503017121,84694165921,144320805721,229501719721,8479663921,110696760721,170323400521,1881554221,146689108021,14882851621,159690405421,40885446421,185693000221,138210001021,240427097821,19405042021,164212595821,20808480421]
private def remChunk27 : List Nat := [105989394421,208206491221,46811075221,131991989221,234209086021,7807183021,92988097021,195205193821,111399872221,213616969021,124401169621,226618266421,5596210621,150403764421,102920765221,205137862021,128923360021,231140456821,70700158621,172917255421]
private def remChunk28 : List Nat := [232543895221,11521839421,96702753421,198919850221,57698861221,159915958021,219542597821,68624239321,213431793121,81625536721,226433090521,5411034721,107628131521,103203402121,205420498921,36403632721,96030272521,181211186521,62406227521,122032867321]
private def remChunk29 : List Nat := [207213781321,49404930121,109031569921,194212483921,75407524921,135034164721,220215078721,888844321,103105941121,26891439121,129108535921,90104643721,234912197521,13890141721,116107238521,3163862521,88344776521,190561873321,29166457321,114347371321]
private def remChunk30 : List Nat := [216564468121,99552791521,244360345321,75343479121,177560575921,237187215721,16165159921,101346073921,203563170721,129044490121,231261586921,10239531121,155047084921,142045787521,244262884321,23240828521,168048382321,120565383121,222782479921,1760424121]
private def remChunk31 : List Nat := [146567977921,107564085721,209781182521,18533462221,120750559021,44536057021,146753153821,5532164821,107749261621,99270154621,244077708421,23055652621,125272749421,54048250621,113674890421,198855804421,67049548021,126676187821,211857101821,93052142821]
private def remChunk32 : List Nat := [152678782621,237859696621,85461323221,230268877021,9246821221,111463918021,72460025821,217267579621,63980918821,208788472621,89983513621,234791067421,18759014821,78385654621,163566568621,31760312221,91386952021,176567866021,57762907021,117389546821]
private def remChunk33 : List Nat := [202570460821,93755254321,195972351121,119757849121,221974945921,106756551721,208973648521,132759146521,234976243321,85276147321,187493244121,111278742121,213495838921,72274849921,174491946721,53055540721,155272637521,214899277321,79058135521,181275232321]
private def remChunk34 : List Nat := [240901872121,64263555721,209071109521,40054243321,142271340121,201897979921,66056838121,168273934921,227900574721,36160258681,53196441481,61714532881,70232624281,78750715681,146895446881,198003995281,215040178081,223558269481,49161556081,66197738881]
private def remChunk35 : List Nat := [74715830281,83233921681,91752013081,159896744281,211005292681,228041475481,236559566881,7019419681,15537511081,75164150881,92200333681,100718425081,109236516481,117754607881,185899339081,237007887481,36384418981,87492967381,104529150181,113047241581]
private def remChunk36 : List Nat := [172673881381,189710064181,198228155581,206746246981,215264338381,62387013781,113495562181,130531744981,139049836381,198676476181,215712658981,224230750381,232748841781,241266933181,23383121581,74491669981,91527852781,100045944181,159672583981,176708766781]
private def remChunk37 : List Nat := [185226858181,193744949581,202263040981,1095183181,52203731581,69239914381,77758005781,137384645581,154420828381,162938919781,171457011181,179975102581,27097777981,78206326381,95242509181,103760600581,163387240381,180423423181,188941514581,197459605981]
private def remChunk38 : List Nat := [205977697381,39202434181,56238616981,64756708381,124383348181,141419530981,149937622381,158455713781,166973805181,235118536381,871022881,17907205681,26425297081,34943388481,43461479881,111606211081,162714759481,179750942281,188269033681,13872320281]
private def remChunk39 : List Nat := [30908503081,39426594481,47944685881,56462777281,124607508481,175716056881,192752239681,201270331081,39874915081,56911097881,65429189281,73947280681,82465372081,150610103281,201718651681,218754834481,227272925881,53804876581,70841059381,79359150781]
private def remChunk40 : List Nat := [87877242181,96395333581,164540064781,215648613181,232684795981,241202887381,7179534181,66806173981,83842356781,92360448181,100878539581,109396630981,177541362181,228649910581,245686093381,7627854781,24664037581,33182128981,92808768781,109844951581]
private def remChunk41 : List Nat := [118363042981,126881134381,135399225781,203543956981,54029036881,105137585281,122173768081,130691859481,190318499281,207354682081,215872773481,224390864881,232908956281,3368809081,11886900481,80031631681,131140180081,148176362881,156694454281,216321094081]
private def remChunk42 : List Nat := [233357276881,241875368281,41027739481,92136287881,109172470681,117690562081,177317201881,194353384681,202871476081,211389567481,219907658881,18739801081,69848349481,86884532281,95402623681,155029263481,172065446281,180583537681,189101629081,197619720481]
private def remChunk43 : List Nat := [44742395881,95850944281,112887127081,121405218481,181031858281,198068041081,206586132481,215104223881,223622315281,5738503681,56847052081,73883234881,82401326281,142027966081,159064148881,167582240281,176100331681,184618423081,18515640781,35551823581]
private def remChunk44 : List Nat := [44069914981,52588006381,61106097781,129250828981,180359377381,197395560181,205913651581,31516938181,48553120981,57071212381,65589303781,74107395181,142252126381,193360674781,210396857581,218914948981,57519532981,74555715781,83073807181,91591898581]
private def remChunk45 : List Nat := [100109989981,168254721181,219363269581,236399452381,244917543781]

private theorem r1_eq : extendPruned M0 5 25 33486847 true pruneRules1 [1] = r1Lit := by decide +kernel
private theorem r2_eq : extendPruned M1 7 49 562949412356095 true pruneRules2 r1Lit = r2Lit := by decide +kernel
private theorem r3_eq : extendPruned M2 2 2 0 false pruneRules3 r2Lit = r3Lit := by decide +kernel
private theorem r4_eq : extendPruned M3 23 23 82 true pruneRules4 r3Lit = r4Lit := by decide +kernel
private theorem r5_eq : extendPruned M4 19 19 3206 true pruneRules5 r4Lit = r5s0 ++ (r5s1 ++ (r5s2 ++ (r5s3 ++ (r5s4 ++ (r5s5 ++ (r5s6 ++ (r5s7))))))) := by decide +kernel
private theorem r6_s0 : extendPruned M5 29 29 6588774 true pruneRules6 r5s0 = r6s0 := by decide +kernel
private theorem r6_s1 : extendPruned M5 29 29 6588774 true pruneRules6 r5s1 = r6s1 := by decide +kernel
private theorem r6_s2 : extendPruned M5 29 29 6588774 true pruneRules6 r5s2 = r6s2 := by decide +kernel
private theorem r6_s3 : extendPruned M5 29 29 6588774 true pruneRules6 r5s3 = r6s3 := by decide +kernel
private theorem r6_s4 : extendPruned M5 29 29 6588774 true pruneRules6 r5s4 = r6s4 := by decide +kernel
private theorem r6_s5 : extendPruned M5 29 29 6588774 true pruneRules6 r5s5 = r6s5 := by decide +kernel
private theorem r6_s6 : extendPruned M5 29 29 6588774 true pruneRules6 r5s6 = r6s6 := by decide +kernel
private theorem r6_s7 : extendPruned M5 29 29 6588774 true pruneRules6 r5s7 = r6s7 := by decide +kernel
private theorem r6_rechunk : (r6s0 ++ (r6s1 ++ (r6s2 ++ (r6s3 ++ (r6s4 ++ (r6s5 ++ (r6s6 ++ (r6s7)))))))) = (remChunk0 ++ (remChunk1 ++ (remChunk2 ++ (remChunk3 ++ (remChunk4 ++ (remChunk5 ++ (remChunk6 ++ (remChunk7 ++ (remChunk8 ++ (remChunk9 ++ (remChunk10 ++ (remChunk11 ++ (remChunk12 ++ (remChunk13 ++ (remChunk14 ++ (remChunk15 ++ (remChunk16 ++ (remChunk17 ++ (remChunk18 ++ (remChunk19 ++ (remChunk20 ++ (remChunk21 ++ (remChunk22 ++ (remChunk23 ++ (remChunk24 ++ (remChunk25 ++ (remChunk26 ++ (remChunk27 ++ (remChunk28 ++ (remChunk29 ++ (remChunk30 ++ (remChunk31 ++ (remChunk32 ++ (remChunk33 ++ (remChunk34 ++ (remChunk35 ++ (remChunk36 ++ (remChunk37 ++ (remChunk38 ++ (remChunk39 ++ (remChunk40 ++ (remChunk41 ++ (remChunk42 ++ (remChunk43 ++ (remChunk44 ++ (remChunk45)))))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

private theorem computeR6_eq_allRems :
    extendPruned M5 29 29 6588774 true pruneRules6
      (extendPruned M4 19 19 3206 true pruneRules5
        (extendPruned M3 23 23 82 true pruneRules4
          (extendPruned M2 2 2 0 false pruneRules3
            (extendPruned M1 7 49 562949412356095 true pruneRules2
              (extendPruned M0 5 25 33486847 true pruneRules1 [1]))))) =
    (remChunk0 ++ (remChunk1 ++ (remChunk2 ++ (remChunk3 ++ (remChunk4 ++ (remChunk5 ++ (remChunk6 ++ (remChunk7 ++ (remChunk8 ++ (remChunk9 ++ (remChunk10 ++ (remChunk11 ++ (remChunk12 ++ (remChunk13 ++ (remChunk14 ++ (remChunk15 ++ (remChunk16 ++ (remChunk17 ++ (remChunk18 ++ (remChunk19 ++ (remChunk20 ++ (remChunk21 ++ (remChunk22 ++ (remChunk23 ++ (remChunk24 ++ (remChunk25 ++ (remChunk26 ++ (remChunk27 ++ (remChunk28 ++ (remChunk29 ++ (remChunk30 ++ (remChunk31 ++ (remChunk32 ++ (remChunk33 ++ (remChunk34 ++ (remChunk35 ++ (remChunk36 ++ (remChunk37 ++ (remChunk38 ++ (remChunk39 ++ (remChunk40 ++ (remChunk41 ++ (remChunk42 ++ (remChunk43 ++ (remChunk44 ++ (remChunk45)))))))))))))))))))))))))))))))))))))))))))))) := by
  rw [r1_eq, r2_eq, r3_eq, r4_eq, r5_eq]
  repeat rw [extendPruned_append]
  rw [r6_s0, r6_s1, r6_s2, r6_s3, r6_s4, r6_s5, r6_s6, r6_s7]
  exact r6_rechunk

private def certChunk0 : List Nat := [0x4000014e0e191bc80000100026a98c41d041,0x400006ca1d3dfa4800001000009d024e4c390006080000609131aa08c0000100001978600e68e,0x1000005383898aaa00000400034522225ec2c00001000005687476eba00002c000002d1d0aa5a000001000001bd280f8e7,0x4000002d1d47534800001000000b474c3b8e0000040004f1c13290d84000350000123c884ffd480000800001f21d1312d00000100000f48382978c,0x400003a34a49f7cc000010000170c4ceac1b0000400000166273109de000de800006f0749653100031c003cbaf312328140000100000f48387669c000004000014e181d038800001000029f13c2f88d,0x20000b0000001874efa2180036e00001b61d37e73c000670000033cd8d8d8500000400001670e30257c0000100000835149ce47,0x80020c000010736433dc60006780000338d8de01580002e00000161d2f33dc0000100000598249ed7f80002e00000161d13aac000001000008b02430c77,0x40000d560e49fe4c00053000007cc750b90d0005f800002fd0941893400001000012409cafa6180003e00000024a2664b60002b00000069008d3c70001fc0000ee34a13f9f20000f800000192829a32,0x20003d00000058d90b0d1000004000014e1838f82800ae20000571514a4796000004000061a22031674000a700017cfc240588c,0x806b8800035c51d30a15c000010000005c4cb32ad000004000037f2c29b18c0001900021efcc4a10fc800274000075d1d18b1d8000010000051c4c03aa1,0x7c000015a2238cc080000100000628247eb1280017c00003b74a0fa07a0012a000012a44c21b73,0x10001ead8b0be369,0x1300009e8d2924213000004000049027428cc40000100006ca9287df4a000004000019b4a0c15ce00001000001f18c2e23c,0x80031c00000524027546c000430000021cd810fb3,0x4000014e1844110400001004608ac750225600000400003b51d404d3e000010000059d00fe8f300028c00004b83b3040c400001000025c09cbdb7300006400014e7310fbd340000100047d78b005da4,0x10000005c4c568b680000400005c236113de8000010000053c74002b4,0x10000005c4caacaa000080000005e4f224c7800013000011e928880c6000004000031c13167650001d70001aadc3844fc3,0x29c000014f09289af20000b0000001874602e680002c00000061d14d94e0005f00000019282a918,0x100012778610f9f500000400002ab1d2a23f400001000000b4745b9b8,0x200001000008344cdbcc5000004000032e2231d5720000100001d7074ba10d80010c000001a401bec140000100000d644c5e02c00067c000033f31147f6000001000024c84c0e4f3]
private def certChunk1 : List Nat := [0x4000012e04424478000010000121875079a880036e00001b61d2da79000001000106009ca791d,0x80019c0000002132cc0d40000100001218742988c,0x2001938000000900cffba000004000186e2214612a002e100000008d8394510000f800001751d0913d8001d700000ebc38125f5,0x8001e8000000213356ad400001000000fcb0abd9600004c0000df54526d24c00001000012409c4ddaf80019c000000213100ea400001000098f86016a2d,0x8003b0000000213483124000010000c23860dc23d0000040000087132c6aec00001000004b84c45edb,0x2c0000a251d42f1f200001000193fcb103faf81629200005b83b3b460c00010000005989ca76540000040000106041ef478000250016e50c88208e0,0x100003e38606b92b80000400000ba3b1792600019c00000ce44c5711d,0x2c000002d1d34f0d60000b000000204c5ef4280036a00000da3b103b180000b000000b47431646,0x10000b4249d0ba1880002c0000008133a47400000100000c704cca50000020c0001373092edb2400001000011e83884cad8001fc00000043b1b4d980000100000df8384de33,0x100002a90752757680002c00000081335aae8000d90001160c88c6013000004001b89c31300a6800001000003dd28aada7000004000056e181ba22a00290800000413c6682d000004000158e180cbf1c00001000012409c278e7000004000016604085eae000a3000000204c0ac61,0x8d4000046b31206c5e0000b000000204c63dff,0x8000f400000062c2c1df4000010007d2609caf41300000400003d20e209dd20000b80000058746d1a30003040000c962c1aadce0000b000007947403c0f,0x400026b027406ddc0017e0000e2d424ad7ef8000040000628132334bc000ad0000056c386bae480051e00000022c12cf8c0000b000024cc882e81a,0x80049000000024f4451c60000100000eb928ff6d500000c00000df3b3689de0000b000000204c9bfd500000400001660920f7b8000ad0000056c385a26c0000040000ede220aec00092df01987c3d281d691,0x8002fc00016634a3eed060000f8000000928e421c00029c00018cb0935fb9e001e900001e94ec5adcd0000040000490270b5e30000010001a6bcb0226d8,0x80002c000001e4a406e1400001000009d024f12050000040000490273a798400001000004bc38b551a000004000012e0429ac6e00001000015a04c40c4c,0x2000010000117900f1dc580000400001d8133411e80000200000cd8ec5cdf000000400002134a114f9800001000005383811b2b,0x8002d40000008133ee5920000f8000000928c489b0000040000339131ccf60001120000089424485de,0x400002740947290c000010000063810e5bb6000254000012b0935343800001000009d024b9dd68000040000308132dbc48000bf000029cc889e833000004000bdd6361f3e3000001000009544c7885580003e00000024a1b69b400001000005bcb0436df000004000014e0e0a39ac0000b000000b47404529,0x8000ee00000763641207e0000100000e5074dedc0000004000047b1d1e4a4c00001000012dcb078c5e0000040000274090727700015a00000ad42411ddc000004000017e1802811400003000002ed2808412]
private def certChunk2 : List Nat := [0xb000001bd290d1bc8000040000224133254920000100000c204caa3880000040002ebe22220c5600001000004bcd853949000004000014e0e0c3962003d580000018b028bad,0x100000ce44d01d7e80000400000f41330a44400095000004ac245c4af,0x200043000000204ca0d4b,0x2000009d47511f6300000400001bd1d376236000010000103cb096d7c,0x40000346044885180000300005a1cece74dd,0x20035400000008ed071048000ee000007636191b240000100001ca888151a0,0x4000014d1d47f19e000010000533474ef1a60008d4000046b3137101e0012f00000008b0bd9cf000004000037e0e1721e00000100000418b00867b,0x2b4000015b0e463b820000200002ef964b7ce800000400017e4132860bc0000b00000c204c65aed000064000280b3114ab660000f800000192824bd6,0x4000018e0444300c000950000209c88ff1d400000400001472239aadc000010000044c3892703,0x1000008b024f3c850008ec0000477361991a000001000008344c58930000004000554f2c08b53c00001000061516417ace,0x6c000012a2c3e1600000010000391074abf338000dc00035b74a19984a000de800006f0744470700020c0000107090743ea0000f80000019280e526,0x800004000a1c34a3b61f4000010000053860d97eb000004000056e182d04140000b000003d04c801a30000040000274091aad0c000710000584cc407365,0x47c00018ab223f845c000010000005c4cc04e7,0x20000100000210751d7a7000004000012e043a88520003b800001d8d8e8097000004000018e042c4d140000100000c10242c182,0x100000df8391f59d8004bc00000022c13963e0000b000007947442b4d,0x4000037e0e43840a0000100005c0d28af19000000400000171320b0b80015a00000ad42474b7d,0x100000f48390b962800274000075d1d4109d8000010000005c4c4b29b,0x400000db1d49bfc00000100027de8ecf684d,0x3000001cd290d9228000040000586452f35280000100000c704cb8501000004000001713126278000010000eb309c4529d00029c000014f36068f7400001000012409c09be8,0x100087330748a66d0000040000419132002ec000ad0000056c3835000]
private def certChunk3 : List Nat := [0x800004000108e401ec38000001000014f86026fc8800004000014f1305e5980000100005538b01238a,0x4000040f2c3947dc00001000012409ce4e230000040000d7f222dc56400001000006f4740900c,0x20000d09515284de80002c0000008132f404a003230000191c741e65c,0x80003e00000064a417254001120000a2b4245772d,0x10000059c3917a8a0000040000166041f568c00001003842253c5ba1f80002c00000081302b41e0004a800002511408df4,0x20003d00000018b0e9d66000e6800088dd09359d5000001000004bc38bd111,0x80ccaa00001bc1d280410000010000aeec3884cbb80002c0000008131f7ea800001000015b860686610006700000339130bb84c0000100000c704c1caa4,0xf40001d1244d283c580002c00000061d244426007e4800000218c1a48200000400007d43b03141400002000018a4ec0a385,0x80022c00000024a3e3c0400095000004ac24c5a7a80017a0000002450b2ae200005800000092804cdd,0x470009293c8913cb500000400001130e3b11e400053000007cc74b606a80000400000841d23cab8000010002c6b04c0ba99,0x2000b300000008d909b9d8002fc00008f51d34ca0c00001000015b860758d8,0x430000021cd8fa3d90008d4000046b313a77a0000ad00063adcc45b0cf0000040009bb027164e8a0003b800001d8d852361,0x4000008f5e425924000010000121874a10a48095bc00000044516c1cc0000100000ed4742dd12,0x80000c00002264a4851340015a00000ad424c631000067c000033f312f57d0000830000041c2447eda,0x4000003f2c2e38d602c3d8000007928ad450000004000015a1d2926d4000020000089474a347c0000040005f8e2c1294640000100001f7950360dc,0x10005a0a964eede40000040001239273ba7a00017e00000bf424b1d6d,0x20050480001410ed1d7540003040000183364622a40000b000001704cfbadf000004000012f0e349c5c015340000a9a44ca271e80001600000024a20b3c0015340000a9a44c26617,0x10000059c391a40b00000400001124541fc30000ad0000056c38d4856000004000012e041a337c00001000004bc3803ee3,0x17e0000e2d424f721e000004000017e042fccc200ae3000000092873faa8001740006b893b189a400005c000042244c334fa0002b4000015b0e0b69360003d00007fbcd81e2a4,0xb000000b474784b9000004000047a0e03d7840000b000000b47406fd4]
private def certChunk4 : List Nat := [0x1000024f474a220380000800006f24524ba820000100000a08ec50487000004000323f1d0b992000001000004b84c2417d,0x1000005181127e7b00000400001060441521c015340000a9a44c5268b,0x20003d80000008d8dc07480000400000de2c30728c001120000a2b424bd152000004000154e2c248fdc0000b000001704c9150f00002c000005c131f4c340000b000001704c2cb3c,0x20000b8000005874d34fa,0x400001670e28909000095000004ac246644f000004000037e0e15382c000010000b81d0044b1e00056800002b5090d239400001000004b8101e362,0xb000001704d1514980000400000841d2e208a000010000021074adb9d00002c000005c1329e49800af60000af644ca5e5400031c00004ab1d111964000a70000053c242635300000400000574002a19200b4d00005a6cd805e4c,0x40000166042f525800001000006298cb0b528002ea00001741d25b7480005c000128244c3c22580002c00001e51d07d52c00001000186c92815ed5,0x1000000fcb0faf0000002c000095f1d3c2d1c00001000011e838cac3d00002c000005c131e89f00000100000538105ca140001703b402f913168dd0000010000053c4c54a7b,0xd4000023e2249250a000010000103ced1c5d800002c000005c1343a134000010002ed2d64aa635,0x80012e000001e4a42cdec00001000000b474e2fea000004000018e042cf2e80001b0000028cb0a536e80000800004aa1d1c0a82001bc800006f0ec5dd0800108800010891313edec0005c000123084c070dc,0xb00008dfc88cc1e6000004000031c1322d950000830000041c244485f,0x20000100000378b03f49600000400003d20e0fb7bc0000100000f253c133bf,0x8008bc000000240302fa000001000012ac7483c6e8000f600000023614404c0000100001cdd003c42d,0x100000de4ecf6a9f000004000178b132819760016a80000b50749162f80100e0000002401943e00001b0000028cb01b4df,0x10000044c74e78a200178c0000bc7362cc6720011600001164eca73d3,0x200422000042244d1e3a900000400000274a347c2200095800004a914b958a80004c000001e4a1c9bb800235000011acc46b60e,0x4000029d134a050a0003d00000058d85d49b0000d4000023e2210cc5000001000015b8603091980022c00001173607dd3e0001300000469281bf17,0x8000fa000007c1d3ba29000001000004b810b42c3800df800000021d2c54800000100000458108d3a7,0x2c00000f31d39c12c00001000005a8386252300000400001160e1443ae0005f00000019281e423,0x4000003f3b3eaa70000010000051c4cf6c5f8000b80006b19133cec14000010000005c4c9cdd4000004000016f2c26fdc8000010000adf04c733998000080004ade45188c3600003000002f9285a1f98000e600000064a086460000010001e3144c0f351]
private def certChunk5 : List Nat := [0x1000000b47527e5d,0x800000041134950b800002000013d8c50cfab000004000060f183ad9f400008000000584c78e64,0x4000027f182c493c000010000062824afbf7000004000d2db0e29596800008000004044c52ad5,0x4001684013428ac0000010000053860f5fe90000040000c501329fa3000001000001bc6048c17,0x1000001bc60e6e5c,0x1000014c04cfa5c2000004000006f18222dd400001000004583825ca1,0x1000035fc88f27bb000020000001613195dce00028800000218c046bc,0x200000016133b138400020000004584cb48660000040000106042c4b0000001000001bc60a60df000004000051f181570d000010000002044c1d6aa,0x10000060c38e3da8000020000001613380cb60000100000040ec653ad,0x1000004b810fed6600006c00000a32c37802c00008000000584c3ad03,0x400cde10632d38dc00020000002044ca88820000200000146132212e000020000002044c7b2f2000004000597f181a415c00020000002044c39d82,0x200000016132a907a0000800000008eca3b890000040007600131b3a3400001000031404c5ab2000000400001660910b7d8000ad0000056c3814d25,0x8000000584d06b6a0000800000081133faf000000100000f4838d2faa001dbc0000edf3628ef5c0000100002afc609513f0002b4000015b0e251d5600254800000213c8e87b,0x4000006f183de8560001000000018ecd74b000002000000161333178c000010000c23860c29e1000004000141f182c46220000f800000192887268000004000040013170e0c00001000001bc601dbba,0x8001e600000f23641d15000001000005a838edbae000004000003f182ac2e400001000014c04c526e6,0x1000673bc60e0f89000004000014f1335f6c400001000004bc38cbc120000400000101132151dc0000100000458107f58c0000400003081130cee3c00001000001bc6032bc4,0x22c009b275593a4ace0005900000008d8c944e00000400000171318f6e800001000019786034c1400000400000171304597c0000100002e144c08da5,0x400001460449971c000010000053810a9bd3000004000002d1d1c57fc00001000004bc245d912,0x41d812ba364862cc000010000005c4ceffd8000004000040013369b240008b0000045cd8b97f5000004000053e1820e76a0003080000040ec37b5a,0x15a00000ad4240e6b0]
private def certChunk6 : List Nat := [0x100002afc6093fe8,0x10003c7b838f115b0000040000e02272a1f6600010000076044c6145a,0x1000001bc600f1ec,0x1000004bc252029c00002c00006472236b670000010000053838a090c80017c000011a4a1b022400001000004b81050ba5,0x1000005383917e880000200000016133f7400000010088ef30ece997000004000005c113373f0c00001000014c04ccc2ca000004000053013281b340000100005c004c1f487,0x801dbe0000ede363e779a0003080000010ecf5636000004000288f0e195f5000008000000584c2f533,0x5c00015ec44d139ff00000400001160e151368000b800000b844c1a43e,0x100013cd474f2de8000004000017e18399b620000b8000005874e441a,0x1000005181110db70000040001700133ab7580003e000005d474c768380000c000092e4a2358bc000b800000b844c1590c,0x4000006f1827bef000008000000584c937fd0000040000116041990000000100005c004c25c81,0x400004001346ec70000b800000b844d0c0d600002000000161338643c00001000001bc60c1ccb0000040000166042ac8d000001000005181083e1b0002e000002e113112368000010000170c4c12581,0x1f00001f6928a0f8c,0x8002e000002e11314f3d400001000004583837f0f000004000012f0e0bfec00000100001e404c1c64b00000400000813b020eba000b8000153444c01be0,0x400000171342dbb4000010000059c3908e1a0000040000017131f07f00000200000204ec55170,0x20005c000084444cf92f000000401d61db1d36ec22000b800000b844ccf26d,0x2000b8000153444cffae1000004000014e042c25da000b800000b844c8b74c00000400000c13b209de60005c00015ec44c81895000004000031c131df90000001000a51bc607001d000004000027f1819a26c00001000005f8104f98e000004000308e18131b1e0009e800004f0740e933,0x2000b8000153444d2167a000004000012f0e25f0a20005c00015ec44c8fffa,0x4000016a0e30a6fe000b800000b844cb04e2000004000079013209d240000100000568745dc118002e000002e113141828000010000005c4c16e8f,0x80004000005c1133e5dfe00010000017044ced50780004000005c1131dfabe000080002bd844c1bfb1,0x10000063c60cc0850000040000017132b33b4000010000051c4c3d605]
private def certChunk7 : List Nat := [0x1000000fc60e36f380006200000183b29009000008000000584c7c5d0000004000003f180354d400112000008942404c39,0x2000db800006d8750c6d6000080000008113425c5400001000005f8605d253,0x80000400000103b474be800008000000584cfd7bd000004000006f183496dc00008000000584cc14cf0000040003bdf181d1c300000100006b3d641a7cd,0x100002afc6115a9c0000200000016134442f000001000006f474fc75c0000800000081133bed4c00095000025444cba9a60000200000016132dffbc00020000002044ca92d300004000001011328b72e00001000002107441071,0x1000010004d0ab860000200000016133c29d6000ba800005d074cfc1880004000000063b19aa2c000010000392c885ba5c00000400068fe1812d5d000001000001bc6004900,0,0x10000012c750ba8500000400000851d2769fc00001000004b810735690000200000146131488f400001000005a83848fb5,0x4000016604412fc00000b000000b474fa69000000400001130e2fe54a0001000000018ecb31b60002b4000015b0e2778b800008000000584c7517180000400000de2c15b24e0000880000020ec070cb,0x20c00001070e3572b0000010000d504eca19af000004003b3351d2811e80015a00000ad42437c05,0x254000012b094331bc00001014107e928e7b1d8000040000167402527740000100000df83847e6d,0x1000010004d0cd0c000004001d049273bc688000010000005c4ce0a57000094000148722375c200019f00000cfcc433da3,0x4000231f1847b7c6000130000007928e50a4000004000022c09393772000c100000018b0a42d4,0x10000005c4d01e1c,0x400002fd273b1b6600079800003c8d89e6d0000004000040013152c140000100000c10243af6e80000800003121d0da1c800001000001bc601f1f0,0x10000005c4cdb617800080000008113161c220001300004a3d2836946,0x10000000804ed0070280004c000001e4a3c5b7c000010000005c4cc190b0004480000225092797e800001000031404c823090000ec00000773615cde80000100000598102239d,0x4000018a0943a8f000001000001bc60afb44000004000001713207dd20000300000080ec5cd31,0x1000010644d0a15500000c00000734a3ce29800001000001bc609cce8000004000001713211db40000100016b588801c37,0x10000f93c60e5f7b000004000031c1335122000001000005f86090c36000004000027f1818b22c0008300004dcc241b705,0xec000007611348a89400001000001bc61195310000400000182133d937400001000009d024dc00b]
private def certChunk8 : List Nat := [0x1000005386100d9c0000200000016133f32140008b0000045c4cab9df000004000012f182325a0000950000587c24541fe,0x20000001613485d98003b000001d844cfe3ff,0xec000007611316131800001000005f810532a2,0x400000851d401d6000001000001bc60d3aa800008000000411326525400010000061044c97bcd0000d4000048f22255c0800001000001bc60686508000040000200130fc96400001000008b02413ba600004000000811301b58400008000000584c046eb000ec000007611300c2bc000010005a1004c009d1,0x1000001bc611c50f00025400003e2223f853c00020000001044cee060,0x4000006f1833c2a80000b00008dfc88bb64900002000000161327e61800001000031404c190ba,0x80000400000103b30aaf800020000001044c8a44980003e00000024a10450800001000088dc3822b9c,0x2740000897223db9cc00001000004bc38c207f000004000402f18240fe20000b80000058743c1b3,0x1000005f8610a97e000004000003f18404a8400008000000584cf901100002000000161329d71800001000004b810a47b70000200000016132342b800001000000fc606dd6b00002000000113b15615c00008000000584c54cb380000400003123b116ef000008000008044c15b7d,0x40039b25274565f0000010000053860d7307,0x10000004044ce19e3000040000010113332c0c000010000045810a8810,0x400006ca1d3f24ea000498000024874f77a500002c000002d1d0fa5f40000b000000b47436a84,0x1000005a8392453700000400007901333dd9800008000000584c9f1720000040000f8e18220b64000010000044c386428d,0x10000004044cebf1300020c0000107092ba9b800008000000584c1a237,0x80000008113466f9800008000008044cfda4e00002000000161310bc0800001000014c04c21815,0x1000009d024ee8fc,0x80608000000063b235e8a002e100000008d82d542,0x80008200000203b4897560001000000858ece7f5900000400032fe1835b18400001000004f4c4d52bb80002000001821325762c00079000003ccd804615,0x100002afc6093207000004000186e221bcdbc0000100001e404c120da,0x8000040000a76402c36900000100000c704c92a1e0000040000530131ab99800112000008942464790]
private def certChunk9 : List Nat := [0x1000000b4747997c00000400000171311b56a0003e800001f0743213d,0x10000005c4c92a840005f800002fd0922588c000010000333c603d93c800d9e000001a4009beb4000010000005c4c0504d,0x40000274093054940000100000638101985c,0x100009b7c61080b0000004000006f1841f5d20000b8000005874dac9f0000200000016131fe1e800001000001bc607966f,0x4300000434c4ef24f000004000072a222c655400001000001bc609ea1f80067c000033f3114d6740000800000044ec0769e,0x10000044844cca6fd8002cc00002cd312a2e88001120050b5542460b6d0000400000081130994ac00001000004f4c40de04,0x2000270711345b0a400008000000584cce91500000400220262c281120000010000062c7405c2c,0x2000000161341b8680001000001e844d06d1800028c0000147312ea9ec0002f000007c9289f2990000200000016131bf20a0000100002e80ec2c2e5,0x200000016133c2a6c00008000000584c9d11300000400000813b150d7c00001000004b810135fa,0x1000004b810a92b70000040001f0b0e2842180000200000714c479b70,0x1000009fc60ed2940000200000016132a9f780000100000638108ba95,0xb800000b844d0fbf600004000005c11343bdb0000b800000b844cdca2e80017400000103b3695c4000b800000b844cb32aa,0x80000400000841d3b365000008000000584cbe346000170000211113254dc00005c00015ec44c628a20000040000530130fa938000b800000b844c2b66d,0x4000037e0e49ec5c00001000001bc6122cb10002e000002e1133f9d0000008000000584cdb758800256000012a3633b0ac000b800000b844c866ec0001700002111131da32400010000017044c7360200000400084401319474a000010000062c741403b,0x80067c000033f31463fb00000100000c704ce058300004000005c113322234000a70000089024c7a16000040000a9a1132da70c000010000a6bc6088a7800004000005c1131e65b6009c9800000792855e1800004000005c1131247960001080000010ec0b566,0xb000000b4749490e0000200000016130f45fc00001000008b0243283f,0x10000045810ff5ca0000040000400133ce66c0000100005c004cb1f7b0002e000002e113206e760003e800001f0747e42800002000101511308269800001000004bc241c4f6,0x10000017044d20cfd000254000012b094300a0000b800000b844cced5b00028c0003fad312c9d900005c00015ec44c9f5d2800004000014f2c2581f80000800002e044c83db90000200000b811319fae4000b800000b844c45e17,0x400000182133efaa0000950000209c88f51a580000400000de1d339b660000100001bf07488fe780010200000043b1ccdae0002080000008ec26097,0x80004000005c113209a3a000100002a6844c764f0]
private def certChunk10 : List Nat := [0x8002e000002e11335a31c0000100045bf9007ede2,0x10000005c4c996378002e000002e113244e58000010000506c74894f7000004000029d132107ec000010016e74d285d84b00000400018913b14eb240000100005c004c0b1d0,0x8002e00008b71133e53c00000100005c004ca022b8002e000002e113212cd60002900000008c463ae0,0x1b0000028cb0e62f600000400001e51d3841a200010000017044c3bbff80004000005c1130c6e5e0003b800001d8d817cc6,0x400006ff1828bb880000100003b7c9c21d36,0x80004000116e113253d8400083000076bc3849368,0x1000098f860ff105,0x4000017e183ffa080000100001b2874a2b44,0x1000004bc24d562c000004000010604195348000010000507c602f3e4,0x4000012e043db0ac00001000005f86075d320000040001afd1318f444001120000089424091e8,0x1000014c04c8010d00000400000851d1d5fa000001000002147454a9d,0x4000890013395db8000010000079474dc6d300002000002011330aeb800001000018688894def00008000000811321205800001000001bc6051319,0x406b2e1e2c373e9000001000004bc382c7c4000670000067113099b6400001000001bc6007991,0x5800025a55946d980000010000051810eb70b0000400000f41131066ca0001880000060ec07ad4,0xba000005d475045b7000004000027f183c4cf400255000012ac74e775f00000400007901326006c00001000014c04c58d2c,0x40000c5013403de000001000001bc607434800002000000161303e1a800001000098f860035e8,0x2cc00004331d18968cc65dd00632eec4c2cc12000004000006f180786f0000010000059824157ca,0x4000141f183e21ee000010000021074d36d60000040000017133335d0000c10000060cd886d1700000400001160e0eb4e400001000006f4742d118000004000047a0e07ed8e0004000000c48ec06821,0x20006080000020ec77fa8,0x830000041c24a10f600000400001171d1f8f6400001000008b02433aac]
private def certChunk11 : List Nat := [0x8000800000081133aef9400001000001bc6091c6e80000400000c03b21b6800017e00000bf4240dd10,0x4000012e04466e00000010000005c4cdc9d70000040000017131fcff6001e800001e844c7cd8600000400000171317aba0000010000005c4c5270e,0x4000003f184462ee00020000002044cbfa3280000401caea53b2df238000010000005c4c83f2b8000800000081130b1fc8000010000b43c60114a1,0x1000004181028797,0x4000032e2236007a0009e800004f074a33f4,0x1000005181103ea8000004000016a0e2ace94000ad0000056c385b985,0x100000214750ee7000000400001660436e8c000008000000584cdb882000004000048f181ca42e00001000008004c5c07e,0x4000000811342dd8600367800000690084c0800000400003b51d1d08b000001000014c04c5f11d000004000014e04163a4400020000001044c17d9d00008000000411305307400001000005a838139bf,0x1000000fc60f5ca6000004000166b093ae8e60006f0000000874d5bd0000004000002d1d3475a4000010000045838cca34000004000002d1d2ab16000001000014c04c886aa,0x4000015a1d499b820002900000008c4d1302000004000012e133427980002c000002489cb377b000004000006f182c599c00008000000584cae67000000400003040923f28a0000100000469288de3600020c0001daf0e09e41400083000076bc381e628,0x4000027f1833b8da0006d0000003074c838b80013c0004f013b2c0cce00002000204d8ec178c5,0x20000001044cfbca4000004000056e182b752800001000007cc7476a6700000400001160e1925b4003b000001d844c4daa20000200000016130300460004380000218d808d53,0x1000004bc38e25a400002000000161337f5fc00001000031404cd4c76000004000006f1831a7440003e000005d474a530e80000400000841d117da400020000001044c42c77801ecc0000004590f203800020000001044c0556f,0x15a0000cd7424ed90f00000400001fd5932e6100000100003910746bad5,0x200029000000092857238,0x8000a400000023124e3420000b000000204c7aef7,0x10000062c88dd41400000400002a72c35f9e4000350000123c88b86318000040000036592e085000001000004b84ca54d2000004000013d3122a6d600379000000111467642,0x62400003134a41c7e6000010000037874deb9500002c00000ce13183ed60000b00000018745ffeb,0x8000bc000189b36345c0e000010008a568d8c92d380002e00000161d0ee12c00001000012dcb003781,0x80000400000841d37225600001000002107408fce]
private def certChunk12 : List Nat := [0x4000037e0e3f6b660019f00000cfcc4ae44c000004000010604238efa0000b000000204c7e36c00000400001830e1d28440000100000df8383c7ae800004003f9ad1d0d30a80000b00496b3c882038d,0x100005538b114b45800004000019431270ad00001b0000028cb0398f90000040330efe400ce648000830000041cc4097c4,0x10000059c38bcdd900000400003b51d14e8060004300000069002258f80153c00000022c05f380000c1000f4a4cd807f58,0x20004a8000025114fdc43000004000002d1d328c1c000010003f2644c59ee7,0x4000012f093dc4d200043000000204ced55d00000400041802734a1f000001000037fcb0444a4,0x590000a9acd90e6cb000004000f4a2223d50e000001000001bd280ce84,0x4000016a0e44b4c800001000061b888caa3000029c000014f0930bf520026a0000000964459f2000004000018b220d4b9a000350000084d28315ad,0x254000012b090b61c800001000012dcb02b9ac,0x20000100000e28748d6ff80100e000000240196da0000010000044c384e91580022c00000023112041a0062e800031711429818,0x10000062825127ef00004c000066354375be8000a70000053c248ef0e8002d40000008130a3dbc0010300014bdc880be07,0x830000041c38e86d000002c000002d1d271d6c0000100030f547434b03,0x1000004583871c70000004000014f1312e0a80004300000434c409b1f,0x1000fc8f0c514c7000020c00002fc09101b2c0000100003bb0c41feb0,0,0xb0001319c891853600002c0004c6722441ece00001000003d92905bb300010c000010d313f1d8c00001000004f4c4384988000a400000023104e4ae0000100000d50ec07e08,0x15a00000ad4251eb53000004000016604436bcc0003e000005d474f2f5c00000400001bd1d3ad5d00000100002578606e3c60001240001887401384520002900000039140399d,0x10000027c74cb295000004000037e0e1f58d4000010000052d2842da8,0x10000062c89232778002dc00000022c4392080000100001568c4a0b1e80063800000023b245ce800001000012409c8b87300028c0003fad312173dc0005d00000ba4ec4bb77,0x2c000002d1d2a741e0004700000008d89d39b000004000003f2c1c903c0000b000000b4745fa88,0x4bc000071b2c26b0900000100000c1024894590000040004e77131718f80000100000c102444aa9]
private def certChunk13 : List Nat := [0x4000263e182f7044000010000d7e44cb10368004a800004a9131d1ace000de800006f07468f1b,0x1ac00000d71344e9300011200000894250cb7280000400000f64a4135d8000830000041c24f4ef10000040000490271d290400001000004b84c69b0d,0x1000009d0251deb180067c000033f3124d9dc00001000004b84c45112,0x10000cc3564ebb4980000400002541d309cfe000010000021074931e80000f800001751d1d399c00001000231d09c3fe09,0x200001001109ad150af0b000004000095e184086e0000010000027c74c33dd00000400003793b15a9a20019f00000cfcc42a009,0x20012a000012a44ccdd40000004000016a0e317afa00019000001c928926b780031c00000044513138c00001000008b0241ae26,0x1000c86809d0f551000004000095e183818c0000010005417860b81fb00000400017e413108df400001000000b4740f352,0x20006f00000010ece93bc000170003cf59133078020000f8000000928be86b000004000014e042decb40000b000001704c4c232,0x80002c00000061d4803960003d00000018b1001ef8003b600000064a1951c4000010003aab04c48f6e,0x80067c000033f3147d16c0000100468fa04c10ea6,0xb000001704d18645,0x4000db2e1828e5940004f0001436d008b73c000004000012e1314a19a000ba800005d0740ea3c,0x1000011e83925918000004000016f2c41eee8000010000029514e758d80003e00000064a3495c800001000005a8389769500002c000005c131de2080000b000001704c33a9a,0x40000274092636e20002900000008c42bc89,0x400002cd1d3672440000b000000b474bf2ae8000e600000064a1a71d80000100000cb8885f7750000040000017130e93740000b000000b4740dab4,0x100000c9d00dc23e000004000012f0931d3900009d0000225c8882e4c000004002d5681319575400001000000b474452ae,0x40000017134770180000100000449151d5ce8010880001089133f628c0004300000434c42c8e2,0x200af60000af644d02e5800036400045832231f50e0006d0000003074ab9200000040000ede2220fd580000100000458382c6a7,0x1000005bcb0a01a580002e00000161d1c8da000001000004bc38681de000004000022c090f28620038900001c4cc40d73e,0x1000005386126e060005f8000d9dd0931e340000830000041cc4b717480000400000841d1844f0000430000021cd80557f]
private def certChunk14 : List Nat := [0x10000051c8915ecb000004000017e1842b5560002e0001ac644cf070100000400007a51d2d9bea000010000045c747e674000004000014d1d1eb2a6000bf000023d4741f2f0,0x80017c00000064a3be1860009e80000278ece1eba8017d000000023b35f4c00000100000c1024690960000040000017130a8bd200001000005b8b00d20e,0x568000335d0948367c0005c0000af644c9c0578001bc00000021d09f670000950000587c241a45e,0x2005e680002f30c50ef2800007c000004a221776740000b000001704c599320001f000003e14f0c4cd40000100001ca8882d7390000bc00002f14f0999a00000b000001704c21093,0x10000051810ce7258000a40000002311b78900015a0000cd742408048,0x170000627913434088000d90001160c88dcd770001fc0097ba44f1e646c0002e002cafa44c3696d0000b80004a091307fd9800001000011e83811682,0x2e000005184cc63d80000040002b7c132b7a5a0000100000210749cf0c80000400000841d0fe41a000010000021074324cd,0x4000014e18351e5c00001000004b84c91f8d,0x2e000128244d1876380003e00000064a45ab5400001000008b024f3d8f80001600000024a27bf860002900000008c49cf33,0x1000008b0250f15c000004000065e183f116c0000b000000b474dd8d30001700001089132eecbc0000b000000b4740efed,0x2c0000017592f4194000010000392c88a422900000400000db1d1e09a20006f000000087463e5c00020c00001070e1127660001980000029283e9838000a40000002310f7f38000a70000632c2439d59,0x2c000030813364db60000b000000204c4c87780028c00000081312865400001000024c84c0e187,0x670000033913345caa0002f00000019287dc4e00042c00002173b1e51aa0009e800004f07419cbf,0x2710000c3558cbd4cf000004000016a0e22251400001000004bc3868c87,0x20024f80000008b0dfdc98000040000298132fccf000053000007cc74be9f1000004000017e0420016000001000039107406294,0x80002c0000008132df8700006f000006f4743f4c3,0x800276000013a3648546400001000004bc38754ca0000040000146041869bc000010000127928096bc,0x1d0000eabd149a0b0,0x2c000002d1d1d51c4000950000587c2418f3e,0x6fc0000df93b18b5f80000100000628243fe3e00010c000010d31049b3a00053000537ccc40037c]
private def certChunk15 : List Nat := [0x1000004b84d1d92380001600000024a441f080000100000df8388bed100000400003d20e0934780002900001f1114143d7,0x20008b000008b44d1593480010c00000081329fa960000b00000018749e23980000400000f4132511b200001000007604c8a61d80000400001d8130c778a000ad0000056cc41b2d2,0x20000b00000794750c02e80002e00000161d18891c00001000088d0744352b,0x80000400000841d4361300003e000005d474b488d80010e0000086361cd3920000100000210746f6db80010c0000008131811c400001000005687436326,0x400001670e3f22f0001d700000ebc38ea2328000040000ade402c077800001000009d024a0e550000040000ae22225696e00001000003d04c0aa2d,0x10000baa874398ab,0x40000e022742baa40003b000001dcd8e3acb00000400007d43b264a920006b000000084c8b1df0000040003acc271bcd1c0000100001568c4501d5,0x40000146041cb75800079000003ccd86fabb0000040000e5b1310ee60000ad0000056c38271b6,0x100000aac752722300000400001830e1e95d6000010000a79d003d893,0x100015eb074ded74800d9c00000024026c5500025500021d0c3883c7d00000400001d74a17af98000b5000005ad143e3d0,0x20000b0000001874e1fd080062600003121d29555a000b300000b34c43d0b00000040007412130efd4c0012f00001c6cb02ee8a,0x830000041c3924a14000004000018a0944aa64000010000063810f1bf4000004000037e0e356fa8000830000041c246b57300000400022341d0b2f26085b100042d8cc42aa84,0x2000010000021074db3fe00000400003d20e197a20000010000af488805eca,0x2000370000001929158f6,0x800004f631076a08000bf000029cc8814577,0x400001160e481e8a000c900001f6d290be5600000c00002a74a3b2e5c0000100000538108b1aa000004000055a3113acdc00001000004581021f3b,0x202ba780000079288269b00002c000002d1d0c29e8000a70000053c2401eec,0x80179a0000bcc313c59620005900000008d8a13f1000004000001713174118000ad00017fdc381b562,0x100000cb888ccd3500002c000237f222fac40000010000005c4cbac6100000400000171323b65400001001ce1bc4c8847b00000400082f21d2073600000200000714c439762,0x8001b4000000c1d2cc5ac001d700000ebc38acfde]
private def certChunk16 : List Nat := [0xc00000734a4872f40000100000adc38ccb06000004000016a0e2351c0000010000005c4c82f2d80002e00000161d03d224000530000029c4c0d99e,0x10000c7b888e0dd700000400001660927e1a8000010068a8fd289b45900010c000008736262bca0000100000950746e1300000040000116041956ca00001000002107416297,0x10000005c4c860be000004000065e1818210000001000005386025592,0x10002b5c88911ee78000040013ece4043298c000010000005c4ce4b048000a4000000231223eac00001000006282462473,0x4230000211c39182b8000004000004b1d43a12c000bf0000f4bc89062b600029c000014f093fe81e000f9800007c874ed9748002b4000015b31340720000020000b715144fb52000004000001713057488000a70000053cd800a67,0x1000010644d26c750001ac00000d713457f240000100000ed474c0d5000000400000274a03653c0000b000000b474016e8,0x20c0012deb314647700011f00003e38890ea85,0x80000400000841d3f8728000010000060c3828650,0x10000045838396d3,0x20001900000ad0c4f278800000400011172c2bc9d4000830000041c2446e8c80002c0006b835909d1d0000010000053810261140000040001d8b4506f64600001000033397802450,0x80037800029a21d3afb70000010000044c38c13700000040000166091a5c34000650001a3cd1444b7f,0x80011c0000002363e81120000f8000000928697ed000004000013d3114c8ec00001000025c09c51df30000040008a5e360a00e000001000000b47425083,0x4000b92a0e402eba002b4000000084cedf9e0005f800002fd0939a8d8000010000015d00d5a1080000400002d41d20bc0c00001000004b81078aae80002c000095f1d14d20200184000000084c44fca80037a00001bc1d0eebaa00001000008b04c1adfc,0x80179a0000bcc31412b4e0000b0000001874f869e000234000011b4a3212b40000100000d644c93029000004000012f0e18e4e00000100000c102456212,0x10000392c8900f820017d00000be93b30058a0014780000008b0addfa00002c000005c130e8de60008300000069001d2a1,0x8001b4000000c3b46df4000001000005f860eea3700000400052832730d2040000100007c2c38a1fd0001088000108913186c6c0000b000001704c4c3f280020000000024f06c1cc0000b000001704c116f9,0x800a4a000000e453d6718000ba000005d474f555e000004000012e13305574000ba000005d47426f6280002c00000061d082b14000010000060c3800aaf,0x100007b0c88eecc980002e00000161d3b1f7000019000003ed28e2c54000298000014d31184e380062400003124ec430af,0x2c000005c13404c34000830000041c24eac4f00000400005f53b361a7000001000012dcb0476c480000400000841d07cd300000100034d39501c240,0x800004000008e363629da000ba800005d074b9e9f80000400000de2c1dc0be000ba800005d074625ee]
private def certChunk17 : List Nat := [0x29c000014f094267fe0000f8000000928f961700002c000005c13382010000010000197860b5fe900020c000cbab0917df6000001000061b88847d69000004000016a0e0fc55000001000077504c22e2a80003e00000024a06e508002c30000161d14040ac,0x4000425813348e3c000a70000053c24c3229800a4a000000e452380c40000b000001704c7aaf3,0x10000005c4cb6010000004000002d1d0f352c00001000000b47407c7d,0x1000001cd29174990000040000017133f5214000010000029514ce644000298000014d312e30640000b000003cc74930df0000040000017131ee9d800001000012409c656ee00020c000010709193d80000010000005c4c4934b,0x400003d20e495af20000b00000018751dae3000004000047a0e38f91a008a180004508d8bca47000004000e0e24a29739c000ba000005d4745610d000004000014604108c340011f000062ac881af8c,0x400022341d47060e0005f00000edd2919a71000004000018a094448340000100001ca8889a6ff802bd80002bd9132567fc0000100001f50ec8710480002e00000161d16a43800001000077504c52070,0x100011ab874abb4b00048c00006d32c108dc00000100000c102434eb5,0x10000005c4cb7cee800004000038a1d07371a0029280000039140b5a9,0x8010880001089134577ca0000100002a78b0cbaa8800a4a000000e452593b80006d0000036d1459e38,0x100000cd4c5174740000040001dd4133d646600422000042244ce37bf00002c000002d1d353dca0189e000189e44c27700,0x200539000029cd1402fb4,0x2c000005c1349919c0005c0000af644c6e163,0x402147084f42c07c00001000000fced070c90000ec0000077362999800000100000628247f50980027800000061d1c95ea000010000053c4c1dea8,0xb000001704cf735200006c000012a2c27f0d400001000012409c34bd400007c000004a22036bf20000100000fa87401f32,0x1030000ea28891179d0000040001dd413169908000ad0000056c3848034,0x40010960273484880002e000128244cc8a2d80013c00000024024ad84015340000a9a44c5d91080055600000025e16d28000001001a9ae04c2d34a,0x3040000305314629e80000b000000b474b1abe000004000072a220848e0000ad0000056c3817785,0x1000000b474ea1130005f800038b50939381c000010000045810b20cd000004000017e041f8e0c00001000005a8386e5d4,0x56800002b50945e060000010000053c4d0949f80002c00000061d3e27f200049000005d074d5be080002c00000104f2db3ee0000b00000018748874f0000040018e7b4a04b2c800001000011e83801335,0x2000010000053cb043bbd0000040026e4e180f98aa0000b80000058743b22c]
private def certChunk18 : List Nat := [0x80000400000841d487340000a600000534c4ec67b0000040002c4f223132f00000100002f18741ec01,0x10000147cc4fd3240000040000116043918be0000b0000079474ce21700000400000574032d01c00049000046bc881894e,0x40000335314688e00000100000c704ceaa7200000400003373b3196680000b00000794749857b8005ca0000172312079580000b00011608885e40900000400001062c06144c0000100000cd4c402e80,0x40000bf2224532a40000100000a3c750be25801c3e000001a403f719603a4d800000c928f9fc20000040000116042847420008b0000045cd858207800004000011a4a13adb400001000005bcb0352c2,0x200001000002f13d15d01000448000022509414bc20000100001b3900f184880025c0000002403afd020000b00000669285ea27,0x400004120949d33c000010000060c3911c4c8001bc00000021d3327dc00001000098f860683ae,0x20004b8000007928f26460005f800002fd09352b440001f0003cbad500a2f9,0x1000000b474e56ed0000040000017132e93a4000530000029c4c7a42900000400017e4131943d0000010000005c4c34cc3,0x100000418b11758c00000400022370e2d7276001e900000010749828c80017400000023b134018000010000005c4c349fe,0x2000010000037875006db80002c00000061d35fc00000010000005c4cb206e80000400000de1d2bce140000100001868887a1a480000400000de1d1d01a0000f9000007cc742f8c9,0x4000003f2c3a8ff8000010000045810df4c100029c00103a309367c6c00001000005f860cd87180002c00001e51d2f5d9000001000007cc744f683,0x100000c1024b85170005f800002fd091b57d8000010000005c4c1165f,0x1000230d838d4a180000040000970271e512a0005900000008d86e8cb0000ec00058f7221a1cb4000710000038d3c34994,0x6400003b74a455e7c0004f0002d84cc4aee2e000004000017e042b3c900008b000011644c8fa0f800256000012a361762920006f00000020ec485b800006c00000a32c0b5f320019c0002f7a44c1f33f,0x950000209c8909bcb0000040000166093e9460000010000005c4cc79fe0000040004f1c131f0af0000010000012c742e560,0x95000004acd9266138008bc000000240423f440000100000e8d28ce0ab00000400001130e26d8e000001000681a874490e1000004000001713062a0400001000010644c0c127,0x2000ec000000084c88b060002b4000015b0e1bfcd800095000004ac24518b700025400008272213585c0000100000f483827f87,0x80000400000924f3290be000010004b2204c747748009c600004e23119e4a600172800005c8c42b637,0x2c000002d1d3dca400000100003bb0c4d45c100002c000002d1d22582e000ad0000056cc460179,0x1000006282497a0a000004000002d1d1d5fe60000f80000019285b601]
private def certChunk19 : List Nat := [0x800004000012f36417ed000001000009d024eecde80022c0000117362883a8000010001dfdcc49959a000004000032e221d26cc0000b000116088862b6600002c0000826221478cc00001000005f8103759a8000dc00000064a07761209a5c80000858ec0d1d1,0x1000008b024d06b780002c00000061d2d011c00001000009d02487ae3000004000037f2c15e0a800025000099cd14546dd80037a00000de3b05624e0007a000000084c112f1,0x4000015a1d49c59800010000083049cce1b000006400e393731222d4c000830000041c246e8c1,0x80000800001b61d444c0a00184000000084cf58a500000400003591338d594000010000133d28cfdbd000004000017e4012a82400001009e05584c2aef2,0x1000048e49cd61dd,0x1000004bd50cd91280012e000001e4a26533a0000100000210747461780000400000841d1bfb0c00001000006f47441ca9,0x4000016f2c47694c00001000004bc3903ea0000004000014e043bab8c0015a0000cd742449d1a,0x4000018b223d66440004f0000027cc4db5790001940000195312603dc0000100000cd4c49664b,0x41c00008391344ce90000010000021474a3a5100000400007cf2c152810000010008f2786010d51,0x1000014f860c9ec080000400002981326b85e000ad0000056cc4801d200047c00018ab22157db60001f0001b10cec32d5a,0x1000000b474b1b9900044800028ad092bc0580000100026ec09c66ebc,0x94000282f2248533800001000008b024d889c00000400022370e325ebe002050000102cd8c4969,0x20000b000000204d223670002b4000015b0e2ffb5000001000035f8609a55e000004000037e0e21d03c0000100000c10247c3d900020c00001070e0f06780000b000007604c2be86,0x8008bc000000240192a9400001000003dd28548750000040003117130a075e00182000018244c1bfd6,0x100003124ed13826000004000015a1d3ea89e000010000053c4cebf6a0000040000335312f1a7c000010000121874b7601000004000012f092dc84600005800000092879ef9,0x100000c704cb186c801cea000004a312803040017e00000bf42433dae,0x80006c00001122c46cc8e0000100000c204cd4fba00002c000237f2230e5d200182000018244cb980a000004000018a092378800003e000005d47480af9,0x2000013d8c4c7b7480000400000f41325bca400001000005381088677,0x1e900000f4cecd3c708001ac00000021312998a000010000103cb036ae0,0x254000082722489694000010000045838b67ef000254000012b091d26380000b00080abc8845612]
private def certChunk20 : List Nat := [0x8004f2000013c3b1fc0ca00001000007604c7142b00002c000002d1d187ff40000b000000b47458ee2,0x1000000b4750cc04000004000002d1d290f0a01686000000087489872000004000012f091f40ac00001000000b4745fb53,0x2000430000006900c6f06,0x400001460439d3bc000010007531cb04f4200000040109c172c11e2060000b000000204c426508686c6000028e2c0f685c0019c00000ce44c1001d,0x20000100001d7164993b680000400003c813172c7800255000012ac7428bb5,0x4000016a0e26725c000c10000060cd891a9f,0x100000458110c95b80001600000024a3e60640019c00000ce44c88c000000040000335311da7b200001000002107471eab80007c00000064a165cfc0000100001f50ec3dee4,0x29c00018cb091d85e60000b000000204c34f18,0x1000012409d037d4000004000037f2c357c34000ad0000056c38754bc000080000014627197e70000010000045c7408d5b,0x10000c4fc750afd50000040000add313b6cd00006500000654c4ad0da,0xb00008698891427900000400003391341487400001000000b4750312380000800001f21d3a47a400001000004b84cdb2bd00000400064ff1d2b3b0a001e900001e94ec2d8b4,0x20000580000009290672c00000400003353100e3aa00001000008904c00d39,0x80000400018cf3137c0e00000b0001319c889bd2a000004000015a1d1f559c00001006525684c50c3c,0x80000400001d81337fd62000b5000000204ca3eca,0x3e000005d474dee4e,0x20000100000378b10e8518000a4000000e45401ba0000010000059810a591980010c0000008131aa3ca0001f00000019280833a,0x20008b000008b44cb5d1a000004000012f361f8480000010005bb204c6455d,0x40000274093a1b82000838000041874be39500002c00002ab1d22448200001000008344c55a4a,0x20073a80000128c51a459000004000002d1d0436ea0000f80000019280a66b,0x1d70001aadc38b9c13000004000055a31098a9c0002b000b3ca9001f2b3]
private def certChunk21 : List Nat := [0x8002cc000000e4549a4040011f000062ac88d3efb000004001bb50270c888000001000018dd28036af,0x20001f000007a0ed113fb000298000014d3120b8e40000100000598105554d00006c000007a2c0efc9c0008b000008b44c38db7,0xf800001751d309b4800001000004bc385b98c8000040000e1e400849b80001f00000238880d3ae,0x6500000654c4ba67a000004000011604232aea000ba800005d0746ec6f,0x1000012409cf3591800004000541636325e220005d00000008ec5b9eb80003e00000024a1575a800001000006b4c42055c,0x200005800000092828009,0x80000400001e62c349f8000001000004583849eeb00000400001e51d10446c000ad0000056c3827adb,0x100005538b07b1ad,0x10000045810bfaad00000400022370e10cea40000100001218741cffb,0x1000011e838c5fee0000040000166092d5430000ba000005d47487c8c80004c00000064a19842000001000048e49c21c85,0x4000014713234fe000001000012409c42a14,0x80000400000841d112ba2000130000001928051e4,0x400088421328a62400001000010644c7575f00000404031502718d79e000010000059d00554d7,0x40000017134a1c00000010000053810e6e6e00019400001953138a27c00001000005386024e7e,0x20002080000020ed027e4000004000006f18201df4000010000059824498d8,0x11f000062ac88f9161000004000072a22189f80000c700000c74c41833b,0x4000037e0e41e5380000100001e404ca3b1400067000006711309f1fa0000800000008ec1e4fc,0x8000000584ce3720,0x4000006f182fc9b000001000014f8607c60c,0x1120000089424f316c00020c00001070920a60400001000000b4745428b00017400000bb3b14e04c0000100003d8cd810c0b]
private def certChunk22 : List Nat := [0x1000068b4c51ccbc000004000014e0e3b0ffc00001000014c04cac0bc000004000042f1819f6ac001e90000f484ec1b617,0x100000f48390b1bd000004000597f1833716000008000000584ca35eb00002000000161326794c00001000009fc60516c800047c00018ab22123b3c0000100000598242042d,0x10000103663327ec80000100000bf49ca51ae8000f400000062c2435740011f000062ac888f0a60000040000335311576e8000010000005c4c1a691,0x40000002013b46201400001000006f474a738500000400000cf180f72ee0002080000080ec2ebf9,0x1e400000f33639f32c00001000001bc60b14c2000004000032e220a08c8000010000027c741cc10,0x20d4000106b3646ac6c00001000001bc60f90b9800b300000b31133cdd24000010000005c4cde2b900000c00012434a19ec78000a70000053c2412517,0x1000000fc60f494900075c00003af0e0b91f000001000001bc6000360,0x8007a000007a11339e8f0000010000005c4cb892700002c000237f222b567e00010000004044c4a2be00000400031ee220aa95400001000024f4741b2c0,0x40001f0b0e39251800029000003dd2875526,0x800004000040f2c3c6f4c00001000009fc60c9e59,0x400005301344eb4600001000002107457516,0x20000b00000794751ecd1000004000014e1836cf8000001000001bc60d47210000800000041131c0b380015a0000cd74246e03400000400004001310b7e80000100000598102e94b,0x1000004b84cec35c000004000022c093a9c0c00008000000584c8b2f10000400000ec1131119a400001000001bc603d114,0x20000001044d21a910000200000016133767280008300004dcc24b45490000200000016131c75d00000b000000b4741b9d600000400002740903f5140000b000000b474064cb,0x4000033531358ba800001000000b474ccdc280004200000043b30b24000008000004044c894ef,0x2000de800006f0750ee0300002000001011342e31600001000004bcd89ad6b,0x10000002044c5fe1800002000001011313ccc000001000014f86028fdf,0x10000061044d1a85880002e00000161d41fb7c000010000051c88834c100000400003d20e1da1500015a0000cd742442c40800814000040b360ba8cc00001000001bc6026c72,0x1000014c04cf93830002e000002e1132e6f7c000b800000b844c9a48f0000040001700132599340000100000a3cb052bdc0002e000002e11312bf3c0011f0003f57c882d186,0xb00000e2874fa7c900004000005c11314f79000008000000584c0045d]
private def certChunk23 : List Nat := [0x4480000225093d0af800008000000584cb68bf80004200000103b24699400001000014c04c25c58,0x2e000002e1133060e0000010000051810c02a40002e000002e1132bd800000010000051810745b100004000005c11300b39800010000017044c029a6,0xb800022dc44ccab2700000400017001329bd62000010000045c7479365,0x20000b0000001875181ee00020c00001070e3deab4000a70000053c24db8bf00000400005c313229ec4000010000f93c6020880,0x2e000002e1133a944400008000000584cc87f3000004000006f18224bb80000800002e044c391df00000400001160e05f98400001002c553c6013338,0x40001700133b4cc800255000012ac38b83480002e000002e1132941400000100000638104b861,0x2000b800000b844d15f2b000004000006f18148b8000112000008942429094,0xec0005bbb3644d88400001000045709cd85830000040000017131e85bc00001000004b84c5408c,0x10000005c4d1fe61000004000079013405ae800001000010004c8d3f78002e000002e11306a0740000100005c004c14587000004000012f0e044fc20008080000020ec0dfce,0x4000001713470162000b800000b844cf61ac8001700002111133c769600010000017044cbb55600095400004ab0e15e56c00001000001bc600cf01,0x2c00002ab1d3574de0000800002e044c18df2,0x200002000007c87520451000004000001713322b60000010000123c607aebd,0x83000076bc38f5ae3000004002a680131f5768001d70001aadc381f56f,0x8002e000002e1132cb30e00010000017044c64fd1000004000012e04175d82000b800000b844c314af,0x830000041c390f25a0000040000c501329485c0000100000df8387de6d80018200000063b0e8cc00000100000598240672e,0x8000000411340d3b000008000000584cf9b0c000080000004113392f5000020000001044cde3a480002000000023b34bc8800001000005a838aa369000020000001613096370001120000a2b42405384,0x80000004113295a1800008000004044c5a072000004000bc3e181351e40000100001e404c315bc00008000000411304ecf8000950000587c240ba80,0x4000003f1830df1c00020000001044cbc714,0x10000103cb1041c800022c00001171335a7e400001006613bc608b2660000040000335311cf60800001000005a8380d328,0x2000000161337d9de0000100004a804cc96e80000040000c50132593700015a0000cd7424472e9]
private def certChunk24 : List Nat := [0x2b4000015a11330b62e00001000002107488e640000040003e6e3617c5b0000010000021cc44607b80000400000841d0594b20003d00000018b0132cb,0x40000cdf2c48b944000010000a6bc610d1928000040000200133a3b7000008000000584c77224000004002799f1812208400008000000584c3c121,0x1000003b044cff07b8000040002cc0131cf6ac00020000001044c5c8b30000200000101130a2d5c00008000000584c1a1c2,0x8000000584d208980000040000274093d47800000200000204ecc8da9000004000006f180c90fc00010000076044c19e22,0x100000c704ce87cd00000400004001307c81400001002d652c7414607,0x800007a044d04d0f0000200000016133e05ee0000100000040ecf47618001bc00000021d258e1800001000001bc606e76e00020c0000107361b370800020000002044c345df,0x8016840000b431d49904c000010000053860bbb19000004000012e042d1fa0000010000053838365fa0000400000101130987340000b0000191c881c287,0x29c000014f0936067000008000000584c57fa2000004000015a1d10486800001000009d0243e8bb,0x40000106044624e400001000001bc60fb482000004000053e182405fc00020000002044c46b63000020002aa711304fb900000100001e404c0c76a,0x10000053c4ce8188000004000018e0425a6b400001000006f474886d0,0x400006ff183e6e9c00008000000584cd2b59800004000038a1d1c898c0000100002fcc740242e,0x80002000000023b42c63c00008000000584c8f203,0x4000042f184800d8000010000005c4cfc2670000040000166043eb8f80000100000f48389aeb780008000000811323b7fc00001000000fc604c3f280004c000001e4a10530c000010000005c4c3318100000400000171307b8a80000100001ca8881d6b2,0x1000004b84d1aa4f0000040000c501335eaa8000010000062824d67c180010e00000863627c77800095000004acd8927f880002200000083b0da4980000200043468c41d82700000400001160e05ad20000010000005c4c11b0e,0xb000000b4750d89d000004000017e0436344c00001000014c04ca97ee00075c00003af0e280aec0000b000000b4749827e8000ac0000002401728c40000100007b0c8839de0,0x10000ab7cb124adf00000400020fe40477770000010000005c4d040610000040000c501333888c00001000001bc60af56a800080000008113265a6400001000009d0247589500020c00001070910f85800001000001bc60417bc,0x100068d1cb0c8dd600038800001c53131891600020000002044cb1edf8000040000806400fd6060000100000b50741e7a4,0x40000146043cf7d4000010000f93c60eedb400000400003d20e3b3f4c00001000009fc60ea98e800670000067113324e560000b0000001874c2f170002e800001751d27ecbe000010000062c749ba2c80017c0003aa34a2331000017e00000bf4244e496,0x200008000025c4ed077a800000400012e7313b8820000010000445cb0bc7ea80004c000000a4a11eaa00000100000c704c336bf,0xd4000048f2239532c00001000010004cd97e1000004000006f182be46000079000003ccd88335d]
private def certChunk25 : List Nat := [0x4000006f1835f7940006b0000035c4c1f7d100000400000873105da1a000bf000023d47411b0a,0x1000008b024d9caf000004000018e043180dc000050000002cd828994,0x100000374750b9ec000004000014722418240000050000223c74ebb3700000400000dd1d346ba8000010000044c388bd8b00000400000dd1d1b98940000f0000025c746df4200000400000dd1d157f9c0000100000458101299f,0x17e00000bf424efa9e8004a800004a913299948000010000005c4c50946,0xf0000025c751149b800016000000a36375100000010000037474d94e40001ac00000d7311058dc0000100001e9c6028230,0x14000000b361fff82000010000053c4c4ad89,0x100001e9cd91484700001400000de1d287e1c00002000026e874151a8,0x4000059913421d5e0001980000008d8f82af800f8a00007c44532c80a00005000000213cbb10400000800002ee1d1d42620000f0000025c743b4ba,0x20000580000028d92278900000400000dd1d1aa756000b300000008d83be7f00003c00000971d0c7d340000100088098b010e9b,0x2c000005c132cf964000010000059810568260002b4000015b0e08ab0c0002e000128244c0c6be,0x10000e63860e0f2f00002c000237f2236eab4000010000059c38bcf6a800004000014f1329f45000001000004b8107f931,0x4000037e0e3a5fd60000580000028d86d0840004480000225090a1a880000100031808741f3de80003c00000971d0399fc00095000004ac2404b09,0x40000bc71834c7c6000010576a8f90008f99,0x80000400000dd1d4048cc0000100000b35149ca110001ac00000d7312601e00000100000f483878b8a80000400000dd1d160c520000100000378b00f31d,0x50000002cd924f39000014000088f1d43f3e400001000012409cbab1400000400000171327980c00001000008b0249a73f000004000044c1d24ad020002e0029c9e44c37863,0x1000000ccd90ecf900020c00001070929a8a80000100002f69148e844000004000016a0e21ac2400001000555b860052e6,0xf0000025c75170b8000004000044c1d29dd14000830000041c3896af9,0x4000014e04222af400002000026e87450bce00000400000dd1d0fd6600000100000c704c19b76,0x30400006091345fd10000010000056874bff610000040000bc7182448c60000f0000025c7430fe4,0x100017e38b0ccd5080000400003c8132a34f4000a70000632c24a2acf00075c00003af0e11ba5c000a700075bfc243c61480027a000013c1d08bfe20000b000000204c0b4dd]
private def certChunk26 : List Nat := [0x50000002cd8dd525000014000000b36307ba6000010000053c4c7608900095400004ab0e11b2b8000050000002cd842bc9,0x800016000000a3643edb4000010000045c60d68230000040000116042eebac00001000011307491b84,0x80000400001d8132436fc00001000016644c637d2000014000000b36135be40000100000418102634400000400007b21d04ccc800001000018249c050f5,0x4000014718392028000010000059824d29de00001400000de1d300c7000001000005383892a59,0x4000154a1d48eefa0000100002a78b0e238e00000400005e6362945b00000b00008dfc888b24800000400000851d1d4914000010026bdbcb05ae2f000004000015a1d11fca800001000109604c0456e,0x10003773860a6f898000040002ac71d05d2c000079000008f88808dd1,0x14c00000a7134263600000200000bb875023e50000040000147133a4b820098d00004c6c74babd800000400001830e2cd588000010000005c4c82d5e800016000000a362040ee0000f0000025c74691ef,0xf0000025c74d68d7,0x400000851d25914a0000580000028d862bef,0x400000dd1d3ee784000050000223c74d038f00022c00001171317703000020000001044c5c14200003c00000971d0d0eec00001001201404c17d3f,0x8000040002cc01343a5960000f0000025c750cdbc00014400001162c3911ee0205a80008168c4967b80000200000101131e03c400001000004b84c432aa80012a0000002310b9cf000008000000584c04644,0x800016000000a363ac670000010000110c749abae,0x80000400000de1d3dd42c00001000014c04cc29e400000400001830e305e580000100000418b07fe73,0x20005300000008c49ec0c00000400000dd1d0fe9a800001000004bc6010522,0x400007901338cd0a00008000008044c6583080000400000dd1d0eb5160000100000374742d431,0x4000022c09307ccc000010000053838a1d4280000400000dd1d1abc4c00001000014c04c35acf,0x4000012e134770e20000100000058606f2cc00002000000161309efc800008000000584c0d123,0x80004000005c1133a96fc0000100005c004c928c3,0x1000011e838fbb3280004000005c11324a348000010000005c4c7535a,0x20000580000028d836d0c]
private def certChunk27 : List Nat := [0x20c0000107092bf9e000001000010004c9b90900000400001160e14d9e8000010001c0404c40337,0xf0000025c7527de000095400004ab0e317dd400001000005f860a14ea00000800017521d1ff0b000001000014c04c40421,0x4000037e0e2602b40000100000214746605e000008000007d1d1885be00001000003586052d3380002000001821311f6ba0000f0000025c74228e1,0x1000009fc60ce62700000400001660928369c00001000e8098388835f000004000027f181faf7e0000100000374740fb6d,0x400000dd1d361c66000010000005860a7ac6,0x20000001044d13ff200000400000294f205e6c00020000001044c124ba,0xa70000632c24c0ddf80000400000dd1d2c9a0e00005000001f074ad62f000004000027f182829380000100000538609cd7600008000000411324544000020000001044c66f90,0x8000000584d1560700112000008911332f4f6000010000005860b0fb2000568000335d0920a00400010000044844c761a200008000000411304b0f00000f0000025c740020e,0x20000580000028d8c487e000004000044c1d2d538e000010000053c4c57592,0x3c00000971d2a6f0800001000006f83872ee6000004000032e220d654400001000004b810053db,0x200000bb874ddb56000080000008113133a960000f0000097074097c7,0x4000044c1d2037200000200000bb8743ab6b,0x10000005c4cee9b5,0x1000004b84d194ce0000040000017133de6ba0000800004a844c74b390000040000790130cab7a0000f0000025c7404286,0x10000113074d96cc000004000018a0929a34800001000004bc247b8de000004000044c1d1e4b3200005000001f0741dc140000200004221130337b400008000250444c03492,0x1400000de1d487dd0000b800000b844d0c019000004000047a0e3928600000800002e044c59e47,0x1000009fc60d9b9600000400001830e2ac4780000100000628243b7f700000400000171303af22000b800000b844c0b88b,0x8002e000002e11334be4200010000017044c5ed7e8002e00008b7113168e0e0003d00000018b017823,0x1e800001e844cfe1d2000004000027f1835013400001000000fc606115100000400005301318133400001000009fc6006d51,0x8000000584c8ed36]
private def certChunk28 : List Nat := [0x400003d20e469b1800001000004bc38d7fa200000400000851d0bba4000001000011307426807000004000014e180915d800001000004bc241963a,0x50000002cd90c0b500000400000171339b3f0000010000005c4cc457b000004002271f2725b2c4000010000005c4c694cc8000200001e811308ba5000001000000ccd803b48,0x100007df860a268d0000b0000012e271f9db400083000207ec386724e00000400000171318007400001000000fcb03306c00000800009ba1d088a54001d700000ebc380e3ce,0x4000014e1845d1d000001000039d474ed9c90000040000017133b606c00136000009b474d0c638000800000ec113245088000010000005c4c1fbed,0x8000000584cb245f800016000000a3613078000001000009fc604aed100000400000cf180b3c400000100dda9404c14be4,0x1000046bc60b364e,0x4000056e1d431cee000010000005860cac8600008000000411329c4600044800198dc44c37b99800004000014f130d2ba8001120000a2b424191ff,0x40002b7c1327528c000010000adf04c23142,0x200005000001f0747e57c,0x4000031c13416850000010000037474c30dc0000b80110fd9132776c00000100001218740db2900002c000005c130322e40000b000001704c0a1e1,0x20000f0000025c746dde40000040001dd4131483b60000100000374744d4e280003c00014fb1d12e8c000095000008902442ba6,0x400001830e3d68b4000830000041c38e6065000004000047a0e367be600001000009d07483c37,0x400060e7183f940c000830000041c38fd14100000400001471327a0c0000010000005c4c5fe97000004000014604077a680000f0000025c7410ecc,0x80000400000dd1d13d48c000010009a87cb047a73800cbe000000a360ec6c00000100000df8381eee7800014000088f1d0614fc00001000005f81014fa8,0xf0000025c7506f8a00000400003594f414a2000001000000fcb0ec507000004000035913393180000010000037474c84ef0000040000359132dca68000050000002cd870cea,0x1000015b874df94580002c00000081329b4ee0000100003ac53c92581,0x4000158e182e40b20000580000028d8ab2718000040000f8f1323e86c0000100001ffc74520e680000400003c81313051400001000004b84c191a900000400002551d04f7ec00001000005f81003a3e,0xad0000056c38e3eab000014000000b3622a9e00000500000338d804ada,0x210000014928d9001000004000012f0e31b5fc0098d00004c6c74a8f12000014000088f1d1de17800001000018249c1cf8b,0x20018280000608eca341c80003c00000971d12c5f4000050000002cd836fbe]
private def certChunk29 : List Nat := [0x8001ac00000021334bb30000010000053860d28ac,0x3c00000971d4899480000100005538b078022000004000022c0917997c00005000003787410320,0x14000000b36306fd40000500000338d8b12050001ac0005e77312b55380000100001e9c6097db480003c00000971d1f37f60000580000028d851579000014000000b3607b2240000100000458101463f,0x10000062c891cc9880000400006fc1d3b2b5000af90002667c883fbf5,0x20000100000798b0faf700000040000017132a9d500017e00000bf42494ee2000004000016604222df8000010000005c4c6d0ef000014000000b3613fe2e0013c800004f0ec36c2500000400000171308c85e0001f00000060ec17deb,0x1000005f810e4dfe80003c00000971d0dc1e8000010000053838244d5,0,0x20000100001038b10292b000004000012f09377a0a00001000051d8b05449b,0x20000100002998d91de3e00000400000dd1d1e793000001000004b8105d4ab00060800006091313ce9c00001000000553c4ebb700000400001130e09ca4a0000580000028d803949,0x10000005c4cbdea6000004000016a0e1c8fb80000100000f48383fd550000040000017130be7a0000010000041810229e3,0x20c00001070938c640000010000044cc4de11f80006600000023612d01c000010000059c3836d16,0x67000003391348480000001000005a839200b400000400000dd1d387610000010000037474bbd6c,0x14000000b3640442a0000f0000025c7461a35800014000007c1d1762520009e800004f0744ac96,0x800004000030813360e9e0000f0000025c74a7aaf000004000018e042373e0000010000113074444dc80000400000f41310d08a0000580000028d8387b1000004000014f2c043f500000100001f3cb00adba,0x40001a802742ca6800136000009b474eba5c00000400001830e3a3c6a0006b000000084c9ec85000014000000b3624cdd00000f0000025c743f94d000004000018e0405fc34000010000354c7417aa5,0x400000851d3fa758000050000002cd899e7280003c00000971d17dd70000ad0000056c384e981,0x8b000008b44cd5074000014000000b3631f2620000f0000025c743c144,0x3c00000971d457d2800255000012ac3865a7c,0x10000060d150192a800016000000a363edb8e000010000044cc4ae32880003c00000971d1fcc180000100000c1024693190000e8000023e450f6068000010001c8b8743b009,0x100002e144d0fa2080000400002fd31355598000050000002cd8c5aa60000040000166092abae400001000000ccd8435a0000004000001713104fe8000010000005c4c118cf]
private def certChunk30 : List Nat := [0x4000049027458b8c0000f0000025c74c5272000004000012e04301c58000010000037474bb4a40000040000017131e7ab0000010000051c604acae,0x10000051c6104dc70000040000146041aec080000f0000025c7465de600000400007a718189020000010000060c3846efd000014000000b361096300000f0000025c74350ba,0x80061000000021342151c000010000059810c346e0007c40009f33222b32a60000100000059281b345,0x100163df8608e9da80003c00000971d0923e400001000004581022f1b000004000a157130562d800001000008b02403ad4,0xf0000025c74c7f29000014000088f1d26cd40000010000056874541ca,0x100000214740eb61,0x1000012409d16a5a00000400107153126b1e200001000007604c248ce00000400033344504caae0000f0000025c7403f57,0x80000400000dd1d49f8660012e800004b8c52104980000400000dd1d481514000010000063810959bd0000040004492132428760000f0000025c7435be2,0x20000100003ac53d1ce4e00000400001670e454400000050000037874edb5a,0x20000100000978b0df3f080003c00000971d1b1f7e0002900000008c4030ca,0x80002c0000008133b851000001000009d024e7b59800004000029813089ee0002cc000016644c0011f,0x200001000007604d10567800016000000a363fabf0000050000002cd8e939c800004000020d133300cc000010000037474b783d00000400004861d2934f00000100000868d8a2d2700000400000dd1d25c4880000100000f483894390000004000fb371d196af0000010000059824579e18000bc000000c5912857800001000004581022654,0x80000400001d8133a288a00001000003d04c4cd8480000400001d8130cc62600001000003747402002,0x200000bb8750a9c2000004000044c1d3e04b60000580000028d884303000004000072a22173a300000b000003d04c54f5100044800002250912ee88000050000002cd834bc8,0x200000bb874fb11e00003c00000971d35587000255000012ac38cadf700001400000de1d294c500017e00000bf4244fb330004d8000026d1d11ba4400001000003747443ddc0002b4000015b0e0a3f5c00001000577147415ca5,0x9d0000225c88820ba000004000022c09104a0c00001000003747401b0e,0x400dea97133e0ace0098d00004c6c74d475e80006600000023627825400001000004581058b9200056800002b5090ae028000050000002cd8290c7,0x100001130750b448000014000000b36413f100000b000001704ce15a50000d4000048f222f78c40000100000598104731000002c000005c130ff9cc0000100000518101acd9,0x3c00000971d4924780000b00008dfc88f042c000004000044c1d2285d40000f0000025c743bfc5,0x10000005c4d2559e00000400001160e434604000010001bfa874aeedc000004000044c1d19ab9c00136000009b47423104]
private def certChunk31 : List Nat := [0x80000400000dd1d3f8794000830000041cc4edcc1000004000030409369ee40011200000894247a34b000004000001713168f280000100000cb88839b2c,0x20002900000008c50fa7580003c00000971d3aff780005c000042244c7daaa00002c000005c131f1ba000001000011307442e7f00002c000005c131040e400001000000ccd83b356,0x830000041cc4ef2f7000004000106b22130e7c000010000044c380f832,0x4000209e1d2fd710000010000051810bbea20000200000201132e370800001000009fc607f5f50000800000081131e48e800001000009fc6003593,0x4000003f18463a1c00008000000584cf88aa000004000047a0e2db92c0000f0000025c747abc9,0x1000000ccd8d074b00000400000171331dde40000100000518107149e8000800000081130ecb120002000003b044c206a0,0x10000174cd8f68568000800000081133284a000001000014c04c851c400000400000dd1d1ae134000010000005c4c55d2d00003c00000971d02a7500000100001b287404474,0x20000001613448c7800002000026e874e10a7000004000040013109cf400008000000584c42086,0x800004000001618451a880000100000404ecfaf4800000400004001304520400008000000584c109ff,0x80008b7044ce4ee800001400000de1d35474c000080084e6c44cd49d7000004000056e1d1d93b400001000004b84c065b5,0x2e000002e1133481f800001000010004c07530,0x20000800002e044cf9e0280002000042211329196200010000017044c8e88e,0x100005c004d0979e8002e000002e11340c380000010000005c4cd31ef00000400000dd1d31a3cc0000100005c004cadf0e8002e000002e11323adc20000100000058606a94d8000200000b811315fa9a0000100000058600a92b,0x400001670e41503400001000005a838dcc5e,0x1d700000ebc386101a,0x4000017e0433512c00001000009fc60c6b2a0000400000081132d529e000010000354c749ac8d0000800000041132071cc00001000031404c48737,0x200001000000586118ac680000400000161841877000001000000fc607d5bb,0x50000002cd92600f0000040000790132d0c54000010000095474b0b2d0000040000106042b6ad800020000002044c9b46e8000040000016181d04dc0000100001e404c6af5e,0x80000400000dd1d42408800001000014c04ca32360000200000016131ca00e00005000001f0740a50b,0x1000003747525386]
private def certChunk32 : List Nat := [0x20001980000008d8e059180000400000103b31421400001000031404c938cf000004000154a1d15afb2000010000005860540ac00044800002250913667c0000100001218743e829,0x10000005c4cf28b600000400035f9133211e0000010000113074677db,0x15a00000ad42492cbc0000200000201132084f400448000044844c23d7b,0x8b000008b44d270bc0000400000101133fcb26000010000cad474e6d8b00000400b754f1823f69400020000002044c64061,0x1000009fc60c2c89000004000027f18309b4800001000004bc24ab1da8000660000002361d6f5c000010000123c6042f0d80000400000dd1d07851a00095000025444c0007c,0x200020000002044cda96f000004000008731224eb40000100001ec8747b135000004000037e0e13992c000010000005c4c42a8a,0x8000004044d1d768000004000115c274683e80000200000bb874f36b100002000000161336a2b400008000000584c92a51,0xa70000632c24d35c3800016000000a363011ba000010000037474a0a3180000400000c03b1f14e800001000005f810162d5,0x2e000002e113479c040005c000084444cebbe20000040000530133343b0000b800000b844c5677d0002e000002e113129b6400008000000584c3169d0002e000002e11307b6e40000500003d6c7419fac,0x100002a6844d2528800004000005c1130fe7a8000e200000714c423dbd0002e000002e11308e8200017e00000bf424106d1,0x100000cb8883bf60,0x80004000005c1133190540000100000458108fb7c0000040000116041b2ebc00001000000fc6063f4280004000005c113179416000b800000b844c16a3f,0x2000010000053c4d0e0f500002c000237f22389a000012f00001c6cb0d78dd0003d0000e0f1132e5030001e800000f444cb5154800004000001618297d580008b0000045c4c5184e,0x2000000161344b360000010000053811024cc8006fc00000023b2c3e4800008000000584cad2d200002c00001822222f88400001000002147464173,0x8000000584cd1234000004000027f18101ed200001000008004c2f3d6,0x8b0001004c4d21fad00000400000dd1d2e645200001000000586005073,0x4000044c1d240b0400001000261fc242d42f00000400076001304d1360000100000058600fab0,0x4000020d134056dc00001000009fc60f6ec2000bd80112ff531357bd4000350000123c88b66b700000800002ee1d1c6cf20000300000080ec20248,0x4000014713391fd0000010000051c4ce000180000400000161831ddda000010000005860486d3,0x10016bebcb0dc892]
private def certChunk33 : List Nat := [0x80008000000811336cab4000010000005c4cb627500020c00001070e27c1b200008000008044c3258580000400000523108fea600001000003787416229,0x200000bb874920d780003c00000971d131a180000100000418100c93e,0x800004000014f132f977400001000000ccd828f36,0x80003c00000971d23370e0000580000028d836f938000040000308130347f40000b0000005d6408575,0x80012a00000944541230c0000f0000025c74b7f610000040000490272cf708000010000051c881a783,0x20020500000028d81a98c,0,0x10000005c4ce69d5,0x4000001713460fa4000010000005c4cca9e6,0x2c000005c13449d460000580000028d90e4fa00002c000005c133318300008b000008b44ca88c500002c0000826221f298a0000100001bf07417292,0x4000014e042dc6f40000100000374747a4c900000400025a7181def00000010000053810752e6001088000108913088f880000100000c10240ff83,0x20005c000004584ccdef30001ac00000d7131ffce400001000005f86002d02,0x400000171337f49000005000009d0740271c,0x5c000042244d0577c0001e40004aaf22370380015340000a9a44cc2ebb0000040001dd41327ce30015340000a9a44c9dd0b00002c000005c131ccc820000100000378746e5fd0000040007f0c271a82a00000100008d6cd8683d1,0x4d8000026d1d48578c000950000587c2473334,0x4000014e04381c6800001000012409ca115d,0x50000002cd91bea00005f800002fd09307a480000f0000025c741bfac,0x200001000a7c24ed088b080003c00000971d2eb7a000001000000ccd8a7d7a000004000056e1d25b95c0000100001ffc74634f00000040000087310eca0000001000008344c273b2,0x20000f0000025c75129ce0000040000017132498360000f0000025c748e002,0x10000005c4d09a38000004000106b1329e4580000100001ec8742a5f3]
private def certChunk34 : List Nat := [0x20000f0000025c75214ba00000400000851d3a23a400001000011e838b267d000238000019645209a9c000010000005c4c7896f,0x8001e800000021346059c0030b0000185d14a78f0000004001699e2c188884000010000113074149e4,0x200001000051204ceb43700000400001660937f8ca0007a000000084cdcc4b0000040000274092267ae0000580000028d8645358001e8000000213153da2000ec000000084c22b66,0x2000010000037474f0d74,0x10000cad474a1ef5,0x10000021474f585080000400003c8132caaae0000100000a604c5f49d00020c0001373090a19a8000050000002cd809243,0x800016000000a36418c6e0000100000c204cfcce280000400000dd1d38e4e20000f0000025c74d48f380000400006fc1d19b88e00001000007604c65ff880000400000dd1d0f2f2400001000005687436cd3,0x4000014e0e34f9920004700000008d829173,0x800002ee1d45f1700000100001e9c609248300000400000851d18eab00017e00000bf424589db,0x4000014e0e341fae000970000000900b8e4200000400002740922e20c00001000011304c530c000000400001830e0a194c00001000059ac24137fc,0x8000040002aec3144ab1c000010000056874ccc07,0x20002900000008c4c0fd6000064000003313263c54000ad00017fdc3808fce,0x4000013f4a27893400001000005f81055752,0x10000025cb10d91c0000040000304093f1bd4000010000059810ec2ab000004000044c131431260006780000338d832b38000c440000623130628ee0002900000008c400036,0x4000006f1349b4d0000350000123c88ce555000004000012e132b02e80000b000002c53c600e2,0x1000000b4752593b00010c000010d3143e6f000001000009d024bedc78001bc00000021d28d82400001000001bc4c596da,0x29c000014f36413f960022f0000000900d7aa000001400000fb13167b900002b000010a9001f268,0x2000a70000003074d46d4000004000006f1329b05c00019000000cc4ca247f000004000018a09223ee000019000000cc4c80bd600000400001660918fb64000010000051c886315c,0x20000b0000257c74fd452,0x1000043dd00a6725800274000075d1d1be73c00001000003744c2d393000014000014c130888c800005000007d44c1679f]
private def certChunk35 : List Nat := [0x40000ec62c467c1c00019000001944cfb28d00000400000dd132163d600001000002107478593,0x40004bfe4049dfdc00001000011304d14d9c00000400001830e380200000010000c3cd148b059800004000031c3116578e0011380000899785873a,0x1000005f900f70c40002fc0000a7322391c880000100000598245d82400056800002b50917514000001000003744c04603,0xe800003a14f2bb2bc00001000264204c45255,0x1000011304ceb3fc80000400001133131753a0002b0000006900b65b8000bec000419322232ce20006f000000087489a8c800274000075d1d1cf4fc00019000001944c6a6f8,0x8000a400000023149e878000010000062824805c80009700000e293b1ec60c0000100001e2c4c0b5dc,0x400011172c473bc20009e800004f074b31b9000004000018e0421220a00001000005b92875d6480011c0000002360b26280000100000c10242c4e6,0x4003176e5449457c00001000011304d1a16b800004000037e2c45ddd800001000006e44cda3aa0000140000033130cd1ce0000b0000d710740d52c,0x14000014c13466b64000010000025cb0e38570000140000033132638dc0000100000418105efc0,0x5000000cc4d0d5a900001400000331319636c0000100014d744c50361000004000053e180c91d800001000005f86021ff8,0x1000004b810fe99d8004a800004a9131cc0860002900000008c46d7e3000014000001f2c1303dc00001000006e44c40809,0x400001b91341ab880003e000005d475026ff00020c000010709270f18000010000b4249c7a751,0x5000005304cefb478004a800004a91330721c00001000005f810c0b748084b600000064a2dcee000001000006e44c9e403000004000013d3115721a0001b000000096433a07000004000154e2c0cbfb000001000003ec4c098cd,0x40000490272fee9c00001000028f04c4dd98,0x1d700000ebc391175a00000400000fb133003bc00001000006e44c85267000014000003313129fac00001000004491444cf8,0x40000a3c1346215c00001000000b475118850000140000c5c453ea4460000500000a38b0cc9948001ae00000d6312b805800001000000b4747c49e000014000014c130beb720000100000650c406e64,0xb000000b474f7a4e0000140000ce013201a7e00019800000c9787c015,0x20000002044cf6135000014000001f2c2ab61a0000100000058601ce37,0x20001080000010eceb8cc0000040011d0f1838bd9800020000002044cab2fb80000400016fe2c209c0800001000005381055f1a00000400001660910bb8a0118980000008d80f2e0,0x4000044c13408a7000019000001004d019fa]
private def certChunk36 : List Nat := [0x400000dd133e18480004300000434c4caae08000a400000023125c40800019000001944c45658000014000e890130cf3c400005000010bc4c21a0e,0x1000004bc389de0c80000400000161825b6c800001000003744c71d250000800000081131941a60000b80000058745cab48000040000016180f187e00079800003c8d80a982,0x140003d55133ee9a400001000011304ccf13f00000400000dd131cbe3000001000014c04c4c959,0x1000009d0248467900000400000dd1320ee900000100000c704c7a0b200000400000cf1812f66000001000011e8383f551,0x20001880000020ed1c92e800004000016618216ed8000050003a2404c6a88f,0x100000c1024e40fb000004000014e040a5e8c00001000005381013806,0x14000085d13308a70000010000041810437d2,0x4000044c13460a5800005000000cc4c72f5380008000018411319e06400001000009d0246162c000004000044c13153be4000010000027c60253da,0x1400000331341a95800001000009fc60f733600000400001b9133d437800001000006e44c1e403,0x10000a7344caef33,0x400007272c43e83e00020000061044d0e4bf0000140000033132b3638000010000063c60a398e00000400001b9131d0bc80038900001c4c4c6ea1c80002c00001e51d151c2400005000000cc4c40bd9,0x40003acc2733e596000010000005860c5362,0x4000016a0e33d038000010000563860a395e00000400004072c1ca49000001000006e44c65080000004000031d1d1438720004700000008d81cb13,0x140000033132e673c000010001c0404cb926c0002b4000015b0e2b423000001000006e44c9d0ed,0x200005000002004c9b34e000080000004113263ec8001120000a2b4242f852000004000006f1303644400001000011304c0a2cc,0x5000015bc4ccbd14000004000006f132ebbc400219000010cc749275a809646000007636030e9800001000000b47401502,0x80006200000183b482be000001000001bc4cf992b00001400000fb1337fe480000b000024cc88df34b,0x20013c00004f04ed142b400000400005301342b9a800001000004bc39056a080000400002001326f4e4000050000007cb007eee,0x20000100001e2c4ced1d0,0x3b000001d844d26dea000064000003313300ddc00001000001bc4ca38d300008000000411324f5800004000000804ec6f2e300020c0001373090d379c000050000007cb00c182]
private def certChunk37 : List Nat := [0x140001d80131dd87c00001000001bc4c3328d,0x400031ee221141e000001000001bc4c421af000004000003f180e614c0000100001a184c246b680008000000063b0638a400001000001bc4c0b3eb,0x1000009d02515ce1000004000006f13353c9000001000000fc6063ff7,0x5000010bc4c8be30000004000014e0e1963bc0000b000000b474587b5000004000012f0e100c1c00001000011304c3866c,0x4000053013455abc000a70000053c246afee80000800001f21d10b0dc0000100000aac74213658000fa000007c1d04e5b400001000014c04c043e4,0x10000d9344ce2fbb00000400000dd131eb902000010000051c603d42f,0x298000014d3146de2800019000001004c6ab11,0x2000010000005860fb8dc0000040000530133a23fc000010000ce004cd0f9200000400004861d257d0000001000003744c85a9b,0x200001000000586118a8900020c00001070e373af400001000028f04ca7af800031c000031d3116364a00001000000586040b6b,0x10000027c612252f00000400001130e455e8400019000001944cdf35800075c00003af0e1d45e400005000004004c53433,0x100001a184cf3931000064000006513359fe400001000000fc60b9552,0x20000100000798b09cbee,0x800080000008113476d1000001000011304c85a6800002c00002ab1d1fa2c400005000004004c1dd7c,0x2000010000005860f669300020c00001070e28d4c800005000000cc4c0e865,0x20c000010709394eb4000010000121874d63ba0000140000f40131974b200020000002044c2a64c,0x1000005a838ba0700000140000033132d2d1800001000006e44c67334,0x2000000113b48ca020000100000458c4575fd00001400000331312870400001000035f8d81f3ce,0x1120000089424aa2070000040000c50131a8d3800005000025404c468d880002e00000161d0594760000b800000587405490,0x4000022c091a23f60000200000418c404509,0x20c00001070e45a18c00001000000fc61044db000004000017e1832588a00001000015bcb09cffd0000140000033131e60fc0000100000538103a456]
private def certChunk38 : List Nat := [0x8000800000081133cd46c00001000006e44c6dd2d8000040000016181190580000100000c704c3c046,0x400006861348fc5c00001000001bc4d07984000004000687e13375dd400001000bf9d0742db2a,0xc100000c14c510bc4000004000044c13252bfa002050000102cd8716560005f800038b50915b52c003b000001d844c47243,0x10000044c38e4ba8000004000006f132aa5a800001000005a8389b85d,0x20000b000006f0751f3f4000004000006f1339921400001000001bc4c9e7b5000004000018a090bdef00000100000df83828a33,0x800000041132e209c00001000001bc4cb5ddc0000140000ce01329a61400019000000cc4c90279000080000004113218d5c00001000001bc4c58710,0x400000972c3f8b06000010000005860fcacc00044800028ad09349912000010000021074823c70000800000041131e6d6800001000059ac2400356,0x2000ba800005d074ee7eb,0x8000140000b3013465434000010000059810fa8dc00000400003d20e39309000005000076004c6a98c,0x1000000ed3d005430000640000033133abf200000b000000b474d9f9a0005f8004355d091dce64000010015e0cc4c2a47b,0x400022cb364315aa0000100000a604c521a6,0x2000050000345c4d2532200020c387d3c70935c16e0000100000148c469948,0x80000400000841d4021a200002000006d874c17a500000400001670e157bb400001000001bc4c03f42,0x1000001bc4c06ff4,0x5000015bc4d06d55000004000014e041da320000010000e438b002d0e,0x200005000010bc4c9a91e,0x4000006f133cd7ec000490000291564e580b00050400005053b35a2b80000100002fc888bc30d0002b4000015b0e28685c00001000012409c93b678000fa000007c1d2336640000100001218745a3f08000fa000007c1d1017c80002500029fcc8829adc,0x1000001bc4d0452e0003e800001f54529ddfc0000100000f981073e97,0x4000004b3b18109a0000b000095e53c0a4d0,0x20003b800001d8d81544e]
private def certChunk39 : List Nat := [0x4000012e044014ec000010000051810abff8,0x140000d171345072000001000003744ceca6e000064000006513339a1c00001000003744c6df8200000400001bd1d0c40b200219800010c8740e1cb,0x4000072a223e4b700003500000eed64e21cb000004000014d1d1f92ec00019000001944c15ab6,0x80010e00000863605876c00001000011304c02d09,0x6400000651334f77c00001000029f13c964c500075c00003af0e1c9d84001c500001c5474566bd00002c000002d1d13d816000da800006d07405c58,0,0x400193364543fd90001120000089424faed70002b400027330e3b93c4000c10000060cd891667000004000a42513220c3600001000015bcb06ac5500000400000dd130f4b3800001000003744c2de2f,0x4000022c09370ee0000e200000714c47c41f,0x2b4000015b0e44820400001000011304d01289000004000044c133362b400001000003ec4cb65d100020c0000107092bc36800005000000cc4ca376500004c00014a34a1292fc000350000123c88175a0,0x2000010009ce390109622000004000d9dd1d36f0de0000b8000005874d02eb,0x10003ee604cc799e0000040000274091da5d800001000e56e888563e700000400001b913155038000010002d43cb043076,0x1000006e44ce9bae0001240002637402c21740000100000cb888a25d20002b403e1fd7221c71bc0006f000006f47402ef5,0x100005538b122cd30000140000033134116d400005000068b44d042e58008bc00000024027865800001000003ec4c23ff1,0,0x20003e800001f0750816600002c00009332234e1fc00001000000b4746ced280009400001464009eea4000010001b2644c11a710000040000f8e18039d04000010000044c3806b84,0x4000072a2241ad8000001001884e44cb66ca0005f800002fd091ab17400083000076bc385b6aa00000400025b21311b56400001000030104c38db400000400001b91309b5b0000a3000014809c19d5d,0x400006092738ee0800005000000cc4c65fee,0x100011668d90cc1d80002c00001bc1d374f6200005000010bc4c90b9f000004000003f18174b94000950000beec8853c30,0x4000014e043f70c800019000000cc4cebc2e0000040000400132ebc8400001000001bc4cba00d8000040000016182b600000001000008b02460d2800000400001130e09bee400001000001bc4c0e96600075c00003af0e02e8cc00001000000fc6008dea,0x18400000c2113487e6800001000004b84cf7dfd00000400067b72c3b7fb8001120000a2b4248165900000400086ec131f336400001000008b0244c748]
private def certChunk40 : List Nat := [0x200005000002004d1874f000004000044c13401c96000010000005860f1d3100020c00001070e3b3c0c00001000005a838b54660000040000147222c027600001000008004c9be9700001400000fb132202f600001000008004c754d700006400000331319be140000100000df8381dc1c,0x20000500003b004d1bf3680000400188b01343802c0000100003b18b06e577,0x20000500002cc04cc3459000004000031c13280c1000001000011304c4fe24,0x19000000cc4d25a898000140000080134087d2000010000ec004ce28ac80001400007a0131709c800001000028f04c492c2,0x19000001004d26b8f000004000014e0e4938a000001000088dc390db530000140000194453f7c5400019000000cc4c713c0,0x4008c3603b43ebfc00005000004004ce2a6e80027a000013c1d22e48c00001000004581087f290000040000790131ba2f600003000001492861997,0x1400001001343edcc0002000003b044d0bacf00000400000dd133befec0006b0000035cc478e3000000400000dd130ee796000db800006d87409f05,0x4000016a0e356c78000010000656c4ccd702000254000012b0924994a0000100000058605d6ec80000400000161814fb6c00001000004e93c532ec000014000399f130ed0d800019000001944c1659b,0x1000000fc60fa42180000400001061838fd7400001000005f810a9ac6000004000022c091bcafc0000500000978b050b42,0x80000400000841d35bff800001000003744cc001d80000400000841d2a8dca000010000021074399a3,0x1000004bc3907b30000064000004013387f6000001000014c04c0d9e5000014000001f2c0128ec000670000033cd800fd9,0x1003795e49d23d1300002c0000e5b1d42b7a8000010001fc309cf60aa00000400001130e167930000050000007cb00650e,0x40000686134736d400001000032f44ceafcf0000140000100131ab57c000010000539c4c4a9340009540014b270e100ec0000010000539c4c029b3,0x800000081133b6daa000010000005860da66680000400001133134dffc00010000002998cb6bee,0x1000028f04c9de9e8001740006b893b1de1d00000100007c2c3823f97,0x5000000cc4cf3a7e000014000001f2c2cc45e0000100000058606dfb28000040000147181750cc000010000123c6055a3a,0x14000085d1344714e0004f00013c04ecb4e7900000400000fb132c36260000100000418608781e8000800000081130ff7aa00020000002044c0ec7a80037a00001bc1d02fcb000001000006e44c07cd5,0x255000012ac389026480002c00000061d0b9efe0000b000000187421738,0x40000a3c13468780000050000007cb10d584,0x80002c0006f8d1d3fdd84000010000cad44ca3c0f00000400001b9131f4d520000300000080ec74e35000004000017e0415935800095000004ac241c8a0]
private def certChunk41 : List Nat := [0x1000006e44cc9c6c000014000003313317b2400005000000cc4cb5d7600000400000cf181dd0a00000100006b8c7476c228000800000ec11319f71e0000100000058601bf8a,0x80004c00000064a43a21000005000000cc4cfd6a900000400001b9133a46d40000800000084ece83bf800ba200000303b38fc8000001000006e44c4cce2000004000009f180a9630000830000041c2413ced,0x40000a3c131cf88c0000100001218746bcb7800080000008113186ea60000100000058601e862,0x2c000002d1d39c06c000830000041c38df610000004000047a0e25f2f800001000004bc2490f0f00002c00002ab1d16e5b40000100001a184c44de600000400001130e05c54400001000011e838121b1,0x1000003744ce6e9d00025400008272233a86800005000007d44c8fec40000040001a802713f3ec00001000004b81028459,0x1000000b474cce6d000004000044c133133ec00001000000b474ad69300000400003d33b1e8fdc00019000001944c50f9a000014000042f13105d04000050000007cb01d78c,0xbec0004193224724b000001000004b810f9dd5000014000001f2c3e655400016000002c53cb297900000400001660920142400095000004ac24736190000040038938271014b80000100000df83824c4600006400000651305c81800019000001944c059fc,0,0x4480000225093d69fc00001000004b84cefa6900000400001062c3b4b7800019000001944cd5e070000640000065130a1cd200020000000093c0564a,0x200001000014813cfc2b4,0x5000005304cd106b00006400000651331395e0002f000000092897a5a,0xd990002f97c88df3540003e800001f54535b230000830000041cd88827700006400000651318c34800255000012ac38553c2,0x1000005f860e0deb0000040000147222e9284000010021aaf888736c800020c0006f8f091914fa0000100015f10c43a2bd80000400000864a0b30500000100000458100a769,0x4000012f092c853400001000004bc38510280000040000686130e8ca000001000040b9283716c,0x1000003ec4c5136c,0x200049800002487490b3b0002b4000015b0e1b8bc4000010000cad44c4818f,0x4000022c09335f2c00005000000cc4c8d852000004000002d1d12cda400005000000cc4c040f7,0x10000697cb0d42b9,0x140000033133324180000100000538388921a0000040001ec3221dc6d600001001f73bcb01dffe,0x1400000331318684e0003b800001d8d854ba9]
private def certChunk42 : List Nat := [0x10000025cb0d0a5700000400001f31d22845c00005000000cc4c4ef74,0x50000188c4caf676000004000535d130f0f740000100000628241e3cf,0x40032d3f2c3c7698000010000138c4cd458200000400001160e2bf0e8000010002f6fcc4aae3380000400001171d1c8ab000001000001bc4c5982a,0x950000587c24bfa22000004000012e132a258e01fc30000fe1cd89ce600000040000b374520e6c000001000004581079410000004000022c0908e7cc00001000000b4740090c,0x1000004b810ea45c0000040000ae72c24f3e4000830005c5dc2455aaf000004000014e181175dc000010000059810374eb,0x40002c5a224911f800001000048e49c94fa5,0x10000051811184810000040000ec718402198000010000138c4ccca8b000008000014d1d32493e0000100000cd9283d828,0x80002e00000161d3fac9a000010000059d00f96a9000004000006f13326a2400001000004bc38a1715000004000006f13273610000010000044c387599b00000400004e3130c79ac00019000000cc4c2819a,0x10000044c38fdc060000040000147182e161a000010000021074b36b4000004000044c1318ef880003e000005d4744e6da,0x19000000cc4cf049e000004000044c132c763800001000059ac249dfed,0x10000041810e43a100000400031ee2234d37400001000012409cc0cbc000004000006f132611d8000050000007cb0511ff00000400000972c08d190000010000062c8809d69,0x400006862c22ed6800001000011e8381add4,0x1000024f4750a95a000004000002d1d3166d80000100007b109cb5b9300001400001f51329c84800001000212c13c9298d000004000002d1d226db000001000000b4745a4fb00007c000003f4a0d2a4c0000100000cb88810479,0x1000005f9011c16a000004000044c1331ba600000100168b384c981590000040008613091b47300000500000c504c4bbea0000040000490270d55380015a00000ad42423650,0x1000011304cfbcca0002740000897222c070c00001000003744c69c68,0x10000127cb0d55f8,0x1000003744cf519a000004000225f272d506a00016000000093c70758,0x640000b87133d200c0000100000458108a13c,0x400001471827c39c00019000001944c5bbb80001740002c533b09a47000019000001944c09bec,0x80001400000265e4864fc000010000044c3910639]
private def certChunk43 : List Nat := [0x5000000cc4cd8aa200000400003d20e22aebc0000100003d5d0071a0e00000400001060411b9040000100000c10241879f,0x3e800001f5453e2c8000001000006e44c8aa36,0x100001ca889281fa000008000013d1d3849e800001000006e44c85ad40000140000033131f56d40001300008cbd2815854,0xba000005d474c9c9b000004000012e13195894000fa000007d5145c26980002c00000061d0d87d400001000006e44c0f766,0x4000535d1349662800001000008b025047a10000040036cc31321dd0c00005000021744c7883e000448000022509181d2c00005000000cc4c17ce5,0x100000c10246993200044800002250916ba58000010000373d2845c210000040000686130b635c00001000005a838250d0,0x5000021744ccb57a00000400082f21d29361400001000025c09ca43e90000040000edf271922e800001000005a83830aaa80064e0000002400ba8500009d0000225c8824101000004000016a0e054e640000100000df8380ceb2,0x2000130000001928fede38004a800004a9131e482c00001000011e83820e5b00000400000972c02ee240006d0000036cec001b5,0x5000000cc4d15df500000400000fb1340263000001000214d9509aab4000004000049b4a1df5e800001000006e44c51d6e8000e600000024a13946800001000065e44c4937880121a00000063b0cb0f8000bf000029cc881bc8f,0x80002c00000e84f310e1c00001000004b84c1eb2f,0x640000033133d4aa4000010000036c74b57db000004000002d1d1fd4d000001000000b4746ad0d00006400003381314834600001000018a04c0b92e,0x1000011304c79c3700000400007ae041815bc00019000000cc4c2b9ce,0x4000006f132a16c4000ba000005d47475fd380002c00000061d15ebea0000100001bf074260fd,0x4000006f134443fc0000100000458390d7070000640000033132fdba8001120000a2b424bb45b01f930000fc991324f1140000100000598106a74300000400001670e14e8ec00001000059ac242b03800000400003040909d84c00001000001bc4c04000,0x20000100000798b0df8d7000254000161f0927486000005000003ec4c6752d80002e00000161d0bd9000000b0000191c8803ad1,0x2000010000021074d646d000004000016f2c1874a400001000001bc4c2486300020c00013730901f34400019000000cc4c01a3a,0x800004000029813481d2c000050000317114b8fbc0000040001a80272d4c2400001000011e838a6e8380053c000af5b130ff76000001000001bc4c2ce60,0x800b8400000023628a1d40000100001a184c82d06000004000166b09203c400000500005bf8b006f89,0x1000001bc4d05ce500020c00013730937902c000050000007cb076cac00000400001130e13730800020000001044c22b1e000004000006f1305fae400001000001bc4c07c9c,0x20000001044d1db9c000080000004113461330000010000033c603173f]
private def certChunk44 : List Nat := [0x1000059ac25240a0000004000006f133b9b08000950000587c24a886c,0x1000001bc4cf63cf00000400000f35e373290000050000007cb0c4ec4000568000335d093027cc00001000008b024ac15a80001400007a013292ec00008300004dcc2496e07000004000006f13219a3200003000000f9285254d000004000006f1313b3b000001000001bc4c3502a,0x200005000019c04ce78b000001400016601339e02c000950000587c24d540a000004000006f132e429a001e900000040ec5aa0b00095400004ab0e0c145000020000001044c2169d,0x5d00000ba4ed0b3ce800004000014c1d2dcaa000001000008b024b11f400002c0000a251d2689200000b000000b474897ca,0x568000335d094025a200005000002004cf474b000004000022c09350fa000020000001044cd3407,0x14000001f2c3a740c000010000059810d07d400000400005301333d92800020000001044cc48bd0000800000041132e9e1400001000001bc4cb192b,0x4000018e0443cb6400020000001044ce8548000954001132f1d2f5a2800001000000fc608f47e00000400001830e20c69c000ad0000056c38789fb,0x100000458112190f00000400005301340e018001e800001e844c83ba1,0x140000ce01343a3cc00001000000fc60e887100000400216660e301f5000005000004004c61ecd00000400014e7130f81420000b800000587403b04,0x800000081132b258000001000028f04c6e765,0x80002000000023b463b4000019000001944cf03ec0000040001e3b2236b96a000010000005860d7a828002ea00001741d312c2000255000012ac3884b0e0000800000081131f782c00005000007d44c747b50000040000106041b0b8800019000001944c10d5a,0x10000051810c624400008000000811323579800001000005f8103ae8e,0x80000400000161843d9360000800000008ecc35ab8001d200000084f102f8800001000290944c3e1dd000004000053013071054000100000da04ec14b55,0x4000018a09440b8c00001000003744cd591d0000040000116042fa89c0000100012abc606f12e,0xb000003cc7524ce900000400003b75e307fc4000050000345c4cbe434000014000001f2c0a93b40000100000f483829da0,0x640000065133ec27000019000001944cdee3300000400001460435637c0019c000019c44c700e4000014000001f2c16b71400019000001944c4205b,0x4000014e0e44046c000010000033c60fd1a20000140001d801335866400001000095004cbd3e1,0x1400001001346dadc000010000053810ead160000040002c4f1832937800001000004b81076d6e000004000003f18124b2e0000300000f40ec320ab,0x4000044c1347b0f80003e000005d4747b248000004000016a0e1e0ed00000100000568745fab5,0x2000010000005860eef2a80000400000161826575800005000000cc4c8c97a00020c00001070908ec2000001000011304c06528]
private def certChunk45 : List Nat := [0x1400001001344b52000001000008b0250b6be00000c00000734a2c7d0c0000100002b9cb06c7dd80008000000811310f9c0000010001ee949c2f459,0x4000018e04421cca002050000102cd8eb2ed00000400001b9133a79bc001120000089424a492d000004000044c13147bae00001000000586046cd300002c0000933220e7dd4000010000059824163e8,0x400001660443b5020003e800001f074f9b3e00001400001001333984800005000000cc4cc43d48000fa000007c1d1f1efc00001000014c04c003e2,0x60800006084ecdac8e0003e800001f54509607c00001000011304c11b60,0x95000004ac24b529900000400001130e22ff6800005000000cc4c726dc]

private def runChunk (rs wss : List Nat) : Bool :=
  withNat (mkStream M6 43 340796454 15) fun s43 =>
  withNat (mkStream M6 47 1241303925602 15) fun s47 =>
  withNat (mkStream M6 59 2323434605418366 15) fun s59 =>
  withNat (mkStream M6 41 1316410451454 15) fun s41 =>
  withNat (mkStream M6 89 46402192222904349991804926 14) fun s89 =>
  withNat (mkStream M6 73 797138963237194087294 15) fun s73 =>
  withNat (mkStream M6 67 3660127134787025566 15) fun s67 =>
  withNat (mkStream M6 11 1594 17) fun s11 =>
  withNat (mkStream M6 37 12048781294 16) fun s37 =>
  withNat (mkStream M6 31 1916651182 16) fun s31 =>
  withNat (mkStream M6 53 1199953646909870 15) fun s53 =>
  withNat (mkStream M6 83 1257535800131589224216510 14) fun s83 =>
  withNat (mkStream M6 97 13273207686545552178548833278 14) fun s97 =>
  withNat (mkStream M6 107 1455017929978556743660452241406 14) fun s107 =>
  withNat (mkStream M6 61 1985382850338213886 15) fun s61 =>
  withNat (mkStream M6 103 216860567636961620407049125886 14) fun s103 =>
  withNat (mkStream M6 109 130843201112486896233670779338750 14) fun s109 =>
  withNat (mkStream M6 127 4621942462016224766375262665568673790 14) fun s127 =>
  withNat (mkStream M6 101 2182831562552451984409652883198 14) fun s101 =>
  withNat (mkStream M6 79 90262783041431104121598 14) fun s79 =>
  withNat (mkStream M6 113 2086600993532989567688276864622206 14) fun s113 =>
  withNat (mkStream M6 71 1904538357533391683582 15) fun s71 =>
  let st : Streams := { s43 := s43, s47 := s47, s59 := s59, s41 := s41, s89 := s89, s73 := s73, s67 := s67, s11 := s11, s37 := s37, s31 := s31, s53 := s53, s83 := s83, s97 := s97, s107 := s107, s61 := s61, s103 := s103, s109 := s109, s127 := s127, s101 := s101, s79 := s79, s113 := s113, s71 := s71 }
  verifyRemsCert st rs wss

private theorem sound_chunk_ok (rs wss : List Nat) (h : runChunk rs wss = true) :
    ∀ c ∈ rs,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j) := by
  unfold runChunk at h
  repeat rw [withNat_eq] at h
  change verifyRemsCert canonicalStreams rs wss = true at h
  exact sound_verifyRemsCert canonicalStreams rs wss h

private theorem sound_append_ok {a b : List Nat}
    (ha : ∀ c ∈ a,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j))
    (hb : ∀ c ∈ b,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j)) :
    ∀ c ∈ a ++ b,
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j) := by
  intro c hc hp0 j hs
  rcases List.mem_append.mp hc with h1 | h2
  · exact ha c h1 hp0 j hs
  · exact hb c h2 hp0 j hs

private theorem checkChunk_0 : runChunk remChunk0 certChunk0 = true := by decide +kernel
private theorem checkChunk_1 : runChunk remChunk1 certChunk1 = true := by decide +kernel
private theorem checkChunk_2 : runChunk remChunk2 certChunk2 = true := by decide +kernel
private theorem checkChunk_3 : runChunk remChunk3 certChunk3 = true := by decide +kernel
private theorem checkChunk_4 : runChunk remChunk4 certChunk4 = true := by decide +kernel
private theorem checkChunk_5 : runChunk remChunk5 certChunk5 = true := by decide +kernel
private theorem checkChunk_6 : runChunk remChunk6 certChunk6 = true := by decide +kernel
private theorem checkChunk_7 : runChunk remChunk7 certChunk7 = true := by decide +kernel
private theorem checkChunk_8 : runChunk remChunk8 certChunk8 = true := by decide +kernel
private theorem checkChunk_9 : runChunk remChunk9 certChunk9 = true := by decide +kernel
private theorem checkChunk_10 : runChunk remChunk10 certChunk10 = true := by decide +kernel
private theorem checkChunk_11 : runChunk remChunk11 certChunk11 = true := by decide +kernel
private theorem checkChunk_12 : runChunk remChunk12 certChunk12 = true := by decide +kernel
private theorem checkChunk_13 : runChunk remChunk13 certChunk13 = true := by decide +kernel
private theorem checkChunk_14 : runChunk remChunk14 certChunk14 = true := by decide +kernel
private theorem checkChunk_15 : runChunk remChunk15 certChunk15 = true := by decide +kernel
private theorem checkChunk_16 : runChunk remChunk16 certChunk16 = true := by decide +kernel
private theorem checkChunk_17 : runChunk remChunk17 certChunk17 = true := by decide +kernel
private theorem checkChunk_18 : runChunk remChunk18 certChunk18 = true := by decide +kernel
private theorem checkChunk_19 : runChunk remChunk19 certChunk19 = true := by decide +kernel
private theorem checkChunk_20 : runChunk remChunk20 certChunk20 = true := by decide +kernel
private theorem checkChunk_21 : runChunk remChunk21 certChunk21 = true := by decide +kernel
private theorem checkChunk_22 : runChunk remChunk22 certChunk22 = true := by decide +kernel
private theorem checkChunk_23 : runChunk remChunk23 certChunk23 = true := by decide +kernel
private theorem checkChunk_24 : runChunk remChunk24 certChunk24 = true := by decide +kernel
private theorem checkChunk_25 : runChunk remChunk25 certChunk25 = true := by decide +kernel
private theorem checkChunk_26 : runChunk remChunk26 certChunk26 = true := by decide +kernel
private theorem checkChunk_27 : runChunk remChunk27 certChunk27 = true := by decide +kernel
private theorem checkChunk_28 : runChunk remChunk28 certChunk28 = true := by decide +kernel
private theorem checkChunk_29 : runChunk remChunk29 certChunk29 = true := by decide +kernel
private theorem checkChunk_30 : runChunk remChunk30 certChunk30 = true := by decide +kernel
private theorem checkChunk_31 : runChunk remChunk31 certChunk31 = true := by decide +kernel
private theorem checkChunk_32 : runChunk remChunk32 certChunk32 = true := by decide +kernel
private theorem checkChunk_33 : runChunk remChunk33 certChunk33 = true := by decide +kernel
private theorem checkChunk_34 : runChunk remChunk34 certChunk34 = true := by decide +kernel
private theorem checkChunk_35 : runChunk remChunk35 certChunk35 = true := by decide +kernel
private theorem checkChunk_36 : runChunk remChunk36 certChunk36 = true := by decide +kernel
private theorem checkChunk_37 : runChunk remChunk37 certChunk37 = true := by decide +kernel
private theorem checkChunk_38 : runChunk remChunk38 certChunk38 = true := by decide +kernel
private theorem checkChunk_39 : runChunk remChunk39 certChunk39 = true := by decide +kernel
private theorem checkChunk_40 : runChunk remChunk40 certChunk40 = true := by decide +kernel
private theorem checkChunk_41 : runChunk remChunk41 certChunk41 = true := by decide +kernel
private theorem checkChunk_42 : runChunk remChunk42 certChunk42 = true := by decide +kernel
private theorem checkChunk_43 : runChunk remChunk43 certChunk43 = true := by decide +kernel
private theorem checkChunk_44 : runChunk remChunk44 certChunk44 = true := by decide +kernel
private theorem checkChunk_45 : runChunk remChunk45 certChunk45 = true := by decide +kernel

private theorem all_chunks_ok :
    ∀ c ∈ extendPruned M5 29 29 6588774 true pruneRules6
      (extendPruned M4 19 19 3206 true pruneRules5
        (extendPruned M3 23 23 82 true pruneRules4
          (extendPruned M2 2 2 0 false pruneRules3
            (extendPruned M1 7 49 562949412356095 true pruneRules2
              (extendPruned M0 5 25 33486847 true pruneRules1 [1]))))),
      c + M6 * ((LOW - c) / M6 + 1) ≤ HIGH →
      ∀ j,
        (sieveBits canonicalStreams (c + M6 * ((LOW - c) / M6 + 1))
          ((HIGH - (c + M6 * ((LOW - c) / M6 + 1))) / M6 + 1)).testBit j = true →
        Goal ((c + M6 * ((LOW - c) / M6 + 1)) + M6 * j) := by
  have ha45 := sound_chunk_ok remChunk45 certChunk45 checkChunk_45
  have ha44 := sound_append_ok (sound_chunk_ok remChunk44 certChunk44 checkChunk_44) ha45
  have ha43 := sound_append_ok (sound_chunk_ok remChunk43 certChunk43 checkChunk_43) ha44
  have ha42 := sound_append_ok (sound_chunk_ok remChunk42 certChunk42 checkChunk_42) ha43
  have ha41 := sound_append_ok (sound_chunk_ok remChunk41 certChunk41 checkChunk_41) ha42
  have ha40 := sound_append_ok (sound_chunk_ok remChunk40 certChunk40 checkChunk_40) ha41
  have ha39 := sound_append_ok (sound_chunk_ok remChunk39 certChunk39 checkChunk_39) ha40
  have ha38 := sound_append_ok (sound_chunk_ok remChunk38 certChunk38 checkChunk_38) ha39
  have ha37 := sound_append_ok (sound_chunk_ok remChunk37 certChunk37 checkChunk_37) ha38
  have ha36 := sound_append_ok (sound_chunk_ok remChunk36 certChunk36 checkChunk_36) ha37
  have ha35 := sound_append_ok (sound_chunk_ok remChunk35 certChunk35 checkChunk_35) ha36
  have ha34 := sound_append_ok (sound_chunk_ok remChunk34 certChunk34 checkChunk_34) ha35
  have ha33 := sound_append_ok (sound_chunk_ok remChunk33 certChunk33 checkChunk_33) ha34
  have ha32 := sound_append_ok (sound_chunk_ok remChunk32 certChunk32 checkChunk_32) ha33
  have ha31 := sound_append_ok (sound_chunk_ok remChunk31 certChunk31 checkChunk_31) ha32
  have ha30 := sound_append_ok (sound_chunk_ok remChunk30 certChunk30 checkChunk_30) ha31
  have ha29 := sound_append_ok (sound_chunk_ok remChunk29 certChunk29 checkChunk_29) ha30
  have ha28 := sound_append_ok (sound_chunk_ok remChunk28 certChunk28 checkChunk_28) ha29
  have ha27 := sound_append_ok (sound_chunk_ok remChunk27 certChunk27 checkChunk_27) ha28
  have ha26 := sound_append_ok (sound_chunk_ok remChunk26 certChunk26 checkChunk_26) ha27
  have ha25 := sound_append_ok (sound_chunk_ok remChunk25 certChunk25 checkChunk_25) ha26
  have ha24 := sound_append_ok (sound_chunk_ok remChunk24 certChunk24 checkChunk_24) ha25
  have ha23 := sound_append_ok (sound_chunk_ok remChunk23 certChunk23 checkChunk_23) ha24
  have ha22 := sound_append_ok (sound_chunk_ok remChunk22 certChunk22 checkChunk_22) ha23
  have ha21 := sound_append_ok (sound_chunk_ok remChunk21 certChunk21 checkChunk_21) ha22
  have ha20 := sound_append_ok (sound_chunk_ok remChunk20 certChunk20 checkChunk_20) ha21
  have ha19 := sound_append_ok (sound_chunk_ok remChunk19 certChunk19 checkChunk_19) ha20
  have ha18 := sound_append_ok (sound_chunk_ok remChunk18 certChunk18 checkChunk_18) ha19
  have ha17 := sound_append_ok (sound_chunk_ok remChunk17 certChunk17 checkChunk_17) ha18
  have ha16 := sound_append_ok (sound_chunk_ok remChunk16 certChunk16 checkChunk_16) ha17
  have ha15 := sound_append_ok (sound_chunk_ok remChunk15 certChunk15 checkChunk_15) ha16
  have ha14 := sound_append_ok (sound_chunk_ok remChunk14 certChunk14 checkChunk_14) ha15
  have ha13 := sound_append_ok (sound_chunk_ok remChunk13 certChunk13 checkChunk_13) ha14
  have ha12 := sound_append_ok (sound_chunk_ok remChunk12 certChunk12 checkChunk_12) ha13
  have ha11 := sound_append_ok (sound_chunk_ok remChunk11 certChunk11 checkChunk_11) ha12
  have ha10 := sound_append_ok (sound_chunk_ok remChunk10 certChunk10 checkChunk_10) ha11
  have ha9 := sound_append_ok (sound_chunk_ok remChunk9 certChunk9 checkChunk_9) ha10
  have ha8 := sound_append_ok (sound_chunk_ok remChunk8 certChunk8 checkChunk_8) ha9
  have ha7 := sound_append_ok (sound_chunk_ok remChunk7 certChunk7 checkChunk_7) ha8
  have ha6 := sound_append_ok (sound_chunk_ok remChunk6 certChunk6 checkChunk_6) ha7
  have ha5 := sound_append_ok (sound_chunk_ok remChunk5 certChunk5 checkChunk_5) ha6
  have ha4 := sound_append_ok (sound_chunk_ok remChunk4 certChunk4 checkChunk_4) ha5
  have ha3 := sound_append_ok (sound_chunk_ok remChunk3 certChunk3 checkChunk_3) ha4
  have ha2 := sound_append_ok (sound_chunk_ok remChunk2 certChunk2 checkChunk_2) ha3
  have ha1 := sound_append_ok (sound_chunk_ok remChunk1 certChunk1 checkChunk_1) ha2
  have ha0 := sound_append_ok (sound_chunk_ok remChunk0 certChunk0 checkChunk_0) ha1
  intro c hc hp0 j hs
  rw [computeR6_eq_allRems] at hc
  exact ha0 c hc hp0 j hs

private theorem main_proof :
    ∀ p : Nat, 100000000000000000 < p → p ≤ 400000000000000000 → p % 278460 = 1 →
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
  let kStart := (LOW - c) / M6 + 1
  let p0 := c + M6 * kStart
  have hMval : M6 = 247024650600 := rfl
  have hLOW : LOW = 100000000000000000 := rfl
  have hHIGH : HIGH = 400000000000000000 := rfl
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
  have hn_bound : nSteps ≤ 1214455 := by
    dsimp [nSteps]
    have hmin : LOW < p0 := by
      dsimp [p0, kStart]
      have he := Nat.div_add_mod (LOW - c) M6
      have hs := Nat.mod_lt (LOW - c) (show 0 < M6 by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hle1 : HIGH - p0 ≤ 300000000000000000 := by omega
    have hdiv2 : (HIGH - p0) / M6 ≤ 300000000000000000 / M6 := Nat.div_le_div_right hle1
    have hWM : 300000000000000000 / M6 = 1214453 := rfl
    omega
  have hsieve := sound_sieveBits p0 nSteps j hj_lt hn_bound (by rw [hp_eq]; exact hm43) (by rw [hp_eq]; exact hm47) (by rw [hp_eq]; exact hm59) (by rw [hp_eq]; exact hm41) (by rw [hp_eq]; exact hm89) (by rw [hp_eq]; exact hm73) (by rw [hp_eq]; exact hm67) (by rw [hp_eq]; exact hm11) (by rw [hp_eq]; exact hm37) (by rw [hp_eq]; exact hm31) (by rw [hp_eq]; exact hm53) (by rw [hp_eq]; exact hm83) (by rw [hp_eq]; exact hm97) (by rw [hp_eq]; exact hm107) (by rw [hp_eq]; exact hm61) (by rw [hp_eq]; exact hm103) (by rw [hp_eq]; exact hm109) (by rw [hp_eq]; exact hm127) (by rw [hp_eq]; exact hm101) (by rw [hp_eq]; exact hm79) (by rw [hp_eq]; exact hm113) (by rw [hp_eq]; exact hm71)
  have hg := all_chunks_ok c hcmem hp0_le j hsieve
  change Goal (p0 + M6 * j) at hg
  rw [hp_eq] at hg
  exact hg

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 :=
  main_proof
