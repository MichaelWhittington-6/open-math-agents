import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1

/-! Finite verification of Sierpinski R2.H2.R1.H2.R1.H2.R1.H2 on (4*10^17, 7*10^17] via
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

private def LOW : Nat := 400000000000000000
private def HIGH : Nat := 700000000000000000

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
      match checkPackedMask p0 M6 16 ws 0 with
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
        cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 16 ws 0 with
        | none =>
          rw [hcm] at hv
          nomatch hv
        | some clearMask =>
          rw [hcm] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          have hcm_bit : clearMask.testBit j = true := by
            rw [← hv.1, Nat.testBit_or, hbit]
            rfl
          rcases sound_checkPackedMask _ M6 16 ws 0 clearMask hcm j hcm_bit with h0 | hg
          · simp at h0
          · exact hg
      | tail _ htl =>
        by_cases hgt : HIGH < r + M6 * ((LOW - r) / M6 + 1)
        · simp only [hgt, ↓reduceIte] at hv
          exact ih wss2 hv r0 htl hp0 j hbit
        · simp only [hgt, ↓reduceIte] at hv
          cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 16 ws 0 with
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

private def certChunk0 : List Nat := [0x1b0000028cb11375d000004000003f2c1c0678000530000bff4c4212df,0x10000021474d4a02000004000110f1d33c978000010000f4bc9c6ddbe,0x2c000002d1d480cd2000da800006d074259a6,0x4000014f13375524000ad0000056c38c24ed00000400004902716776400001000000b47449eab,0x4000014722177aa40000100002514740b271,0x800f5600000062c4688b800079000003ccd88e12e,0x400031ee2249b5bc0000100000538105fed8,0x53000007cc7522621000a60001a9614f418c2800001000011e8384435d80000400000841d03f9f000010000035049c0d9cd,0x80003e00000064a3efbd4000350000123c889ccf3000094000a7f322208bf40001b0000028cb041fd5800004000045e400ab8de000ba800005d07417443,0x80011c00000023628c16c0006b000cff0cc468a5600000400016634a1a030c0006b0000035c4c316d0,0x1000004bc38d4e0780647e00000763624b6e80000100000a744c4961b00000400298424a02ee2e0016a80000b5074096e6,0x800004000011a4a48f574000530000029c4cf9d100000040000e022716e1b0000010000015d0047d60000004000014d1d0fd05c0006b0000035c4c11093,0xb00008dfc88dc6aa0000040000bda4521300400001000098f8603bd27,0x10000021475060cb00000400002551d3fa3b4000c50000062c4cde51d0000040001887402ee894000010000044c389f3b5000254000012b091d260000001000005a8385478d,0xb000000b4751c81180006400000724a3f36ae000130000007928c860b0000040000166042929b800001000006282468d58800378001026d1d09688a000010000045c7404ce5,0x4000014e04436c0c000010000005c4cc275400000400002740906766a0005f00000edd280b86c,0x4000288f0e41d6c20002b000000690004ee2,0x80044a00002241d361c6c0000100000538101daf0000004000012f0e02f260000010000005c4c0449f,0x4000097027496ab00000100022978612566500000800004f631489fb40017e00000bf424fdbe5000004000007b361d968c00001000000b47461e19000004000022c090a7d880003b000001dcd81cf11,0x400015a6541b9a840000100000418100ca568003b0000000213027de000001000004b84c08f44]
private def certChunk1 : List Nat := [0x2e800001751d2a6050000ad0000056cc40df60,0x80003e00000064a47910c00001000012409d079ba00000400032fe1826033c000010000059c38913f780012e000000a4a1bac600000100003910740de64,0x20005900000020ed0aa9100000400001460429942a0000f8000001928603ed,0x2000058000000928b55f68002dc00000022c1b96200000100002fcc7461021000004000007b361744f2001bc80000250ec583b50002ec0003ed3540dae2e000010000045c742807c,0x20000f8000001928d9ee00000040000a77402c0d1000001000401244c3a8b780003e00000064a0c1c4600001000018204c0b410,0x2c000002d1d3ac2cc0003b000001dcd8e98d480002c000001e4a3a1a9c00001000009d024d0a170000040003ade180b6ffa00067000000084c2229e,0x100000214751019f000004000004b1d368bf8000010000dbb860cedcb000008000007d1d2c693000001000333584c0d14f,0x100000df83924a5e0006700000339134637b40000b000027e53cdc621000004000287e360c48e00000100000ed47430720,0x17800001662710686c0000100037c604c1d451,0x200001000018a04d03de5004dbc00026df313f825e0000100000a604cf5a1100000400547ec3b290d9e000a780000538d8a1c1600000400301a04f0f19340000100000418100a257,0x40000185593f213a0000b0000001874e2b8680000400000de1d382cae0000b000000187494b69000004000fb9813244bf80011600001164ec6c3b0000004000047a0e0984fa0000b00000018741b9e80002540b2ecb309064f3e0000b0000001874019b6,0x800a6000000024f3de1740000100002f1874bc71280006c00001122c1ced180000100000418106fdf680019401932974a07e5fe0001f00000e8d280e32f,0xf800001751d45b196000010000021074f1dd1000004000df1813363db800001000015b860c7b7a0000040000970273072fa0000b000000204ca68010000040000107131e5cdc00001001978ad2876fab00017400000bb3b14146e0000100000210740292c,0x40007ba527431e1400001000005386085165,0x1000005981122a980000040000bc61d3c58980019c00000ce44c879c800000400033f33609cf520000b000000204c009ad,0x80050400000023b4624420000100000e2874e632100000c00634164a380a30000010000051810c0ecc0001bc00001bd1d19776000001000015b86029d520000040001a80270771240000100000f48381050f,0x8d4000046b31468f2c0000100000458110f9f0000004000022c0922f3600009d000004ecd81eddc,0x49000657588909b93800004000049e1d4247fa0004b8000007928faba30000040000087593c8c28000010000021474a6160000004000263e18190ba4000010000051c885a02b8008d6000000a4a11f6fc000430000021cd828c2a00000400002551d05b7240000100000214740e3c0,0x448c00022473142c2cc00001009bf22c88f9dd000002c000002d1d2fbf2c000830000041c38ba40a000004000016604189d7c000a7000238dc24241ac,0x4002916f5449fef400001000004b84d0024e00007c000048a223b6eb8000010000060c38d1d7c00000400001160e2e225e0022f00000009008ee250005f800002fd091b2c7200001000003d04c5d34c0000040000106041551160000100000c204c4ed33]
private def certChunk2 : List Nat := [0x80000400001d81346f5b000004000040d98ce06918008bc0000002402492320000f80000009286abba00002c00000f31d17736800001000015b8605322780000400000f4131104080012e00001c5474343530008d4000046b310af582000c500000008d82279e,0x80000400003081343a54c00001000016644c82a8b00000c0002e274a187d42000010000045c743b310,0x2c0004c6722430e0000001000000fcb0ce8da,0x75c00003af0e3f8c380000100006b8c74fae440002b4000015b0e3561da00001000002107484a44000004000095e1812e53000095000004ac24395df00000462700fe400dc90e0000100000210742ae77,0x80085a00002163b4975be0000b8000005874f6ea08000a4000000e4524500e000010000053cb084f910000040047dfe4012d55400001000005f810388ae,0x4001ec4740329aa4000010000dcdceca43fc,0x1bc00001bd1d42f8d00015a00000ad424e123b8000040000183452e92fc000010000044c387590f,0x29c000014f09498c1c002050000102cd87c74d,0x4000061a2246f9440000b000000b474ebd4080020e00001061d35514c0000100000e8d28b81f300002c000002d1d213b700000b000000b4746d611,0x8001bc00000021d4166da0037e0000000874fd389,0x400001660435d7140000100a3e1ac8881bb5,0x1d700000ebc387ee1e8003040000183361f3f660000b0000001874050cc,0x100000598245109500051c000051d3b0cb4ca0004700000008d80c6af,0x2000010000021074c37420000040000737402abeb00000100002c8d28a3b438000ee0000076360adc4800001000012dcb02b2d0,0x800de40000004454611100009d0000225c88ee3c3800dfa000000c1d368a6a0005e8000000914a7edd0004f000002793b1a59240011f000062ac88535ae8002ea00001741d138be80000100022b1cb041c47,0x10000059824c586f0000040010cba272d2dcc001d700000ebc386f6a1,0x1000005981117c2500000400003b51d310032000a780000538d847143,0xad0000056cc518d260000040000017133793140000100001a1474d44b500029c000014f0918f8e6002050000102cd83c29d,0xd4000048f2246c2440000b000001653cc2df700002c0000647223056820004700000008d89e70000037800035c51d24591000010000003289c74051,0x40000017133e1668001bb000037644cb08bd00000800003363b25393c000010000005c4c88de2]
private def certChunk3 : List Nat := [0x1000059ac24b978b00000400082f21d1bc394001d700000ebc3869a66,0x400001bd1d39106400001000015b860b3b3e80000800001b61d156b2c00001000035fc4c30efc,0x40000f57403b3ffa0000b000000204cd6fe20000040000f8e181c646000001000009d0245022d,0x80008000084ce4f439a8a0008d00000009650051a000004000012e133ca3040000100019010ec9834c,0x100000b347521cf0000004000c586312c4930000010000445cb09f692000004001e47e181ff61e0000b000000204c4e19280002c000000813014ad800001000006381000b23,0x10000063810afe978000d800000025909b74c00001000008b024135ea,0x4000014e0438c27c00001000045709cdef310000040000490271ad8ca0000b000000204c4fc4f000004000012e130fe86a0000b000000204c10088,0x100002578611cc7000000400001060445f6760002900000039150804680036e00001b61d33bb360000b0000001874a923700000400006092711dae400001000005f8102f999,0x80000400001d8131421420000b80000058743818a,0x100000ce44d12ef2800004000014f2c206fce0001f00000e8d2869717,0x4000014e0444c9e00000100037c604ce9de6000004000047a0e312160000010000133d28a00c580003e00000024a2471f800001000010fc7452f69,0x4000012e0440666c000a70000053c2443f000003d000007a14f1074aa000010000059d0006d16,0x95000004ac2520bad0005f800002fd093dcb1c001d700000ebc38d420300002c000002d1d1622120000100000530744ac24,0x80012a00000944546283000001000000b474fd98980000400002d4453f558e00043000000204cba0090000040000339132b8e4c0000100001978606b1bc01bd3c000de9f3109b9fc00001000025786005bc4,0x4000003f2c48d52200001000007604cd770980022c000022d131700c2000058000000928133b3,0x10000121874fe1470001e400000f3363678ec00001000ed01cb0846d78004f2000013c3b0f7b7a0000100007b14740a6ec,0x1000008b024ad5ba00002c000005c13266d280000b0000191c8836a5600002c000005c1306808000001000006f474149d7,0x200001000011790119af500000400002cd453b710c00001000004b84caa7de0001bc00001bd1d26c3d00002e000005184c90bf800002c000005c1320acec00001000024c84c7f6a3,0x3e2c0001f1644cf9baf0034dc004707b543d9f6800001000d075cb0f5c1a00002c000005c132dd92a000010000170c4cadcad00002c000005c130f116000001000006282423f2b,0x4000010713377ae2000058000000928730d5800d9c0000002400c645c00001000005a83821037]
private def certChunk4 : List Nat := [0x274000324b2246b5b60006f000000087483f7c800a4a000000e4513adc20000f800000092842a4e00000400045be18039fd40000b00125c1c8800ff7,0x80062400000023b42e478000710000584cc4e862f00000400001060423cdcc008a10000450cd87058a00002c000005c131b2de8001120000a2b42464cea,0x4000012f0e3576b20004700000008d86341f,0x54d00002a69134378bc000ad0000056c39005de00029c000014f363bb66c0017e0000e2d424c7f570000d4000048f22274af80001b0000028cb027dbd,0x40000304093a359c00001000009d0246826f8002b6000015a450d0d4c0000100002b88881513000000400046cc1304329000001000004bc24062df,0x200001000002107469ebe00029c000014f091a0594001030000081d142d335,0x10000121874f752d00006400014e7313aeb4000001000004bc24e177700000400001160420f4a00000100000df83870c5b800dfa000000c1d17145c00001000005982424ea1,0x4000016604405f000003b0000869cd8cf49100022c000022d132e0904000010006df98387b8b200017000080a91319a9700000b000007947427684,0x100001ca88914d49000004000066d1d37aa0c0000100000bf49c42fdf,0x2000830000041cd90d637000314000031a3631d8e800001000008b0242606a,0x4000017e1846a9c8000010000ed0cc4fbdef00075c034f04b0e284bdc00001000004b84c8b98280003e00000064a1bb4e000001000077504c65d7d,0x95000004acd8fb8c08000040009e8d1d2bf3700000b000001704c39c37,0x1000837b888559ef80002e00000161d1438d40005f000002fd282080200000400001130e0565700000100003bb0c40fd0e,0x80000400000841d40bfa000001000005a838a63b300000400000d7400e02200000100002b1914317cf,0x400000171338113c000010000005c4cc187d0000040002b7c1327207c0019f00000cfcc42c31b0001ac00000d71306f92400001000005a8380ab8f,0x10000044c390b48b8000e600000064a3fad2a006ed80000018b0f81c28000080000042593257ae000010000083514b250b00000401ac7871325997c00001000077504c5e88a,0x101435e249c8aae200002c0000a251d12ce2e0017480000060ec1c3d60000040000eec3106807400010000003289c00d74,0x1000005981104d01000004000002d1d35fd6a0006f0000000874c28c7000004000018a09160f9a00af60000af644c259c4000004000006b4a08e73e00af60000af644c18c21,0x75c0006ab70e3f22b00000b0001319c88a1fb7,0x19f00000cfcc52641480000400000de1d3d75c8000010001681a18c87638008be000001a402e31580000100001f3cb08bbbb]
private def certChunk5 : List Nat := [0x1000000fc60eb830000004000018a09316acc00001000001bc60af8d7000004000166b091a03540000100000cb88855df7,0x1000009d0251f7b300004000000811343de3000001000005981106c5480002000000023b409704000ad00009ccc38d2d6300000400003d20e2c424000001000001bc609d67b00000400001160e259f4c00083000076bc384a0e500002000000161305a32c00001000045709c12d75,0x4000030409473dd400001000010004c5dbaf00008000000411310c52e0000b00000018743397e,0x10300014bdc8911717000004000022c0943f756000010000170c4cfe5ee000004000047a0e28a374000010000041c4c816c3,0x200000016133ae45000008000000584cca8bc00002000000161324ab6e00001000112004c7e5d60000200000016131850680000100015eb074393840000f800001751d07f6ee000010000053c4c0072b,0x400005301339c09000001000008b024d2e7a00010c00000873630d29800020000001044c9cefd80002c00001e51d1eb55000001000001bc60327f4800814000040b3602210000001000014c04c01c94,0x277400013bb3131ca0c0062400018904ecbeb370000200000016132ae0ac00010000002044c8096c,0x8000004044d0f39c000254001a43b0932d1a4000010000044c38bc55b000004000006f1825bf7400008000000584c8aa9500002c000002d1d21438c0000b000000b47405577,0x5f800002fd09484ed000001000004bc38c53d70000040001239272e11a400001000000b474b5ae1000004000002d1d2941b8000010000060c383dc82,0x20000001613467d5400001000001bc60dc56d000004000006f18163c8c0000100020ff8604f652,0x20000002044c4605c00000400001130e0590e400008000000584c06b17,0x20006080000018ed1d3f70000040000ccf18424910000830000041c38ef714000020000001613397c4000008000005184c9411d80002e00000161d0ff5300017e00000bf424209ed00000400008da3606e1d800001000014c04c19c2900002000001461303a8c80000100001bfc600e17d,0x800004a844cea40900000400004b72c07bc8000020000002044c092ab,0x400000cf18418620000010000027c74e40ca0005f800002fd092d9ef800001000010bc6053f8b000004000141f181428e000001000001bc602f6af,0x2001fc00005f44eca44c300008000000811322d8840001b0000028cb045b1a,0x20000001613469454001120002711424a223c00020c00001070e20dd90000010000063c600c2de,0x1000000fc60f9ae50001ac00000d7133ce98000001000014c04c0db30,0x400000171344cfac00001000010004cd60bd8000fa000007c1d2e4368000010007b5f9005fefc0001ac00ce8771316fa18000010000053810565aa,0x200010000004584c1c4ad,0x4000ab0f182964f00000100005f904c4b7da]
private def certChunk6 : List Nat := [0x40000e441d43d386001120000001874ff4e3000004000065e18306bd000001000039107406b8e,0x80002000001821333af68000010000005c4c9175a000004000029d1314344c00001000001bc603bb28,0x400004001348266000001000018688912977000004000006f18369ce600095000025444c946ab,0x830000041c24efe9700000400000171329f6f00000800005f44ec9d8c5000004000060f18213c08000010000005c4c0e9c4,0,0x8000f8b044cc472b00002000000161313ef00000100002a6844c14451,0x80002c00000061d3dd6e400095000004ac24b77630000040086bbf182cad34000b800000b844ca1d9c,0x8000000584c8815a00004000005c11321884400010000017044c01ce9,0x100005c004d0b02000022c0000170133e437a0000300000080ec8e0e1,0x3b00000338d900ba50002e000002e11338e13800001000031404c8ef3e00004000005c1132172600000800002e044c7f514000004000006f181f80dc00001000011e83878a2300017000057b11306047c000010000059c3807597,0x1000008344cfb7410000040045b80132820bc0005d000002ecec63f82,0x400007a7364a09d800001000c4f004cf37b70000040000530133c8f7000001000008b0248a301000004000016a0e1200fc00001000a9a004c0a627,0x40000017133f8cf40000100005c004c7b169,0x20000800002e044cc7d93000004000022c092646e2000b800022dc44c7ca5480002000189e113170b34000010000060c38591a0,0x4000001713337450000830000041c24c9a0c000004000170013317044000010000ed0cc420aa6,0x8002e000002e1134892d800001000006381117be78002e000002e1133fe5780000100005c004cfa33c0000040000116043b623200008000006084cb113e000004000001713277a740003b00000338d870e1b,0x8002e000002e11348772800001000001bc60216bf80004000005c113042fb00000100000538380cc58,0x10000005c4cde8d200000400000171337a1bc000010000045810294b600000400000171309430400001000211004c01703,0x100000f4838fb99e000004000018e042bbebc00001000010bc608a8b9,0x40000166092d66e40000100005c004cae7e100056800002b5092a2e7c009dd00004eecc4912de000004000014e041f88b00000100002e144c7a47a80004000005c1131c67d60029280000039145bbd4]
private def certChunk7 : List Nat := [0x40007c06312fd2040000100000628248d6ee80014c00000041d116c0c0001b0000028cb029a33,0,0x40000e441d3cf9d20000b8000005874d5bdf80002e00000161d3053580017e00000bf4246f6b1000004000a38f181bb2ba0018200000018ec02c43,0x56800002b509373ae000001000001bc6052716,0x40000010113367e80000010000147c6083cc3000004000007b3608821c000b300000b34c4126ee,0x80004000000063b4293aa00008000002e8ecb8abd000004000006f1814e3c400001000001bc604032e00020c00001070e0692a800001000008b0240a30f,0x40004bff0e0fcd0c0001b0000754cb03e754000004000db2e180eb230000830000041c2435b37,0x1000001bc612611a000004000061b3644eef400001000004b84cfcbc2000004000006f183db41800001000001bc608efa3000004000006f1821c3840008b000022c4ec853420000200000016131cae34000010000027c604277b000080000008113033ab000001000001bc6007108,0x2000019c1133c67e800001000011e838e29300000200000016133726a8000010000059c38d2a4e,0x4c00000bf4a1458f80000100007c744c3ce84000004000017e040556e80000100000cb8881137e,0x200008000008044d0bc36000004000014f40284d80001d70001aadc38781f5000004000006f180a2e6400001000010644c23ffc,0x2000db800006d8752634080000400000de2c3cc36c000010000051c4cdf07100000c000388f4a1e264a0000b00000018744a28a000004000027f180ccdca00010000076044c15899,0,0x200020000002044d10de7,0x4000014e043610480000100005538b0bd838000004000053013273d5000001000001bc6013e63,0x20000100000300ec582e580002000000023b054668000010000005c4c139aa00000400000274a04ae40000010000023d000aa1c,0x8000400000ce113442a94000790000299c8838ed5,0x100001ca888db07c00000400000171332318c0000b000000b474aa567000004000056e1824737400001000004b84c0cc67,0x20000f8000000928a3c29000040001b32113258b2000001000004583869577,0x1000001bc60e77d300000400072c71d23d36000001000000fc6085067800a2600000161d1eac2e0002080000008ec2c5f8]
private def certChunk8 : List Nat := [0x10000053810fab1300000400001bd1d39cffc00001000001bc60e68c1000004000166b092f8330001120000a2b424bd0e680000800001b61d08730a0006080000018ec1533f,0x1000031404d20819000004000015a1d37eb8400008000000584cc165e000004000012e041d9e0800008000000584c55c5a,0x80000400000c03b41163400001000005a838b9c2c0000200000016132c684400001000308004c8d096000004000d53f181060d000001000005982440ca9,0x4000308e1844ea1800008000000584ce4eba000004000006f180c4fd400001000001bc600c5de,0x8000000584ce4113000020000001613366cb000010000002044c70da7,0x10000002044c34099,0x40000107132363d01c31e000e18f514438f6,0x8000000584c8444080067c000033f311b9cda0000b8000005874643a8,0x80000400000841d444d2400001000006f47510c2a00002c000064722246be2000010000021074587f080000400000841d091f6400001000001bc6008f68,0x1000001bc610ccd100000400001670e42cc5c00001000001bc60f1cfb000004000006f1839b41800020000002044cbc2ca8000f400000062c1dba8e0002b00000009005214c,0x400003040948f1d8000010001c0404c70ca20002ec0003ed3541b215800001000005981065d6e80003e00000024a10c16c00008000000584c393de80003e00000024a0df23c00001000001bc600856b,0x6c000007a2c4674e20038900001c4cc512e500007a000007a1133a279c00001000015b860a3f54,0x4000006f183289320003d80000008d89a06b000004000022c0912936c00020000002044c3ffc0000004000014e0408417c00001000013c4ec185cd,0x200000201131baf3800001000088dc381d564,0x4000014e0e2dc4e60000b000000187498c1000000400006ca1d230aae0000100000378745c2df0000f800000a61d08c360000010002beb86013845,0x4000001713306bbc00001000001bc60b6fe300000400000171323bde000001000001bc602d66d80004000001011308c75800001000004b81006839,0x1000000fc60a061200000400000171316a5da0000100000a387456b3400000400130fc2709a4140000100000df8380a0fb,0x4000006f18455e8c003fe00001ff5149d2b5000004001f81e4a21d18800001000005a83848772,0x95000004ac24ffa0c00025c000012f45326a880000b0000079474c816e000004000029d1322b74400001000001bc605f719000004000014e04139dbe0003080000010ec12720,0xb00000aac75190c7]
private def certChunk9 : List Nat := [0x100000c704d14f79000004000006f183240700015a00000ad42499e0500136c006ddaf221be99000001000004b8102a7df,0x1000001bc6122013000004000013d31454b780008b000011644cb1b0f0000040000017132aa9f400001000010004c786f8000004000014e0e19b9200000100007c2c384f428,0x100001868888dd9c80002200000083b16ff3c0000100000f4838429be,0x400031ee2244c1f60000b800000587504c24000004000006f182e2b200000100022978d85eee0,0x8000000584d04a480000940001487222bcecc000010006071c4c45eaf000ec00000761130be4500001b000000dd6424dd4,0x4000003f183af98000010000002044c566550002b4000015b0e109c600000100002afc603e46b,0x400005301348de0000001000001bc60f0072000040000112113327df8000200000bf044c830840000200000101130f36a000008000000584c1ed57,0x10c000010d3137c79c00008000000584c8dab6000004000115c27135dac000010001c0404c42b95,0x100001ca888ea97400020c00001071d30cd2400008000000584cb19e100000400003d20e18a8800000100015e5cb031dae,0x4000037e0e274a320001f00000029287e4520000400000ec1131ea25400020000001044c4222d,0x10000117d001ac5d,0x100000de4ecdf5cb0002e000002e1132c2cb2000190000539cc49463f0000040015ec013106b8a00001000009f16420fc900002000000161306c1c4000830000041c24152a7,0x10000017044cc17a90000200000b811327b9f60000100000378b06e3ca0000040001700130d4714000b800000b844c272f7,0x800002e044d1f568000004000020d132fe694000010000123c60a59e10004480000225091956a8000010000083810477ef,0x40000790133a8c8400001000a9a004c673e300000800004f63113cf520004300000009001fdf4,0x1000005f810f18c800000400029af182126380000800002e044c30a1b,0x1000010004c4f4a6,0x800054d044cb4bf00002e000002e11319a4f8000b800000b844c19ef6,0x17000057b11340525800001000385bc610127680000800002823b39f46000010000017044ce29ab0000040007010131a12300005c000084444c4ec62,0x8002e000002e11312647800001000005f8100326b]
private def certChunk10 : List Nat := [0x400000171341321e000b800000b844c709fd0000040000c50131a462c00001000004b84c4b513,0x4000053013297aa40000100001e404c11115,0x4000006f183c0d5a000b800022dc44cb40348002e000002e11325744e000b800000b844c4ea7780008000000063b104f50000010000005c4c109ca,0x400f3d601349154c0000b000000b4750d308000004000018a093cca8c00001000008b024eb6ab8002e000054d1133aaeba00010000017044c697718000200000b811315669400001000005f8603511c,0x80010200000103b4726be000b800000b844cece768002e000002e1133a5d28000010000005c4cdb02b8002e000002e1132982a800001000000b47495a0d000004000170013242f0000001000000b474413e3,0x1000004bc6121b958002e000002e1133e9ad00000100000518104cd82,0x1000000fcb10318c0000040001700133faec4000010000062824c62b40002e800001751d2329aa000b800000b844c8431b8002e00008b7113197e780000100000598240f010,0x8000000584d1356600000400002740924279000008000000584c85e1000020c00001070e117fe000001000010004c37b6a,0x1000018dd2923d6f00000400001830e3e386c00001000004bd0025901,0x100000cb8892805100002000000213b4624c40011200000894250732700020c00001070e33bad40019c000019c44ccbfb1000004000072a222ee85a0008b0000045cd80121f,0x200000016133d53c400112000008942467ffe00002000000161313b32c00001000024c84c37723,0x29000003dd287ad3d000004000011604109bf40008b000008b44c15fa2,0x4000018e0443db1400001000001bc60108c9,0x1000001bc6056cf6,0x100001e404d26c1380004000000063b195ffc00020000002044c2ea84,0x400005301335b3a20000b8000005874c5c0b00002000000161323a72400010000089044c640ab000004000006f18047c100000100001e404c0fa5a,0x200000714c5153ec,0x200001000002107527c72000004000338013491452000010000021074c778b000004000012e13290eea00020000002044c3fe9c,0x800004000040f2c46f5600006f000006f474fe5a38000400067d211339cdb4000b300000b3474cfb9c0000040000f6f181e2a98000010000009d28722f4,0x10300014bdc88200cf]
private def certChunk11 : List Nat := [0x40000017132bf36c0000100000214747705980022c00000122c0550e400001000001bc60001c4,0x10000005c4d1f66400000400093692722891c00001000001bc6058d40,0x9b0000962d8c5c19900000400000171316e676005e680002f30c4513ec8001bc00000021d07f31c00001000014c04c1dd33,0x10000051c88d1b36,0x10000eb7860fe0328000400000f41133c14a80000100000204ec8b9950000040000017131ff1ee0000b00000018746e44380002c00000061d145ba2000010000e3190003d14,0x4000040d98c3dfec,0x40000008113427f8000001000001bc60eb50d0000040006feb4a202d1400020000001044c02914,0x20000001044cf8277000004000003f183692d8000010000123c602fb39,0x1000003b044cf32a1801bc200001bc3b29aff8001e800000f444c7e02800000400000cf1819f61800001000000b4745a36a000004000014e0e0d2c0c00001000000b47429680,0x4000048f1835c35000001000005383849bcd,0x200000016130518740000100000568741301c,0,0x4000014604462be000008000000584cbd57b00020c000137309145cc400001000014c04c431910000400000081130cee340000100039090740ba6f,0x20000001044ca8ad480000400000c03b29b18c00001000008b0249a46000000400002740920073000001000031404c26d22,0x830000041cc4d5ea1000004000007b36227b800022f0002ef2d003bf2a,0x80002c0000008132f74420006f0000000874949870005f800038b5091f6ecc0000100016c7860707d0,0x20000b000000204cbd1c980017a000000245163ace00005800000092849dbc0000040000146040b50ec000010001d78c881f80a,0xb000008904d203b080000400006ce403744fe0002900000039142bc95000004000013d310507cc00001000006381013fc4,0x824b7c00000024a3d9d2c002e70001b92c24edfdb8008be000001a402e270400001000005a8388117b80002e00000161d14681400001000045709c4606000000c000011b4a0ec8ec0013c000009e4ec34a97,0x20000b000000204d2728a000004000072a221e9c3e000010000045c7473ab1000254000161f0906f0e80003e000005d47417300]
private def certChunk12 : List Nat := [0x80002c00000081344b4f0000830000041c38ea29580002c000000813359574000c10000060cd82976a,0x40000274093c2420000010000053810e45a480002c00000081326d06c0000b000007947482653800f14000bc7b3119fad4000530004f45c743a987,0x47c00018ab2224906e001e90003a42cec34c53,0x3b00001148891862c000004000002d1d1f1158002fb0001064c880583a,0x1000000fcb0d761680000400004fe2c35aff400001000004bc245f58f800f8a00007c44514662000001000004b810003d9,0x1000014f86106d2980002c00000061d3bed04000350000123c88cc1b780000400006fc1d300fea0002900000008c413a62,0x2540000827223fc8a000001000004dd289d082,0x2000010000021074c94e10000040004ddd1d2a7292000030002728d28262d8,0x4000c48e4a2f58640000b000024cc88acc258008bc0000002401f4e6a00001000008344c364e4,0x100001ca888d643f8000a4000000e45229b1200043800000090081a22,0x20000100001660ed0c8d8000004000018a093abe740000b000000b4747be3c00002c00017e54f1c89d8000ad0000056c382849800016400003a04f047fa80011f0003f57c8801117,0x4000056e181d3c1c000010000036c7455002,0x20012300000009651913a00002c00000f31d2696620005900000008d801662,0x20000100001bf074a2020,0x1000018688881fd40000040001e3b221ea2b40000b000007604c55a35,0x80000400000841d46a40c0000100000cb888baa4f00010c0000087362cf2780004300000434c457e4f80000400000841d1554000000100016b58882a28c,0x1bc00001bd1d3dc3d4000010000051c88a813e8004bc00000022c27a544000c10000060cd84b3ba,0x800004f63122ee32003e280001f1114600a180022c0000002310dbd480000100000a3cb004941,0x80017c00000064a4133d00000100006ca928c7b6f00010c0000087362f87c6000b300000039142822c,0x1000000b47520de800004000020c1272c5ee40000100000df8388b70e00000400001130e13976000001000004181028f8c]
private def certChunk13 : List Nat := [0x100000f4839114140000040000166043feaee000398000001928c3c0c8007a400000041d1fddf4000010000005c4c6efc9,0x20c0000107311a018800001000098f8601807b,0xb0000ea74743e02e,0x1000199547488fc6000568001574d09176174000a70000053c24394ab80000400000841d0c76b000001000048e49c282cb,0x20022f0000000900bb8078000f600000023614d232000b300000b34c42cddd,0x1000011e838c387e0000040000017132ebe740000100017e38b05ff19,0x2bd80002bd913491394000010000063811105a000000400004b72c39d9cc0000b000001704c0d6ba,0xb000003cc747cdb8,0x80002c00000061d47ded00000b000001704d0e1c200000400001160430e41c000a70000053c249976a0002b4000015b0e1de83c00001000008b0241fa49,0xb000001704d22c8e8006f200000063b4543460000b80000058744f9fd,0x20035480000010ed21f5400002c000005c134705460000100000378b11636c80000400000841d3aa5b6000010000021074c105b000004000017e182a2e780000100005a4d64200d5,0x100001b28749cffc00022c00001173616f57e0008d000000c9280b8ea,0x20001f00000e8d2909acb80012e000001e4a3f88c000001000004bc248208c000004000072a221469680000b0000010d64354db,0x6c000007a2c433c3400001000005bcb05e5eb,0x4000016609161198000010000373d283b0cf,0x10000005c4c12e96,0x4000049e4a251bba0000100001d70744524b,0x800004000109636193d4000095000004ac243ad02,0x10000005c4d04741000004000106b223faca8000010000005c4c0eaed,0x9d0000225c890ca950000040007c06313a1aa800001000c415114e6e1080004c000001e4a38e346000010000021074aa6fa0000040001b2a4a24bca40000100006b8c748111a]
private def certChunk14 : List Nat := [0x2000ba800005d074dd09300000400000171321a2c0001120000089424825a9000004000029d1316ccf4000010000197860585ae,0x3000001cd28cd06b0000040053ec0272bbaf60022f0000000900ae178000004000037e0e1005a400001000002fd2826474,0x2c000005c13435002000010000117900b23b780017400000023b1782da003d580000018b02b1fe,0xb000001704d19ae20000040000490273242000000100005df90068dd80000040000166041774340000100041a853c53851,0x20000b00000018752521800002c000005c133d73800000b00008dfc88e802e000004000061a220eba2c00001000011e838082b1,0x6d0000036d14d6a9700002c00045822229c00c0011f00001b28880dbb3,0x2005e680002f30c50c26b00000400009321337ee4c0000b000001704c710f600000400004b72c1729e800001000006381041d53,0x8002ea00001741d3f18f0022dc000116e44ccac44,0xb000001704d10ea980067c000033f313efd360004b8000002928da1f9800004000019431326c46000b300000b34c499bfd000004000186e2218328c0005c0000af644c09827,0x1700001089132b1c3200001000010f87409c56,0x400079562c44a27400139000009cc38ac426000004000047a0e1adae0001120000a2b4243e2d3,0x400001935948f34e0000b000000204d1952e00000400082f21d3b35a000001000078ec88d6cd70004b800007151d319b280000100000c704c9bb2f80037a00001bc1d15e1cc000030000037cec497bf,0x400099081347fa6c00001000009d024e427e000004000053e1829dedc00001000048e49c8e6e5,0x4000017f1d3cadd0000010000059c385f6cf0000040000ae2220b1d7400001000011e838224d1,0x2000010000021074ef7898000ac000001a403bbdc20022f0000000900edecf000004000014604197f2200001000002107435aa880002c0000008130ba96e00001000002107402678,0xb0000209888d3a3b00000400001660434c7e0000010000af5d50d159f8000a4000000231315d0800001000015a18cbb64f80022c0000002312589a000001000009d02491fe480000400002981315c9d4000010000060c384a038,0x4000032e2249cd8e0000100000f204cfe34e000004000037e0e23a1cc0000100001f6d288903700028c0003fad311831b4000010000015d000ba38,0x100028638b0f4a20000004000047a0e321d06000010000010964b095f,0x4000012f0e2d20a60000100000a604cb20a3800004000014c1d25840200001000013f13c43635,0x8001bc00000021d45e03200043000000204ca4749000004000025f2c25cd3e0000100000650c48a5a9]
private def certChunk15 : List Nat := [0x4000013d312ba9e600035000000792845fd3,0x80002c00000061d3b38ce000010000732d28c740380002c00000061d19d9960008b00000008c464746,0x20c000b93f094560e000001000106009d0607780010c0000008133620b0000010000059c38b053f,0x40000274094332f80000100001b2874d07aa80000400000f4132edbce00043000000204c9d1ba00000400003a34a0e606c0000100003b18b01597c,0x1000005f81113c0f00075c00012674a2916740000b00001fc13ca36d280000400000f4132899ec00001000005981014af5,0xbec002305545156de800001000019786011318,0x56800002b50942349800001000018249cd711b00029c000014f091edcbc00001000004583857213,0x80012600000921d427ebe0004b80000029290456880000400001d81323903200001000003d04c80552000004000154e2c1c06fc000010001965474628a5000004000022c09145e0a000b300000008d82cb3d,0x1000001ad3d1b0f70004480000225092c53e40000100001ca8884d568000004000002d1d06c1c40000100000c10241a38d,0,0,0x10002f87860d52080000040001bbe4a19683a0000b800000587463978,0x1000009d02512938800004000025e2c356e30000010006e71cb05cffb,0x1002512302519a89000004000022c09464006000bf000023d474b5aba,0x10000041810ed20d0000040000f8e1830b00600001000007a0ec7e27c000004000012f0e0e6ee40000100000e8d28285e7800c4600000024a04c120000010064b0388812dfb,0x4000015a1d396f56000f9800007c874b4c4d000004000018b22122ecc000010002efa84c128f4,0x400003e14f3cb1ac000010000044c38db583,0x1000000b474fe375,0x1ac0009fab1330c6e8000010000d7e44c8e1788001640000002361af64a0000100001179004d371,0x10000009d28da97e0009540014b270e2583d8000ba000005d47479185]
private def certChunk16 : List Nat := [0x400001160e35c1240006b0000035c4cb343c00020c000332d31237ec0000010001587c246a3ad000004000037e0e1460c400001000008351428e9a,0x80000400000841d2ec67000001000041ac4cacd8200004000001662723dce800001000006381068b438000040013ece400e8c8200001000002107427d60,0x400006ca1d475c340000100006ca928f92a900000400004b72c240f1000001000000fcb05b93c0000040000b85131606bc00001000041ac4c34767000004000016a0e096cbc000010000053810254e4,0x56800002b50928f4ce0003b800001d8d8982c100000400006020e20c2b0000010000012cec7720800022c00002e62211390800001000004581027fc8,0x100000dfcb10953600000400000851d3c1e300002b000010a900a9e0a00047c00018ab222a352000001000005a838802670000040000147131ba32400001000012409c2aac200020c0006f8f09072e940000200000714c403af6,0x4000166b4a40269c000010000083514461ae00002c000002d1d03934400001000004b8100cffd,0x40000167404295a000001000012409c2e87c,0x200001000008344ce4d8080036a00000da3b2bc1580003e00000298747f68f0000040000274091d99b00000100003b788823fc1,0x10000045810be8b68001e800000021311a3e80006f000006f474043b5,0x10000044c39018c3000004000012e133d2bd200067000000084cb71c70000040000ee34a10a37000001000011ecec316c8,0x400032ff13449a6000001000004b810fe43400000400001062c3bfc62000ec000000084cbc3a78000a4000000231250f3000001000019b47437ab5,0,0x400049de1824213800001000004583881d848004480000002131a9c800011200000894246961100020c000332d310fb2ce0000b000000092804b38,0x20009e800004f07478ffc,0xb000001704d230d3000005afbadc2224861220006f0000000874f786d00002c000005c133723940000100011b304cac426000170006438913155cfc00001000000b4741fac1,0x20006500000018b0d51720000040038b971d2e9e2800003000017e0ec26205,0x100000df838e2efc80002c00000061d206e7e0000100015895144e0b6,0x22c000022d1329b7b8000830000041c249fa6e0015e400015e51d25c458000ad0000056c389601f80020c00001073610be6a0000b80000058741c427,0x38800001c531363d000000b000001704c72edf,0x1000005f860f41ee00002c000005c13310d540000100000cd4c48d8c9000004000014f1306b1440000b000001704c17ce9]
private def certChunk17 : List Nat := [0x200292800000391525bfe00017400002e93b37af600000b000001704c97cc5000254000012b09151d200000100009058b04f729,0x1000008344d1a22a00075c00003af0e33aa6000001000008344ccbf030000040000e02272a103a0004980000248744e6ea,0xa70000053c2526de0000004000016f2c3ceaea000b5000005ad14f0d8f00000400002253b38238200172800005c8c4c56ad8001460000012593044e400001000000b474b0793,0x80085a00002163b41f14800001000077504d026a30005f800002fd0927d828000010000cbf8608ea2c00000400001660419b0780000100000cd4c43157b,0x400001ad313f48e00000100000c1024f8c570000040001dd41316b31c000010000005c4c4b86480010e00000024008eabe00422000042244c0ee73,0x3000001cd2821f2e,0x2000010000021074edba280000800001b61d31b23e000010000021074ae62c00031c00004ab1d079d7000001000012409c0bf90,0x40000017131f1d50000010000005c4c593e10001e400000f33615929c0000100011b304c184e0,0xec00000773634f4d80000100000df838cca0c00075c00003af0e2d259a00298000005a93cb1a08000254000012b092bfb840000100000538604e4ef80d09c00000024010c788000010000005c4c13ed3,0x40036d043142e31c0000100000538106294d,0xb000001704c9d8780001e400000f33615a150015340000a9a44c4c7a2,0x40001dd4133e93280000100000538109ca4200017000010891310722c000950000209c881208f,0x80007c000001e4a37494000001000015b860d04c70000040000274092fddc800001000005f81023987,0x4000095e1847c89c000010008599838fa1d480000800000de3b3cd9160000100000378b0edfe4000170000108913382844000010000197860cf2aa000364000b8cb222466a200002000006d87483e61000004000047a0e1a87a60000100000210740159a,0x1bc00001bd1d494ea400001000012dcb12405900019400001953144d1f00004f00007b74c500a20,0xb000001704d24b6900002c0000933223cc7980000b000001704c626478002b4000015b311886e80000b000001704c2a396000254000161f090a5ee00000100000cd4c40f48f,0xb000001704d20e26000004000014e183f1eb40005c000189e44cd091000000400002740910b2e0000010000053838068c8,0x1000018249cc5a238001bc00000021d2fbb340005c0000af644c14a7b,0x20000100000378b0ee59a000004000032e2238f004000010000021cc49b6a480003e00000024a1fcec00012e00000975147038a00075c00003af0e1ae2bc0000b00000c204c4a18e800304000018336060cce0009e800004f0740f8f8,0x8000f60000002363a2ce400001000004bcd86347f00020c0000107090a0b3800001000098f8600b875]
private def certChunk18 : List Nat := [0x100000538610a6048000ac000001a403e2492000010000021074d1e8a0000f800001751d33f45a000058000000928cb09980000400016fe2c0cd9540000100002efcb00c9be,0x2000013d8c4ffc000000040000146042fd1180000100001218746a8e3800004000077c590afc160000b00000378741bffa,0x8002d4000235b313bf244000010000056874ba65a80022c000001a402aa6980000100002dd024a8c0c0000040000b8d130e48c0000010000c7b88826b67,0x400001660949c7680000100000a3c747c82200020c00001070e0e153c00095000004ac2414d10,0x20027180001388c4e9d6800020c00001070e353ae00000100000518109693e,0x10000197860bdf378000fa000007c1d295534000ad0000056c389985100000400012392724df700001f000002ed287e3e6,0x2001898000001928c33db00047c00018ab222d65f400001000098f8608db3500000400010ef36170ed60016680000b307421342,0x80000800001f21d34778000001000002fd28785d2000004000002d1d1d0b3c0000b00008dfc88587410000040000017130cb0c800001000004bc24229fe,0x2000de800006f07520ba280025e00000023b3883f0000010000197860162ed,0x400001670e3a6bda0017480000060ecc6dd300000400004861d30c16a00182000018244c921ef,0x40000017133f99f00001b0000028cb0aded5000004000015a1d13d002000470000000900464b9,0x20000100000210751067f80000400000841d37da78000010000005c4c46ba6,0x16a00000b54c4ec5aa000004000154e2c3693900003d000005bcb0cc2db,0x20000100000df8b0f4e2d800314000422f40295a28000830000041c2494c2b,0x40000737403f977800001000004b810bb5ae00000400000851d1778860001f80000008ec40b2d0000940000736400ce07400001000006b4c4255bf00014c00000a71308920c0004300000a604c080a6,0x80012600000921d494c04000a600000534c51b92200000400001670e3eac380000100002efcb0d4ca8000004000001713326ea0000010000041810b1d5d00000400003b51d19f1a400001000012409c1b358,0x830000041c2445b08,0x100000cd4c498537800004000741f2c1f852c00035000082dc8809796,0,0x10000021c4c732b1]
private def certChunk19 : List Nat := [0x20001f0000001928e4df10002fc000047b1d35b21c0008b0000045cd8523d0,0x1b0000028cb0a346e80000400000de1d25f58e000ec000000084c3b2cb8001e80000002130d2bf600095000000104c1be16,0x200001000085604d25de680002e00000161d475db80000100000cd4c4be98880037a00000de3b1f82d4000010000ab7cb000904,0x10000197860b1ba3000004000003f2c1f9cec00001000005383838084,0x800b5200002d43b230ada0000b80000058745be618002cc00002cd310e5038000b300000ff91423013,0xa600000534c50ed7900000400001830e422c90000010000059c38e776c0002d4000043f2c0f80a40000100006cccd808621,0x19c00000ce44d1a41600020c00013730939d09c00001000005a838d7dcf80001600000024a31e00602aa380000128c4c4cd200075c00105430e0267940000100047d78b0025b8,0x10000069810db76b,0x80002c0000008134178bc000010000051810a46c380002c000000813274894000010000044c380aa95,0x80003e00000024a482e520000100001708d8b4e9900002c000002d1d254db000001000004583894c430002b4000015b0e1bc1100000b000000b47439820,0x95000012a44d003db0002fc0000a73222ac5ac00001000000b474175c3,0x2000430000002929281aa000004000012e13498cd40000b00008dfc891c8820002fc00002fd592f018e0016680000b30744dd6b,0x80002c0000008133c24020000b0000001874b4d7c,0,0x2000010000037874dced800000400001130e2c547c0000100000458387deea00000400001ad3115a4f600001000007604c1fd69,0x1074763e0ecaef540000040000166041962e60000b8000005874570778000040000224130a92d60053300000008d806f53,0xf800001751d467a94000010000059824ea51300013c000009f31337ed400001000088d074cd94a000004000037e0e2468f60000200000c48748cce5,0x100000c704cce6b58002ea00001741d2d8114000010000044c74409b8,0x2a400058774043eae0000010000060c390ad300000f4000016f2c4285a60003b800001d8d89a3a780010c00000081315f1da00001000008904c57135,0x8000007d1d2c674000049000006dc74a7a8a8022860001142361c4288000010000021d0009874]
private def certChunk20 : List Nat := [0x830000041c25209720000040000add313b14a200001000a53a8ec9ebcb80003e00000064a0a3f6200001000007604c23431,0x400003ae3b47e1f600043000000204d0de40000004000016a0e4352d800001000000b474bc60280022c0000117362d48440000100878b78b0a7a92000004000065e18232a380003b000001dcd859b7f00020c000010709135704000010001277860414680001e4000ab1b220de2a00000100000598102ad56,0x20c00001071d493870000010000041810f7642000004000018e043d49a8002190003de1c74865e300029c00018cb091cf8b400001000009d02407b09,0x1000005853d0419480031c00000041d3a9ef000001000005f860d698b00002c00001d81330a0bc000010000a23c38bb23100000400022341d25b4980001b000004a8b093ad980ccaa00001bc1d1742c000001000004fd284cb91,0x2000830000041cd838226,0x20000100000a604cd909e00075c00003af0e1889220000b800000587461f57,0x80aa8e000004a3133335600001000002107449e7b00006c00000a32c04b816000c10000060cd8027cb,0x8000ac000001a4049179e0000100007b1474a356580002c00000081324b20c00001000008b0247b7d3800f8a00007c4451c2a200000100002b1914464f2800004000002c4f0f6df600172800005c8c40df3b,0x2000bf0000598d2925c9800002c0000ccf1348df3c0000b0000257c74adab580012a0000094451539160000b000000204c14ce7,0x8005ca00001723147ff2c000010000e438b054a0480000400246dc4512880e0014e80000a70742bd83,0x4000072a223fad54000010000521cb0d83a1000004000012f0e2bb338000830000041c38764e80000040000116040f0dc80017e00000bf42401407,0x20009d000000104ce398f,0,0x100034b111508d1f8002b4000015b3130de8400001000986688888584,0x2000b300000008d8e53c300014c00001f31d3329c00005300000388c48064c8005ca000017231124e500000100000f48381e4ee,0x10002e3a44cd618a00002c000014b4a17ab4c0000100000458382be31,0x10000015d0100c370048440002423313785180010300014bdc888f5bc,0xb000000b474d5de8000004001a06a1d29c7560000100000378b01f49a,0x4480000225092c7fc60009d00001d74747093f000004000069d59166efc00019000003d9284e0b8,0x16a000d0934c4aae588014e40000a734522624c00001000005386054ff800002c00000f31d1534a800001000008344c076d9]
private def certChunk21 : List Nat := [0x4000032e222994d20005e800000091487474000004000012f091ed0260000b00000018743680f,0x100019c78b091acb,0x400001bd1d461516000010000021074f111600000400031ee2230af08000010000c7b8889627a000004000012f091101240000100008c4cd80b731,0x100000b3810c4ae7,0x400003ae3b454c4e094de80000128c4e23c4800004000018345353d18000010003ba8cc49ebd68000040000cde2c1db260000830000041c246d941000274000075d1d1b27d20000100000378b03f4ae0000040000490270f837000001000015b86024286,0x10000170c4cf14ec00000400001130e1ec21c000a60005fa54c43f772,0x950000209c891512c800314000422f403e83f8000010000045838f1899,0x5d000005d4ecf4ed0000314000018b1329417e00002000007c87464050,0x400000171342aa2c0000100002e144cddb97000004000001713347d08000530000029c4ccc85b,0x2b000010a900a12b2000004000032e22244594000010000063810706400004b8000025d1d1a4f24000010000005c4c60b3c,0x13c0000182222df4e000001000004bc387b8580000040000d7e181b9fa80000100000598243fb98,0x400000171349b976000010000045c749cec30000f800001751d23218a00146000005c8c47bf1d,0x1000012409c9022a000254000082722202f0200182000018244c7460d00000400004b72c1697d20005f0000001928252cc,0x400000171348dc580000100000a744ce33de0004480000225093878cc0000100000f4838dd3270000040000087311633ac0000100000c704c42aab,0x4000018a0949df840000100000f48392535a0000040001f5f18317fd000008000000584c6a345,0x2c0000647220db54c01d450006671c8820ee2,0x1000001bc60b9f9b00020c00001070921a27400001000067a93c4d27f,0x22c000022d132ac75c00008000000584c61cfc,0x1000001bc60ea0ae,0x100000f4839065750000040019cef1838dc3400008000000584c995250000040000c703b224d84000010000027c6062544]
private def certChunk22 : List Nat := [0x8000000584d0dd3d0000040000a671d3efec400001000005f810f7443000004000006f1839d2f00000100002368d8b94ec000004000006f181df7d800008000000584c10cfb,0x4000397013490c32000ad0000056cc44d9b7000020000020113106b420001080000040ec01f69,0x400001060442155c0012300001b4cb0948b20000040000017131a7a4c00001000001bc6036722,0x80008000000811344f300000010000005c4ca610b0000040001ae31d240b3e00020000002044c46a30,0x10000051810f2845,0xa7c000053f363d64c80006500074634c4e80af0000040000017130fa7d00000100000df8380ed32,0x4000053013278c3400001000001cd283dfba,0x1000005f86126faf0000040000d7e3635251c0000100000df838b82550004480000225091c7842001e980000f48742ed2b,0x1000009d02516b1f00006c000007a2c435acc000010000a6bc605e433,0x830000041c245f3cf000004000001713150c9c0004f0000027cc435c71,0x200001000002107512aa280006200000083b3b9ebc00010000002044cc5d710000200000016130bc4b80000100034b111406cba,0x1e800000f444d20ee500000400006ff1832126c000010000063c60a6953800004000020013231c900000100000f48387ce15,0x800020d51d473bb40000100003b18b1014aa8014e40000a7345363f280008300004dcc24cca18000004001b23f2223f6a40000100001e404c7f343,0x20000001044cd1d4b000040000008113346ffc0000100000638107bd6d,0x1000059ac251661e0000040000146043ea80400010000002044c472a1,0x95400087430e1fbf8c00008000000584c7362d,0xad0000056c38e75fd00004000000811339cecc00008000000584ce5f05000020000001613295c2800010000002044c53683,0x4001b68e1847bb0400008000000584d1c084000004000012f0e3187f0000010000059c387db7d,0x4007e0d0133cc84400001000006282406982,0x2e000002e11344711000001000004b810ef2b20001700138bf11333184c0000100005c004c12752]
private def certChunk23 : List Nat := [0x8000d4000000a4a3d9e74000010000062824929f50000200000016130cbfb40005c000084444c2f683,0,0x20000001613334540000b800000b844c983c50002e000002e11325f4340000100005c004c15ec3,0x8000000584cef03c000004000079013300fbc001120000089424471d3,0x200000016132a3abc000b800000b844c6730f,0x4000012f0e415cb40000100005c004cc1e0c,0x4480000225093ea1d80000100000598109a2cc0000040001700131fc42e000b800000b844c1b361,0x4014e4f013489c8400001000010004d175b680004000005c1130de1880000100007d7c600bc1f,0x56800002b50945272200010000017044cfd11d80128200000403b19e1d000001000098f8603eef28002e000002e1130a085e000b800000b844c08693,0x4000014604319a540000100005c004c8b21c00000400000171321e26c00255000012ac3861cc4,0x20006f000100b474f92bf8002e000002e1133b9a18000010000051810a69b68000200000b811316bdf200010000017044c2e1e0,0x40000017134312e000001000292b88855b028002e000002e1131517c40000100000404ec4cb1e80017000057b1130affc0000010000005c4c0ff76,0x8000200004221133c91dc0000100005c004ca8b1d80004000005c1131f55a60000100000b5074245de,0x400017001327c5e200010000017044c8be748001000008b013b136b7c001d700000ebc38392eb80017c00003b74a0b981e000b800000b844c20596,0x40000790133eed3c000010000117d0040df800000400000cf18070cb0000010000197860085e8,0x400031ee2243590c0000b0000289474ca993000004000166b092f57bc00020000001044cab0f6,0x1000014c04cff25100019c00099b32c07b318000010000021cc40e2f9,0x2000360000000964e2061000020000001613379c38000010000051810ad7f1,0x338000067113431302000010000045c74ff51680002200000083b3c7b3c000010001d2bc6097d7480000400000de1d08cd7800020000001044c22211,0x801bc200000603b3e2f08000010000053810b836300075c00003af0e22dd2000008000000584c7eed2]
private def certChunk24 : List Nat := [0x10000044c38c3ec40000040000530132d441400020000001044c2f4d00000040000274090b589e0016a80000b50742adf3,0x4000037e0e47979c000950000209c88cd32c801cea000004a312ed77000008000000584cb3a7e,0x4000006f182cc650000010000063810ac1e40000040000ccf1825bb00000010000021cc485d600000200000016130d1f640000100000538100e0c6,0x400001670e3ea98000001000004b810e834900000400001160412168c00008000008044c126e4,0x1000004b84d243650002b4000015b0e1aaab40000100000458380e901,0xd4000006b4a4092e80000100000c704cff73900002000000161316d82c00008000000584c1ae3180016400000023606118c000830000041c740340f,0x4000010604169fa400010000006084c294ab,0x1000009fc609ffc500022c0000338131c841c000a70000053c24699a4,0x20c00001070e3e51a400008000000584cf6dc700020c00001070e2bd54400008000000584c6a473,0x20002000006d04ed00d14000004000006f1828938c00001000005f8609507c000020000001613209f200000100000418100ad9c,0x19c000019c44c56243,0x20000001613434fa8000010000121875045f00003040000305313ed9b000001000098f860d989b8000080000042590b6df60027180001388c403f24,0x1000001bc61276b0000004000041913284fe0000010000eb309c92a2b000004000061a2223f95000001000001bc6059af0000004000006f180b3ca800001000005a8382552d,0x10000021474dcd748005ca00001723129814000001000000fc6006275,0x1000009d024f62d20002b4000015b0e3d8074000010000147c60d72bd0004480000225092b7ddc0001b000001e8b0ab55a8000800000081130c9d84000010001c5f9000381d,0x4000002d1d4487740002b00189a2d010771f800476000001e4a35a3b400001000000b47478a1200000400000171315eac600020000002044c32a43000004000001713078724000830000041c3819fa6,0x4000001713437fa00000b0000191c89005bf000004000016a0e3aff5c0000100001e404cb831900002c000038a1d2b3128000010000005c4c02cb0,0x80008000000811324ff14000010000005c4c7e4478007a000007a11308476e00010000004044c1248d,0x1000014c04d261ff0000040000147133d21ae00008000006084c9db120001ac00000d7131b99c60000b8000005874453d6,0x200010000004044d03a1b800254000095113190580000010000059c38012d1]
private def certChunk25 : List Nat := [0x408f87a3311233de0000800000008ec04384,0xb300014a0913463dc4000050000002cd86eab6,0x20000100006c253c88d7d00000800009ba1d204674000010000cad474594d800003c00000971d0d3abc0000500000378740368d,0x80000400006fc1d3d638c00001000008b024eb52f0000040052ede2c3537d40000100000a744cd254b00020c000010709299b400006b0000035cc438412000004000012e040dcbf400001000048e49c31e31,0x10000113075125e60000040000b85134321540006b0000035cc46904380017a00000024510149c0000100001f3cb03d108,0x80002c00000081338c11800001000001453c80330000004000014e181ea1400019c00000ce44c6773b,0x8014e40000a73454091fc000010000045810d528180012a000009445332d980000500000378748b67a,0x20000100000374751d7cd000004000016f2c42cacc000010000baa87497bf580000400001d8131e4be6000050000223c742ab03,0x4003979c1d287ab40000f00000b50749bc8b00000800002ee1d24715800001000014f86070e29,0x1000014f860e81810054d00002a6913355c180000b000001704c70327,0x1000340ac74e304a00003c00000971d2a4ba60002b0000006900a7e4100003c00000971d28b5280005c000042244c59e870000040002b7c1307194c00001000004583801e9d,0x800014000007c1d258588000010000041810324fe,0x800002ee1d3f86940000100019ff074f21c60000040000e02273c505c00422000042244c922e0,0x40000490272b3dd400001000077504c795990000040000017131a0278000010000005c4c659c600020c00001070e109d6e0000f0000025c7408183,0x800886000000a3639be340000500004508d8781da000014000000b3619c15c00001000077504c52c93000004000001713149f3a0000100000378b04a117,0x1000009d0251bd18000004000061a222addde0000f0000025c748f6a2800016000000a361c0c3e0000580000028d8530c500020c0000107090bce5e0000100000374741c31d,0x400000d74038842a0000100001b3900c81c000003c00014fb1d2f766c0000100000458107bf70000004000014e040c5e8c00001000008b0242eeb2,0x400000dd1d40f51c00095000225744cc53d2,0x800016000000a363e91840000b000007604cc56df0000ac000042a401cfa460000f0000025c74425ec,0x254000161f092d7dae0000b000000204c5f510]
private def certChunk26 : List Nat := [0x400009b71842b22c0000100001798d881bc3,0x1000005181123ce5000004000056e1d446fae00001000015a04d0db9600000400001160e41fa1800001000004b84cef8740000040003a2513279b2600001000015a04c6c15f000014000000b36120a5400001000008b02444ca8,0x4002c60a1d4404b0000010000051810e085b802634000131b1d33ed900000100003910745094e,0x2000026e8750ffa70000040000ae222434e480000200002f68c4e9b7d00003c00000971d2d1e0400001000008344c743ed00000800002ee1d143d80000050000002cd8289f5,0x4000044c1d3f2e08000020001a38874c695b80003c00000971d16515400001000012409c58183,0x1d700000ebc39155a080000400000dd1d3495d00001f000002ed288ccae,0x80003c00000971d4326a60000f0000025c741db65,0xf0000025c74fc5d80000040000017133f14780000100000c704c7b69f000004000015a1d183864000010000005c4c102a9,0x1000008b024ea4a1000004000072a2215df4400001000022b47435af0,0x8000000584d2141c0000040000edf273c9ee800001000015b874e74cb00075c00003af0e293b88000050000002cd87cacf000004000037e0e19053e0000580000028d85c54a000004000022c0909fae0001e800000f444c15db9,0x1000009fc60e6b6e800004000235b361b094400001000048e49c0a09800002000000213b019f8000001000005f81001de1,0x200000016133c8b5c0008b000008b44cd14ba000004000017e042d507800001000009d0247556f000254000012b09174730000010000051c884b6e7,0x10000044c391fbb3000004000017e1831e24e0000100000374748737e00000400001160e1a7a2e0000580000028d83aa6f,0x40000116044504bc000010000027c60f45bb80000400000161815b51400001000004b81001c0d,0x14000000b3628d1bc00001000012187462b8d000004000017e180fde34000010000baa87421421,0x200000016133e157000001000008344c28f04,0x400000dd1d422ba00000100005c004cdc993000040000a9a11326943400001000009d0242fe7d000020000001613069c540000100001e404c09e7b,0x14000000b362f65e200010000017044c78801,0x80012a0000002312d2b8200010000017044c9448580004000005c1131eb97400001000006381040402,0x400001130e41da9400001000004bc25047fb000004000003f183a1e1000002000001f474686170000400000f4113156a64000010000059c384dd20]
private def certChunk27 : List Nat := [0x80012a00000023149dcd6000010000037474f98790000040000400133bb84c000010000053838513c5000004000027f18090ab8000c1000030444c11d04,0x2000000161341a4a8000010000037474f8f770000200000016133d7a580000100000598249ba24000004000020d4523b93e0000100000358606c1110006700000671130d607400001000003747421d11,0x20000f0000025c74f14c180012a0000002310eb6a60000f0000025c74250ab,0x10000005c4cdbfa7000004000032e222fd29c000010000005c4c8bf3a000004000158e1810c1a200001000003747427a74,0x140000443363a821c000010000037474b38b6800016000000a361a9a64000010000005c4c48e71,0x94000148722446e3800001000010004ce544000000400000851d36ddbc0017e0000e2d42442b1580003c00000971d09052400001000002147422a53,0x20000001044d2522a800016000000a363c1b3e000050000223c74ec83f0000040000166041f7d3e0009e800004f0747536780000400000de1d14c6f400001000005981008d67,0x2000010000059860d10c9000004010b06336295a5000008000004044c50f83,0x80001400000f2364886a00000100000cb888b2bff0000200000016132623ba0009e800004f0743ad95,0x1000010953cd4c9900000400000dd1d300df4000010000037474a996480000400002001319551c00008000000584c3d7e0000004000014e0406d81800001000005f81018e0000000400007901305c1bc00001000059ac240324e,0x1000004bc38a95298000040000d531d22608400001000014c04c461f200020c0000107090c3b480011f000062ac880e606,0x47c00018ab22334e4800001000014c04c0fb10,0x40000017133d490400001000004bc38cc4508000040000016181b27cc000010000027c603296c,0x20000f0000025c7522aa7000004000017e184638a400001000009fc60bfcf000000800009ba1d1cea8400001000009fc606c94b000004000027f1816c1cc00001000076bc603b4cf,0x100005c004ce32b500000400001130e1d1a140000100000cb888669620000040000932130cb55c000010000053c4c13599,0x4000012e1346dc2c000b800000b844cb4ecc000004000012e042b7ddc0000800002e044c5e3d2,0x10000053810ff4c200000400202a01335e794000010000005c4ccb62000000400000171330de5400001000060fc60a66ea0000040000400131e2c7c000010000012cec2f5dc000004000014e0e0b7680000830000041c3804ed8,0x400003d20e2ce77e00001000000586090adb00000400084401303c33000001000004bc3807e93,0x8000000584d24d180003380017bd113431ddc00010000707844cfad2480003c00000971d2a43ac00001000000ccd86c15b80003c00000971d1365c400001000000fc6027d9d,0x8000000584d1197f0000040067276543d8e0c00008000008044caa3af000020000001613256dbc00020000061044c7ed4b0000200000016131db89c000010000147cd85beb5]
private def certChunk28 : List Nat := [0x40001e6d1d40a12a0000100000058608c78b00029c000014f090e41e400001000011307405293,0x20000f0000025c7520738000004000056e1d31da2400002000001f4746d6a280000400000d6180c68820000100000058602f37c,0x4000183f180f9438000010000005c4c0244b,0x200020000002044c0f001,0x4480395a8d093f1ac800001000014f860fc388000004000003f183e35c8000010000121874d8d67000020000001613140eb000020000001044c498a1,0x200000016131e284400020000001044c0cf46,0x400001670e418728000010002675074f8c780000200000016131b5d6c0000100000598102ce03,0x15a0000cd7424ebf0100000400000dd1d136b6e0001900000058d837a3a000004000056e1d03f2ce0001980000008d80cafb,0x400166cb3647ffa8000a70000632c250676a000004000540c1d3b94c40000100000bf4c4b49fd00002c000005c1318cc840000b00008dfc8833140,0x2c000005c134773b4000010000037474db8f4,0xaf60000af644cbc5d10000040000274091e8426000050000223c7460e04,0x40001dd4133c541400001000077504c3aa838000b80006b1913093d98000050000002cd817d38,0x800016000000a3645246000001000005687507d59000004000017e043aa41800001000039d4749fca900001400000de1d077a5c00001000003747401747,0x8003b0000000213496be6000010000037474cfc8d0000080000bda3114773c00001000005181002021,0x200005d4874d9a0f0000040000087131d0f5000001000003553c5dd5700003c00000971d107adc00079000017d88804ab9,0x20000580000028d9016ca00000400001160e3135be000010000170c4c90ba50000040000304091fccc00000100000374745c01b,0x44800028ad0930e45a0000b000000204cbb599,0x400001160439972800001000004b8107b962,0xf00008a4c751027e00000400007a71837a11c0000500000b6cd8c2618800016000000a3629783a0000580000028d83204d00004c0000663540944c0000010000060c3800dcc,0x200001000008344cf93ec00000400002551326fb640000100000df838587d1]
private def certChunk29 : List Nat := [0x4000017e182fa4b8000010000062824b694580000400001d8131de2a0000050000002cd802b3b,0x400000dd1d2ceffc00001000f5c604c6907a0004d80008ee51d199bf400002000026e8744f176,0xc00007ff4a3807420000580000028d8d01e200002c0000568132b7bc4000010000051c88a7927,0x400005e6361549dc00001000004b81011731,0xf0000025c74d04638003d200000083b1691e00000f0000025c742c6dd,0x800002ee1d3dba3c0000100010b284cec1ff0003f8000e03d311dcc3400001000109604c62223,0x4000031c13450b960000f0000025c749c48b00014c00000a71318194800112000008942427a30,0x10000053861119d200000400007cf2c3bbc8c00095000004ac246e87d,0x2634000131b1d493124000010000037474e584600001400000de1d343b6000001000004b810b8104000004000017e0427c3b20000580000028d87b5aa800016000000a3613ac20000bf000029cc882878c,0x1000008b0251d141800014000007c1d3d6fbc0011f000062ac889d4e00000040000ede221fa5c4000010000005c4c7aff5,0x10000044c3889533,0x100000f4838efaf580002c00000081335b6d8000010002675074c930600025400004a9132b9ddc000050000002cd890052,0x800014000088f1d469114000010000063810e09e500000400001160e367b1a0000580000028d87055c80263400466ff1d0b2198000790000299c8826d85,0x1000009544cd5e1d00000400001130e1fc21e00043000000204c516da,0x255000012ac392770000000400003d20e4034dc001d700000ebc38026b2,0x10000044c391c77300000400000851d3ed084000010000021474b925e00000400001471815f7e00000100001130740226f,0x1000000ccd90c72e0004a800004a9131e38620000f0000025c743f593,0x400000dd1d39b0ca0000b00000009287c62300003c00000971d14acb400001000043dd004fa97000004000032e22100d7c000010000521cb02efd0,0x400001160e3162cc00001000005a8389334600020c00001070924cc9c000050000002cd85e39880000400016631d1405ce0001980000008d84969f00020c00001070e085cd8000050000002cd802e41,0x20001900000058d8c8bf700000400001830e2a05d800001000000ccd8a8118000004000044c1d110240000010000059824406440000040000017130503180009d0000225c8804e4c]
private def certChunk30 : List Nat := [0xf0000025c7524a800004d8000026d1d463b5000001000005181103ee4000004000012f0e375f78000010000051c60da11a00000400004902718908c000bf0000f4bc883b463,0x4000540c1d4a1bb4000590006dafd510747e000004000012e13187940000050000223c7459b02,0x20000580000028d896137800016000000a361eba2e0000f0000025c744dc95,0x80002c000000813307a440000100000df838b5a8a80000400000de1d16cffa00005000001f07402b7c,0x20000b000000204cf39e400000400083502730b0260000580000028d86ff0f,0x100000214750f10d00000400003eb1d2ff4a4002cc000016644ca44ab80000400002981327bfb000001000015b8742f52b,0x40001a964a337dde0001980000008d85f390,0x10000053861107188000a40000002313fbd8000001000005f860e473800020c0000107092eaefe0008b000008b44c9b5d2,0x50000223c74602ac,0x400002740942627c00001000000fcb1054a080003c00000971d30e33800001000004583828ee1,0x10000041811124710000040000e751d433c120000100000a604cb49fe,0x4000032e223b82f0000010000037474aa8250000040003acc2729fdf000001000005f86084a1a000004000554e18050ca80000100003910740d4c1,0x80003c00000971d366fbe0001980000008d80015c,0x80000400006871d3e3480000050000002cd8f567e000014000000b36381c2e0002900000008c49752900007c000008e221c5fa20000f0000025c740f62c,0x20008b00000008c4feb2000002c0000647221c300c0000b000003d04c26f48,0x400000dd1d436784000010000005c4c51ae70000040000017130620e8000010000005c4c0ed5e,0x20000f0000025c745cdad,0x80003c00000971d3062b60000580000028d879fc000000400003d20e1cee1e0000f0000025c741c420,0x1000011e8389f07800000400000dd1d240998000010018735c604580700003c00000971d0d9b50000050000002cd81d9b6800016000000a36038b1c000010001e558b002ea7,0x20003d00000018b10ce91000014000000b363e4c3800001000004bc38f772b0000040001dd41326926c000010000005c4c6f1e4000014000000b361606100000f0000025c7436e56]
private def certChunk31 : List Nat := [0x20000f000053ec74e7287000004000017e042b030000001000043bcd8a35b38010880001089131c9e3800001000005bcb04f405000014000000b36131ed800112000271142423d2f,0x1700001089131f999c00001000000ccd811e21,0x20002900000008c51d8ca80025400000062c271b1a0000100000650c4138be,0x10000053810f04e50000140000bc6363b6f540000100000df838b5f6b00002000000161316efe000001000009fc60313c9,0x1000008344d0643c,0x20001880000020ecbe47a00010c000010d3124969600010000004044c075c6,0x1000000fcb0db54780000400000161814409a00010000004044c2ce4a,0x80003c00000971d383e28000010000059c38b710500008000000411304e1cc0004300000434c40f251,0xf0000025c74b60c080000400000d6181214880000f0000025c742d32e,0x100000638109d72500002000000161326e960000010000059824849ac,0x2e000002e1134403b20000f0000025c74e0c830000200000016131a6a0c0000100028638b02f7c380000400009224505857c00001000014c04c13ce9,0x2000100002a6844ce5c32000004000027f182c902c00001000009fc60301c70000040000017130b70d800001000000fc601f5a3,0xb0000009227490f6c000010000005c4cdc6868000200000b811324800200008000f8b044c2ed5c,0x20000001044d250a2000004000017e043c31fe00001000184004c8ba3e00003c00000971d15580c000ad0000056c3831969,0x10000002044d15d130000400000081132aa9cc0000100000df83837a55,0x200000016134212dc00001000004bc38e8fa80000040003d001331c9a800020000001044cb8a8e,0x40000530133873fc000050000002cd8dd63c00004000001011317b28c00001000004f4c4411df,0x8000000584d0e8368000040000016183442ac00001000166004ccf6308000040000016182e5a86000010000005860a2f3d0000200000016130166c200001000000586004cae,0x80003c00000971d45440000008000000584ce9e32000254000012b09372c0800001000005a838cc9a5000004000027f182bc4f000008000000584c046b0,0x400000dd1d356e460001880000020ecca223]
private def certChunk32 : List Nat := [0x10000005c4cc3d1d00000400000171328d88c000010000005c4c5e624,0x200010000004044cb0f498000400000f41132b2cb60000100000300ec67d78800020000ad011311baa6000430000000900325b200000400059801305576600095000025444c0f9c6,0x95000025444d1dba000002c0000647223d52a20000580000028d8b8dbe0000200000016132c626c00095000004ac24acdb180000400000161829370c00008000008044ca158700000400001660927571c00001000000fc608b4c9800016000000a361e1158000010000044c387495000000400000dd1d18c71400001000000fc603e67980001400000f2360d7aa800002000026e8740b076,0x200000016133e0742000010000037474c2e27000004000027f180bab220000f0000025c742d114,0x38800001c531211d420001000003d044c742e1,0x1000004b811220f700000800017521d456ea8000010000037475121fd0004480000225094382a00000100001e404c919b200000400004431d16eaf0000010000005c4c0d238,0x10000053810f26340000040000033360f4f80000010000044c380f5ca,0x8000000411338eb6800008000004044c051ce,0x8000005184d27adb0002e000002e1134901ec000b800000b844ceefe700002000000161331f950000010000053838998f500000400000dd1d170600000b8000153444c50662,0x400017001341cd04000b800000b844d042b30000200000b811338f4a4000b80003e2c44c7b936,0x4000014e0e4467100000100001e404cc16c3000004000d630132f5486000b800000b844c69c7d,0x10000033c6127876000004000027f18321b7a000b800000b844c7bad98002e000002e1131e597400095000004ac2419fdc8002e000002e11302ac34000010000044c38059c1,0x8000000584d2269680006600000023648677000002000026e8750a46e0000800000041131fc2a4000010000037474371c6,0x40000530133f8e8800010000002044cf420a000020000001613287aa000020000001044c99e0e800016000000a3624b2440000100000214748a3ff000014000000b361f5efc00008000000584c0208e,0x50000002cd91196a000004000012e13418c9800001000011307505324000004000027f18325ac000020000001044c0f11d,0x2000000161349fdd80000f00000b5074fb18000000800017521d2bae5e000010000051c60a8699000b300000b3113271f240000f0000025c746b00b80004200000103b0dd5dc0000500002f18d80fbab,0x100000c102487a6000000400000851d0f5484000010000060c381749e,0x8000000584d0fd550000040000146042eca9c00001000004bc24b94e0800016000000a36290d1e0000580000028d89bfcb80000400000dd1d20734c001250000092c2423927,0x10000005c4d1bff0,0x10000005c4caf4d10000040000f051d277c68000050000002cd87063a]
private def certChunk33 : List Nat := [0x10000005c4d1471900002c000237f2241bb2600005000001f074881e4000004000016a0e1fad9a00020000002044c04e48,0,0x100000374750554e000004000014e0e2d4aac000050000037874892a80001e4000023e221d08540000100001130744b109,0x2000010000170c4c628d5000004000db5d63175c6c0001b0000028cb0172a6,0x400001670e35ace8000010000113074bb55500001400000de1d27b048000050000002cd85be15000004000154e2c096f48000010000390cd801520,0x1400002db3635fa9a0000f0000025c7440e1e,0x3c00000971d1824540000500001bf0744c3e400003c00000971d0d5fee0000580000028d815662,0x40001ec4274770a400001000230d838bc4ff0000040008a5e1825883e00005000001f0748584000000400000873119d36e0000100000374745daab,0x40000147183e7c8c000010000037474c4f900000040000166042351480000100002f18748b34300000400000171316b2640000f0000025c74345e20000d4000023e2206ab180000100035778741359f,0x20001a388752669d000004000049027360b9e0000580000028d8d218b0000040000106042f9d140000100008278748c1d8000004000047a0e1eed180000b000001704c729220000040000033360b923c00001000009d02406b25,0x5c000006084ca9131,0x1000004b84d12bf20005f800002fd093c9d2a0000f0000097074e0f7c00000400003040929923400001000006282489ffc,0x10000037474d8c82000004000001713302e1c00001000014f8607066300020c00001070e1514fc0000100000374741879a,0x4000003f2c36d5a0000010000063810d6df600002c000005c13148cb20009e800004f07414582,0xa600000534c47a13c000004000014e0e0b411000136000009b47412efa,0x100000f4838b640980003c00000971d228b5400001000093b86075f1e000274000089722083f020000100000148c40afcd,0x400003d20e3e5a7c000bf000029cc88e4bef80064e0000002401cbc3400136000009b47413a1f,0x400001160e351b14000010000174cd8c1d2d,0x80003c00000971d3ae06e000010000037474e7b3d800008000010631359f560000100000374749f90e000254000012b0919d2240000100001b287453794002b8800015c5450a5e50000010000005c4c04fcb,0x100001130751a80d00000400000dd1d154e720002580000128c441a59800016000000a360d70f80000100000374742e67f]
private def certChunk34 : List Nat := [0x80003c00000971d382b4e0002580000128c4a48a0000004001ffa51d28b7a20000580000028d886e3d00000c000388f4a18082a0000580000028d820e76,0x1000005f86126f2100075c00003af0e36c5ba0000100000148c4b74ee000004000032e2229a66a0000580000028d865c58,0xb00008698891a268000004000012e1315a41800112000008942436450,0x10000041810fdf75800014000007c1d3f082e0000f000053ec74f8679000004000022c093787d20098d00004c6c74a38e4,0x10000037474e41060000040000274091ed6ec000010000062c885edbf,0x2000010000ab1c74e6e35000004000017e182dadc40000100017e38b0898ea,0x200124ff87504d5c00029c000a5b30940d6180000100005538b0e014280003c00000971d3264ee00001002ebdf4749b3f2,0xf0000025c74a2bc7000004000016a0e289cd00000500001bf07449818,0x400000851d486f5400001000022b474f467400000400003d20e14a48c000050000002cd848ea2,0x20000100000a604d0b1ba00028c0000147313bdc3400001000001bc4c0848c,0x4000006f13471ce000001000001bc4d0111c0002cc00004331d259fa200001001672c53c7448700020c009a58f091906920000b80000058745cb30,0x400001670e3ce03000019000000cc4cee5d300020c000137309342ff000002000009d474a252e000004000012e1320406e00001000009507458fef,0x1000004b810ebd3e0002ec0003ed35439e58800001000005982456b6a,0x4000044c133fe9aa00001000039f164c6d330000640000033132d1f30000010000baf888a8a2a00010c000010d31215a7800001000012409c1823e,0x40001a5f2c49be980000b000000b474da20b000004000097027367dec00001000001bc4c72594,0x640000033132cc3dc00001000357b8608ee7a000004000002d1d176f0c0000100000458383d028,0x4000006f133bb128000010000053810a5d6d0000040089bc70e28f4d4000010001dcbcb006ebf,0x640000033132f9dac0008300004dcc242efdf,0x5000010bc4d0be2d000014000001f2c421cdc0007f00000fe53ce735a00002c0004c67221d74520005d00000008ec476a4,0x19000001944c0b5da]
private def certChunk35 : List Nat := [0x2000010000021074f525600006400000651318f8f8000050000e67c4c49007,0x19000001944cf583f800004000002c4f2033080000100005538b06ad8b00000400000dd130e1b7800001000003744c1cd31,0x20000100001c9cb11ab16,0xb000000b4750419400000400001670e3b443800001000004f4c47ae61000004000032e22129044000830000041c242a9b10000640000b8713093fc200003000001792821a7a,0x14000001f2c44bb9000019000001944c223aa,0x14000001f2c3af8c400001000056386007c79,0x50000345c4d1b0a7,0x3e800001f545461ac400001000005a838a17318003d200000083b21a91400005000000cc4c05001,0x15a00000ad424fdea6000004000044c1332c84600095800004a8d8bcbcd00056800002b5092c68c0000050000953c4c159ac,0x10001b2644d10fc500000400001670e3c3924001d700000ebc3885d2c00000400001b9130f091c00255000012ac3816c3c,0x100008ef8b10b77100000400032fe1841fb0000001000012409c4e30c,0x80000400000841d21329000001000006e44c3e11f,0x4000012f0e1919ec0000100006a009c5f9f7,0x5000000cc4d179d3,0x40000932133b1018000010000025cb05d538,0x835000041acd8b29e500000400001b9131d2cac00005000000cc4c61336,0x640000065133dff1200001000000586074c42,0x254000012b3639f06c000010000656c4cccd850000640000040132ad7cc00001000022bc6033d21,0x4000014722431bac00001000004b84cd276500001400001f5131474820053b000000090039449,0x1400001f51335e13c00019000001944cd5e190000640000065132f8f9400001000009fc607c4a20000140000f401318bfc00000100000df838602e4]
private def certChunk36 : List Nat := [0x4000016a0e3af23400001000000fc60a5b0d00006400000651327dd0000019000001004c83e1e00000400000dd131e59e400001000004bc2477f230000640000065130caee000001000005f81029a5e,0x6400000335e40c3c60000b8000005874e49bf000014000042f1338991c00005000007d44cde1688000040000016181fc19800005000004004c442dc00000400001130e0c97c400001000003744c31051,0x1400001001344221e000010000021074cc73600000400000dd13283c0a0000100000210746db7d000004000061a220b3cb8001d700000ebc3817947,0x5d000672c4ecc74d500001400001f513289d6800020000002044c1db3a,0x4000014e043fc07e000010000005860d3ba0000004000017e0405e9b40015a00000ad424110e4,0x140000a6f2c1962b800005000000cc4c2cd12,0x400001b91343baac000010000063810ef10d000004000032e222bcd3000001000014c04cae65e00002c000be5e220d9a1400005000000cc4c0603c,0x20697980000c990100b5e800004000056f2c2b8a9800001000010004c9d0c700000400000cf180c0f9000005000004004c06c97,0x2001e8000383c44d1805f000004000535d133d2e020018980000c48742cb71000004000027f180a0c380000100000638101fd77,0x200448000044844d043e680000400000c03b3e96dc000050000007cb0daa2e0000040000530131956c80000100003c544c0bdcd,0x140000033132a89e800001000000fc609a318,0x1000010004d1bf810000140000100133ffdc4000ad0000056c384a3f7,0x8000040000016180103a80015a00000ad42402c89,0x1000000fc611369900000400001b9132ff7e800001000006e44c6dfb0,0x10000197c4cd2dc60000040003e6e361555f8000010000041810183bc,0xc800009c5453837e000020000001044cdbbce000004000003f181bf784001120000a2b4244352f80001400000801305dbe800001000001bc4c07511,0x1000001bc4d199258000140000d171339f2b0000010000093cb0da58680000400001674035456800001000004f4c4a74b180000400000161827277400001000001bc4c757a0000ec00000761131662fa00005000002004c55a10,0x2c000237f223725520000b00000018746cd42000004000012e1312bd0c00001000009fc60096cd,0x10000059824b88bd0000640000040132586b400020000001044c764e50000800000041131ca05400001000001bc4c2f00d0000800000041130823b40000100003910741fd2c,0x800014000042f133942f2000010000005860943260002540096ac709233c9400001000005982464170]
private def certChunk37 : List Nat := [0x20000001044ce7dae0001780004dd9272858d000001000001bc4c9e361000014000001f2c25f25c00001000000fc6095299000004000044c132043a400019000000cc4c4e0540000640000033130f4cc200005000002004c113ca,0x400004e3133a1bfc00001000001bc4cd30d8000014000010013319fb400005000025404c00788,0x568000335d09350a960000100000058600abf5,0x14000001f2c3db976000010000005860ca11b00020c000010709319b4800005000076004c9e08400000800001fd3124eb3c000050000007cb08f735000064000006513219a3400001000003744c233eb,0x3d000001ed649fb1d,0x10000eb309d23842,0x1000018249d1cab2000004000044c134127d8000050000c2004cc00170000040000609272d82c000001000000fc60918a8,0x1000003744c8b291,0,0x400000dd133239aa0000100000058608333700008000000811311cd1800001000003744c1379e,0x400000dd133d70e000019000001004cb562d0000040002ebf18234818000050000317114026bb,0x5000004004d190b40000640000065133ae84800001000008b024dada7000004000363f181e6048001d700000ebc38081cb,0x1000005a838ea70700001400000331337bc68000050003a2404cdc981000004000044c1333cab800005000000cc4cb048500000400001e51d2bc09c00005000025404c974c08000040000016181d66bc0000b000000b474098a2,0x100002fc8890551f8000800000081132e300200020000002044c94d60000014000003313241d8800005000076004c42a40,0x400000fb133206300000100005044ecaa06400020c0001daf0e1a404c00001000010004c50dfe000254000012b091204f2005a100002d0c742c58f,0x1000006e44cdb89200008000002fa3b1b0a2000001000004b84c367a3,0x100000538391980e80000400002fd3137451800005000000cc4c9594d800dfa00006fc1d22573800095000004ac2452b3b000004000016a0e0f9c7800001000004b84c12489,0x1000014c04d0f6be00000400001830e2bbc9400005000000cc4c9e914000004000012f0e258f80000010000027c60924e400000400001b9130507f800005000000cc4c13e68,0x4000047a0e49e2a60000100000950745671f,0x2b4000015b0e339e1a0000100000058607814800000c00000734a0c3b4400001000006e44c2dd9d]
private def certChunk38 : List Nat := [0x100001e404ce5d9600000400003d20e297c420000100000058600a7d3,0x10009f7f874f301e00000400001130e2fabb000001000001bc4cb427b000004000047a0e25f33000001000000b4743c062,0x5000003ed7909cf9000014000001f2c3ed32000001000011304ce2f1b000004000048f18309aba00005000002004cb6e778000140000080132d691c0000100003b7c9c839d900000400004e31319c244000010000063810413c88000040000a9e2c0a6a1800001000001bc4c2640900000400005301303ddf2000010000005860084fd,0x1000060fc61086fc000004000006f132e07c000001000009fc60992e8800014000008013199ac800001000010004c0719a,0x400001130e3ac4bc00001000096c84ce0a2f8000140000080132d533c00019000001004c6603b0000640000033130a28f40000100000568740ba79,0x8005a800000021d0dd25000019000000cc4c0fe63,0x4000016a0e44304800001000001bc4d038050000800000041132a07b60000100000210746a43f00006400000331310e80e0008080000020ec37cc0,0x20000100000040ecbcbf980001400000801327cab0000b300000b34747688500008000000411310142200001000000586005405,0xec000007736452b2800001000000fc60f9740,0x6400000331339e36000001000022bc60e71b6000014000001f2c1da95400001000004583869c28,0x4000027409463ddc0015a0000cd7424fd0f78002e800136f93b31667e00005000012a04c888d9000004000044c13102e180000100008f1c240d57c,0x1000001bc4cf160800001400000fb133ae7c80004f0000027cc4be70c80000400001e62c2e482c00001000001bc4c8d8e280002e00000161d217f1c0000b00008dfc8835fc0,0x50000007cb116882000004000012e043b2ee0000010000392c88a5a1f000004000006f130fde7e0000100000a604c1bd4f,0x2000ba800005d074f888f000004000006f132ea5480000100006c9c4c9aebe000004000006f1323652c0003b000001dcd86bb7f800014000042f1318984600020000089053c5e48a000014000001f2c0f2ae60000500008d6c4c0fd14,0x20001b0000000964c2dcd00019400001953127bb6000019000000cc4c50699,0x2b4000015b0e214b1e00005000010bc4c06521,0x19000000cc4d0d1ef00000400067b72c3d574a0022f800000690049ddb8000040000a9e2c08f80c0000a000016d5141cbec,0x640000033130c02dc00001000011304c20167,0x8300004dcc25037000003e400001f31d3b7c7200001000009d07416349,0x19000001944d024768002fc00000061d34b5dc00005000007d44ccb2a50000040000ede222e8dee0000b0000079474428de]
private def certChunk39 : List Nat := [0x1000003744d0e509000004000014e0440d5ac00001000003744cd562480002e00000161d3355080000100000418b0cc790,0x80000400000841d11fa540000100020ff8b035439,0x19000001944d207f4000004000032e2226d2a0000010000051d007ce170000040005e862c14dc7800001000003744c31bbc,0,0x2c000002d1d4a15e00000100000ed47514645000004000022c093b86500000b000000b474d9a3a000004000380e45352d20002c60000163514cb1ed80036a00001b41d2dcc7c00019000001944c7bcd000000400000dd1318c27800001000003744c07e0b,0x10000060c390e0cf000004000022c09113b7400001000000b4742703c,0x4000037e0e4157fe003c1000000118cae921000014000001f2c2a704c0000b000020ad786315d00075c0006ab70e125b0000001000008b0243d2e100000400b19af2c0b33a4000010000051c88019ad,0x80002c00000061d44185400005000005304cd9e890000640000065130a1d80000050000007cb0123e0,0x10000009d28d606e00000400014462c1a01a80006500000a409c545230004480000225090e2a54000050000007cb020572,0x4001a6ac3b3d8c8a0000b80000058749be5d000004000154e2c1dd0240003b000001dcd829b9b,0x1000003ec4cece870000140000033132a080000001000012409c9e4a4000004000017e04230f40000050000007cb05e906,0x1000006e44cebde30001bc00001bd1d3408780000b0000191c8878a43,0x9d00001d7475155b10000040001389132680d4000050000007cb08d78a,0x20005900000008d8cdf1d00001400000331324100e0006b000000690076a6a00000400001b91314a1c000001000004b81005760,0x4000ba3a1d46c7d000001000000b474fef20000004000fc9a223948a800001000014f860e2a7080000400007272c29d6540000100001a14749edd500020c00001070916d1f80000100001e291445755,0x79000003ccd8a1f070000040000a3c131e45d40000200000cd8ec10568,0xa7000296cc24b8d6480000400002741d10143800001000006e44c23e22,0x1000004bc607308b00001400001001308ba94000010000059824058d6,0x4000006f133f817a00001000013f8b0e6a88000004000006f133026b000001000095004cadd5b8000140000080131aed0c0000100000df8383cbe0,0x2000010000005860dbbfb80000c00000203b1514ec001e800000f444c351c5]
private def certChunk40 : List Nat := [0x40000686133d6d6c00001000096c84cc3240000004000012f0e2fa47c001120000a2b4240ed6f,0x2c00009332225592800001000005181064635000004000003f1815b2980004900021cac741e6fe,0x5000004004d172158001e600000f2363391e00000100127e884cba6140007a000003d1132c595800001000011304c35a8f,0x4000047a0e3df09c000010000036c74f5f1a0000140001660132c6be4000050002ea1c4c85955000004000006f13194de800019000000cc4c08eaa,0x1000046bc61096608000140000080133824d400ad0000056844c9743f00000400001160e09b1240000200001f55641627b,0x20000b0000001874eee3e000004000006f132ac27400001000001bc4c8ec27000004000006f130b6f7400005000003ec4c14163,0x400000dd1344f38800005000007d44d0e39e000004000037e0e3d76240000b0001319c886e61600000400009321315573000005000010bc4c34224,0x400014462c402f0c000010000059810f159580000400001061834a25e0000100000058606391c,0x5000007d44d12e0c0000040000400132e28400000100001a184c9e508000064000006513220fc60000100000040ec16d35,0x2000010000005860e589e000004000044c1332c7020000100000798b01cf7a,0x4000195b132b3b86000ba800005d07406848,0x1000003744d0bbe700000400000cf183df2a00000b0000753c74e87f600000400006861336868c00001000166004cab61900020c00001070e15dcc200001000000586038672,0x6400000651341c7e000001000000fc61051fe00000400005301331aae800019000001944c89479,0x10000059825101c48000040000016183f450a00003000000f9289ad9e800004000001618124cda0000100000058603b13d,0x800004000670b1d3fc2fc00001000000fc60f82360000040000146043ac8700017e00000bf424c0f0a000004000044c1326bc4000019000001944c5fc5300000400003d20e1767d602d6280016b10c4277d5,0x20006f0000000874c3a1800000400006861325d2d800001000008b0244a2bc,0x14000003313349c520005900000008d89855e0000040000530131153c6000de800006f07407f47,0x1000009fc611be430000040000bc61d4085e60000b0000001874fd7700000040002d09273778c60000b0000001874c32ac00000400000fb13033998000830000041c38029a9,0x1000006e44cc7fc600001400000331321afd400112000008942416cf7,0x40000e441d3688fc00005000000cc4cd34d9000004000012e04207d2c00005000004004c2fc8a000004000014e040693280000100001e404c02f39]
private def certChunk41 : List Nat := [0x10000033c6122c9e000004000014e0e42f54800001000dcf284d02131000004000018a0928fec00000100001218742acda,0x1000011304d1f9ad00001400022401339509000001000006e44cc4914,0x2000010000005860db3a100000400001b913200a5c00001000011304c43094,0x10000051810f1d0b000004000003f181f7a8a0000100000058605de29,0x640000065133a9a1800019000001944ce31ab00000400000f74a1d78f40000100000598103f7e5,0x800004000038a5937773c000010000179cb0cdb0d00000400000dd132eef2c00001000004bc3867f02,0x40000a3c134286c00004900000db564bfad9000004000169f2c1b3ed8000010000aeec38432a700000400000dd130517800002f00001e98d804375,0x1000005181089aed80002c00000061d1e428c00001000003744c39473,0x4000044c13416b360000100000eb8750096e00047c00018ab22264b1400001000073284c8fae20000640000065131eb06c00019000001944c36ccd,0x640000065134844e800019000001944d09c428000ec00021a7362af28400005000007d44ca46850002b4000015b0e219f0c0012a000012a44c4aaa2,0x400000dd133a1f94000050000007cb031fd1,0x400001131d35756c000010000121874b9dbc,0x1000026dc60a76b600006400000651315734400001000004bc244196a00000400000dd130c0a5800001000003744c2c776,0x1bc00001bd1d4403c8001d700000ebc38f6fb400000400000972c35ef6400001000015bc4c6e5b90000040000106040a2f2800001000011e838116c9,0x4000017e043fd3c000001000006e44cc054400000400001160e2946920009480000008ec898f9000004000014e040a243800005000000cc4c158d6,0x140000033133eef8000005000000cc4c972fd00044800002250917737c00001000fcce8880d9de,0x14000014c133b857400001000006e44c11063,0x19000000cd78a0cc9,0x800004000018b1d3a569000001000065e44c65a3e,0x100000894749ae6f00000400001b913023ec000005000000cc4c02d03]
private def certChunk42 : List Nat := [0x2000024b564f125b0000040000146042ea6780000100000458107f09300000400001b9131e162800001000009d024556bc,0x40000147182821b800001000006e44c8abd880000400000841d107bc400001000006e44c01892,0x640000033133835e400001000001bc4c973ad8000040000a66361d2aa800001000039107452863,0x19000000cc4d1e66b000c4400006231342583c000010005a678b0ef84500000400622272c34b1400000100001a18b04b9b7,0x50000007cb112a5900000400006862c24bdfc0000100001f3cb07d1e40000040000d7e361dff22005a100002d0c744b3fe,0x400024774034b60c0000100000538608442d,0x19000000cc4d13d3e000004000006f1324203c000010000c3504c883838000040009e8d1d168b88000830000041c382e67e,0xb30000059913398db00000100000c704c600320004f000002793b17a8520006780000338d811c7c,0x11f000062ac891057180000800001b61d261d1c00001000004e93c8d47500000400001062c1f03e000019000000cc4c34498,0x40003fac133e5928000010000063810c1348,0xb18000058d453aa5b800001000004b8106c529,0x19000001944d253b5000064000006513463c44000010000391074a714300002c000002d1d247c6400019000001944c469c100000400004b72c0de0e601ae20000d714741be8c,0x1000003744d233060000040000147223d3ef800001000012409cdf2b4000004000002d1d2f2a00000010006aa684cb634a000004001bb502716b65c0000100000518104e5be800004000056f2c09b8ec00001000004e93c0632d,0x8000040000bf23646fe0000005000005304cd8932000254000012b091a3b980000100000628242282f00000400016014f07868c00001000003744c09fca,0x8004f2000013c3b3b2e980011200000894246350d,0x400000dd1325189c00001000003744c08702,0x80000c000005e4a432a240009d0000225c88f08040000040000490273970a80000100001e2c4c773ca0000ec00276ee22059f3a0000b80000058740c0d9,0x1000096c84d10a6e000004000012e0439a514001d700000ebc3820580,0x29c000014f09433b5400001000004181104fce000004000012e043f73e400001000027144c6ae6c000004000037e0e08dce8001d700000ebc381e695,0x1000003744cbdfc10004480000225092912440000a000016d5149bd250000040000166091ba98000019000001944c5d9ca]
private def certChunk43 : List Nat := [0x4000012e04344bbc0000100002b9cb0bfec4,0x3640004583223c2380000010000060c38dddf200000c000011b4a29a30000005000000cc4c577470000040001979130d10f0000230000a52d140944b,0x8000e600000024a3cc5640558d0002ac6cd85aaa40000040000d7e18135c5000083000076bc3829660,0x200001000003787520b7f0000040000304093c53120004f00000009005a3ec,0x7100000a9d28403c800000400000fb130da58800005000000cc4c2a0a9,0x14e00049b74c4f95038000e600000064a3656f8000010004602c4cd6533,0x4000580a3120c55400001000006f4743453b,0x1000006e44d07bb200000400001131d2c747c00001000015bc4cb0bd9,0x1000011304cf6398000014000001f2c37698400001000006e44ccb5f100002c00000174f2e4b880000100107a9074b3e89,0x50000007cb11218500006400000331337241c00019000000cc4c29cbc,0x10000e03915158d18001bc00000021d38e1c8000020002209874d3acb000004000018e0423f2980000100034ffcb017ce7,0x6400000331346bd9800005000003ec4cdd6ac0000040000b37453431a400003000017e0ec4738b,0x80013e00000024a486bbc000010000697cb11e30780000400014cd1d3fd32800019000000cc4cf9c3b80002c00000061d3606d00000100000eb8ecce10400006400000331323017c000050002ea1c4c512d9,0x1000073284d2862f0000040001a802740929c00001000011304ca1b6e000014000001f2c1b3f1a0003600000009644f4808000040000298130bd08c00001000001653c2563f,0x17e0000e2d4250831580002e00000161d326b160000b80000058744538d,0x40000f414f1c24c000001000006f47413d8500020c00001070e0180500008300004dcc2402686,0x100003910748f940,0x4001b23e18488ff400001000018249d1b6e200010c0000087362f65320002b0000006900aefa78001bc00000043b16fb8c0000100001e9c6048392000004000b787401200d80000100000628243226c,0x7a000003d11349bb7c000010000ce004d1f15c00002c00001822242e518000050000007cb0b43f9000004000006f131870ca00005000002004c5301400000400007cf2c11c1bc00020000001044c01f08,0x8300004dcc251d87a000004000007b363efef400001000059ac247878b80000400002001318f308000a700000ad0244c237]
private def certChunk44 : List Nat := [0x20000500001e804d1f92b80000400000161842c6b800001000011304ccd067,0x50000007cb0ff35d8000040001ec51d33e0e8000010000027c60b4af30000040000790132c447000001000045dcb0a15ff0000800000041131517d00001900001d804c0aa22,0x6400000331344701400001000009d024918eb,0x20000001044ce730f8000040000200132f90ec00001000001bc4ca5a4100008000000411321cc9c0000100155854ec4bb2400000400008da360b19b4000010000044cc40317d,0x1000001bc4d267b6000004000044c134543ba00005000002004d087b6800014000008013208e1800001000005a83830482,0x5000004004d07bc400044800028ad092bae80001120000a2b42496beb,0x10000138c4cc7603,0x400003040949193c00005000004004d143c100056800002b50940b830000010000059824ad993000004000012e042a6db400005000004004c8f4e180000400000161817287000019000001004c3c745,0x80006200000083b0f381400005000007d44c2b1d1,0x1000018249c9a0f300020c00001070e1c30b80003b000001dcd80691c,0x830000041c25141520000640000065132d00a000001000003744ca2d22,0x7a000007a113463f5a0002000000018ecc387700000400002740929e93000001000003744c95cf6,0x400000dd133db982000830000041cd8798a200000400000dd131e0cca00001000004bcd865199,0x6400000651344b34800020000002044cc3efb00000400000dd132ad4600000100001e404c9ee4700000400004001313100e0006f00000008744a62100000400002ab1d07848800019000001944c0ca4a000004000012e0402dfec00001000004b810049ae,0x6400000651348ea6000019000001944d203ac00020c00001070918b3d201c6300000009001a7d6,0x5000004004cf7e4480000400000de1d3594e800001000003744c613e1000004000032e2216ddf400005000004004c5730480008000000063b13c15e0000b00000018743f275,0x4000158e1834371000005000004004cad92b00000400001b91315647c00001000005982449aa5,0x80002e00000161d42302c0000100005f904cfce2f0000040003496223a717a00020000061044c733d5,0x4000022c0917260c00001000004bc3856966,0x10000027c611cb3600000400001b913445e6c0000100000638110762100000400000274a3c908a00001000000586088d4800000400001b9130cd72800001000005981019535]
private def certChunk45 : List Nat := [0x400000cf1847a0cc00005000000cc4cca3d5,0x1000045709cf585f00001400000331338562400005000004004ccb35b800020000003e3b278d7e00020000002044c94bb3,0x4000115c2744c0440000100001a184ce6ce00000140000100132fe4b400001000006e44ca86ce000004000540c1d28033c00001000006e44c62455,0x10000123c610d404000004000037e0e33888800001000068dc4cb6a7a00000400001b913281ee800001000009d02451f7e,0x400001b91332a46800001000009fc60a12e1]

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
    ∀ p : Nat, 400000000000000000 < p → p ≤ 700000000000000000 → p % 278460 = 1 →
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
  rcases sound_extendPruned M0 5 25 33486847 true pruneRules1 _ p (by omega) (by decide) (by decide) (fun _ => hm25) hr0 with hg | hr1
  · exact hg
  rcases sound_extendPruned M1 7 49 562949412356095 true pruneRules2 _ p (by omega) (by decide) (by decide) (fun _ => hm49) hr1 with hg | hr2
  · exact hg
  rcases sound_extendPruned M2 2 2 0 false pruneRules3 _ p (by omega) (by decide) (by decide) (fun h => nomatch h) hr2 with hg | hr3
  · exact hg
  rcases sound_extendPruned M3 23 23 82 true pruneRules4 _ p (by omega) (by decide) (by decide) (fun _ => hm23) hr3 with hg | hr4
  · exact hg
  rcases sound_extendPruned M4 19 19 3206 true pruneRules5 _ p (by omega) (by decide) (by decide) (fun _ => hm19) hr4 with hg | hr5
  · exact hg
  rcases sound_extendPruned M5 29 29 6588774 true pruneRules6 _ p (by omega) (by decide) (by decide) (fun _ => hm29) hr5 with hg | hr6
  · exact hg
  rcases hr6 with ⟨c, hcmem, hclt, hpc⟩
  change c < M6 at hclt
  change p % M6 = c at hpc
  let kStart := (LOW - c) / M6 + 1
  let p0 := c + M6 * kStart
  have hMval : M6 = 247024650600 := rfl
  have hLOW : LOW = 400000000000000000 := rfl
  have hHIGH : HIGH = 700000000000000000 := rfl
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

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 :=
  main_proof
