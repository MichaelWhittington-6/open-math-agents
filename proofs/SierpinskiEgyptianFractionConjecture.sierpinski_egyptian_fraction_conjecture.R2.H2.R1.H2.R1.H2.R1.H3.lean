import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1

/-! Finite verification of Sierpinski R2.H2.R1.H2.R1.H2.R1.H3 on (7*10^17, 10^18] via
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

private def LOW : Nat := 700000000000000000
private def HIGH : Nat := 1000000000000000000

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
      match checkPackedMask p0 M6 13 ws 0 with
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
        cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 13 ws 0 with
        | none =>
          rw [hcm] at hv
          nomatch hv
        | some clearMask =>
          rw [hcm] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          have hcm_bit : clearMask.testBit j = true := by
            rw [← hv.1, Nat.testBit_or, hbit]
            rfl
          rcases sound_checkPackedMask _ M6 13 ws 0 clearMask hcm j hcm_bit with h0 | hg
          · simp at h0
          · exact hg
      | tail _ htl =>
        by_cases hgt : HIGH < r + M6 * ((LOW - r) / M6 + 1)
        · simp only [hgt, ↓reduceIte] at hv
          exact ih wss2 hv r0 htl hp0 j hbit
        · simp only [hgt, ↓reduceIte] at hv
          cases hcm : checkPackedMask (r + M6 * ((LOW - r) / M6 + 1)) M6 13 ws 0 with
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

private def certChunk0 : List Nat := [0x1000088d0747c16c8001fc00004f74a118d6800002000013d8c43a5fa,0x400001130e31c8440000b0001319c88b782800000400cb4d31d2af7da0000100000378b056d95,0x20c0000107093668fc000010000097cb0bc40f00000400003d20e232f1000001000005181026f05,0x830000041c38fa196003664000be5f223b487a0006f0000000874e1b0800000400017e41327f6c800001000000b4749e3f0000004000158e18236080000010003ee604c28904000004000002d1d0a0ac000001000004583817247,0x470005091c892207880000400006843b4796cc0003b00002b409cbae910000040008c360e2ce546001f580000019286f8ae,0x20000100000378b11e1c5000004000177e40409f9800001000004bc38dcefe000004000018b22276dbc00001000005f9001017b,0x20000b00000079291f93780003e00000024a37a1c20000200000f4874c836500000400001f31d2bed3800010000003289c8903a0002dc00007274a19886c00001000056386002254,0x40000416043cff300008d0000046d289915b800164000000236182ba80000100003e504c42747,0x4000012e04194d2a00001000013f8b0561c2,0x100000418b002b3e,0x1000083f9008b80a000004000016f2c2286b00005f000002fd283ab630004f000002793b0df74c00001000013dd282b2a4,0x4000014e182fb724000010000005c4c2c4dc,0x4000065e1848c7a4000010000053810ebecd000004000053e1837edfe0000100002fc8d8d88b60000040000017132a5f4400013000008ed28a7e8300000400049de18168e2c00001006139692836c97,0x10000021474c3ad4000004000047a0e0cf146000030002c5cd2832a1e,0x4c000023b4a3e3580000830000041c38e6a3900002c000002d1d366214000010000060c38b085300000400000171327cc86000498000024874402e4,0x11f000062ac88741b70000040005f8e2c13a2e40005f00000649282f612000004000018e0409e72c00001000e701d281e20c,0x30a0000185424922dd,0x2000130000085929078740000040007354133f804e0000b0000001874f3bbe00004c000023b4a38204400013000002fd28d61c7000004000012e132f26340012e0000097514bbf41000004000015a1d258ab8000010000060c388538900014c00000a7131e1c320000100000378740fe96,0x12f0000097d28aa3bd00025400008272228b81400001000025c09c4cc2f,0x274000324b22202990000010000ed0cc47769e]
private def certChunk1 : List Nat := [0x40000304090f91ea00095000000104c10b29,0x200079800003c8d9229b300000400009702743b4aa0011600001164ecf77aa00075c00003af0e3a6a3a0000b8000005874cf80f00000400001660929cfbe0004700000008d8659b4,0x216c40010b6331349034000010000059810d19a4000004000018e042d4f460003d00000058d88add9000004000014e042124b0001d700000ebc387446f00277c00013bf450915ec00001000005f8101b181,0x95000004ac24fb3d40001bc00001bd1d368c18000ad0000056c38ab9f2000004000158e18227f680000100001b287457076,0x400006093b411d30000010000bc7874ccee880003e00000024a228efc0000b00000794748050800019400068f34516312c0000100036cb8601292d,0x80022862312ad1300000b000000b474a324280003e00000064a082b6a000010004c218b01735a,0x20000f80000019291994700013c000009f3b2e80480003a0009dcd51428c0e,0x75c00003af0e4132500000b000000b4745452d,0x4000002d1d30ef94000010000015d00a1ab98000fa000007c1d24b620000010000cb1cb01c434,0x1000008b02511867000004000012e133d65c6002fa80000011647fac300030400124851305bbf4000010000041c4c07c5d,0x80002c0000008132d28260000b00000018748e149000004000137659221702000010000cbb928608a5,0x80003e00000024a2883dc000190000539cc484e74000004000026e18124e9e0000580000009283e401,0x4000251745381abc0003e000005d474cee030000040000d7e1830d3c800001000018249c63f3f,0x80002c00000081345529c000350000063950f0c6900002c00000f4132a9b5c000010000053cb0a387e000004001c2cd1d2492c4000430000021cd87b9c700000400001062c10b87800010000005989c41c5f,0x40000d7e184500080000100001b2874bb875000b3000005991313a04400001000008b02433a57,0x200001000008344c533e7,0x830000041c38b0d7f80002c0042f0b5e1fca2000001000005f8100a2db000004000049027023aae0000100002ef8b005c52,0x10082d91474baf82000004000004b1d122c04000010000cbf8603d238,0x200043000000204d196938001ac00000021321802400001000005a8380fb76,0x10000c238611ac3b000004000002d1d131b4e00001000007604c0640d]
private def certChunk2 : List Nat := [0x2002dc80000020ed1e5700000040000147221f442c0000100000598246caf88000ac000001a400cb2be0014780000008b001844,0x20009e800004f074fe9b980029e000014e3627c7e200001000008904c97b2b000004000554f131e51cc00001000002c53c6f0c2,0x40000ae2223a987801d450006671c88dcaad000004000014e042c77100008300000458d81eb3d,0,0x1000009d024ef450000004000012f0937f20c00097000004bd14cf9b880017a00000024531bb3c00001000007cc7494f5d,0x6080000609133f4bac0000100001ca8881161f,0x1000004b8104f53400000400000d7400a6cf60000b000003787410d17,0xc00005f83b477878000010000041811075e700000400001130e418a260000f8000001928a35b5,0x1000005bcb103b1100000400001e51d2eb2c4000010000257860758bb,0xf800056b51d3816a6000370000001928aa89b000004000032e22284da4002fb0010dbbc8874849000004000056e181c73340001f00000e8d285b9b9,0x4000014e183b4ff000001000009d02451163,0x4000308e18290cfc001d700000ebc389964700000400001670e15c208000ba000005d4743930200000400004861d07dbb6000c100000018b00cd4e,0xdb0000148d65056f0000004000037e0e32938200001000004bcd85e2f700000400004ab1d0f4c560009e0000001874374a6,0x80000400002541d2c8abc00001000005a838092a3,0x10000005c4ccf4b300020c00002fc0926ee8c0000100002e144c23390,0x130000dead291a8d70000040000017133caf7000001000037fcb08d89300000400001062c1704040000100003bb0c44be8f00020c0013515310a0cf600013000000292818ccf,0x4000047a0e4076f8000010000005c4caf88800027400008972225ae540001300002c8d289282c00014c00000a71313859c000010000059c383aaff000004000047a0e0d8e34000010000a1f8d804474,0x1000012409d18e9b00020c0000107093f681e0000100000238d8fc2b500010c00006281310167400112000008942431f63,0x80004c000001e4a386e6c000830000041c24dfc2780011c0000002402a3a3c000ad00009ccc38128a2,0x4000d2c4453bd760000010000005c4ce2e5f0000040001e3b222b60aa000010000117900a0327000004000018a0921f44400001000001653c3a25b]
private def certChunk3 : List Nat := [0x1e400000f336442f9e0000b800000587475df78000040000298131c3920000cd0002d3ecc4645ab,0x400049de1846ba8a0005e8000000915031ba0000040000304092f089a00001000018a04cb007b8000ee00000763619e6740000100003910745dac9,0x4000055a312e3dfa0000b000000204c9ab1180003e00000024a0cc45a0000100001b390024376800004000012f3608c2420000b000000204c06e53,0x80002c0000008132d3cbe002050000102cd89c9ab00067000003391321b4d40000100003910748518c,0x800004000029813309c9c00001000014f8607f0a700000400003b51d1d57ca0000b000000204c43bb8,0x4000002d1d3890dc00255000012ac38a4b2d000004000017e181e8e520000b000000204c6d597,0x1000005a8390b6ac80002c000000813071c8c0000100001568c410d8f,0x80002c0000008134574380000100001b28750277d000004000022c093a2cf0000ad0000056c38db388000004000030409296d44001d70004150c38151b7,0x40011d024a42611e0000100000c204cb8a9680005800000024f2652f80000100015030748d5ac000004000016604234a1800001000270744c35347,0x80000400000841d22f9ee0000100000c204c735308008be000001a4019aace00043000000204c015a9,0x80000400000f41335cb60000010000051810bca030001bc0001ae31d2cf372000ba800005d0749c15a000004000014d1d186dbc000010000051c88537390000040001437400f4df000001000010fc743c163,0x10c000010d4f4411aa0006d000000213cdbc088001ac000000213142bb80000100001f50ec1cdb9,0x10000079474cb8f60000040000116042597200000100000ce44c2c6b200000400001460404857800001000004bc3807bda,0x200001000008904d13599000004000016f2c249934000790000299c888251d80000400002d4451fd7720000100142a3900392ea,0x47c00018ab2228a96800001000012409c6bdf9800004000012f360f5d860001b800000d9642f701,0x200001000007604c51f8700000400005f53b11329e00001000007604c0266b,0x80000400000841d3b110c0000100000c1024ae89900000400009702716cb480000b000001704c1963f,0x2000bf000023d47465dd7000004007b89a4a154660000010008543c8851372000004000037e0e0482f40017e0000e2d42407dc1,0x2c000005c134637e400001000008b025143c70000040000ae2223eda7000001000106009ca779f000008000687e3120084c015340000a9a44c79db0,0x2c000002d1d445434000bf000029cc88f478e000004000037e0e0ddbe00000b000000b4740a199]
private def certChunk4 : List Nat := [0x400046cc1349d64c000010014a1604d20771000004017468b1d2aa1ec001030000081d14809d1000004000007b361e287c015340000a9a44c67f540000040002b7c13069b3e0003e800001f0740c1de,0x100000f48390428e0000040000304093e27600005c000042244cf412f0000040001f0b0e307ce4000010000045810ad31e000004000037e0e29f1480000100000c1024870ee,0x400001670e3f748e000020000835474be93f80029c000000c1d22a69c00001000011e83822044,0x80044800000061d319efc022dc000116e44c8f5ac,0x8000040001a13364391200015a00000ad42502967000004000012e04382ed00000b000001704c9f13c000004000031c13066ce80000b000001704c14dd9,0x2c000005c133a237c00001000002c53cc60a600017000048c2132e217c022810001140cd885e27,0x40002b7c1324f0ec00095000153ec246abf80001ac00019eb2210535a0003b800001d8d81a2a7,0x1000186c928fc8a980001600000024a206a6a0001f00005a1cec56500002bd80002bd9130edbec00001000025c09c1e108,0x2c000005c133a3134000010000045810d52db80000400001924a12993c00001000007947403f42,0x22c0000117362966f000001000000b4746e1f8,0x40020a57401e9c1c0000100000f48387775a80037a00001bc1d11ccb000001000012409c05062,0,0x8010880001089133370bc00001000014f8605314e00009400002e6221093dc00001000007cc7413dad,0x40000bc61d48c2f80003e000005d47519fb40005f800002fd093f8fb000001000077504cd56958001700004a0913227d800015a00000ad4246c703,0x4000014e1847becc000010000053474f522c00000400004902728aae20005c000128244c79e8e000004000009f1d0da33c00001000011e83824fcc,0x200422000042244d206a30007e400062a3313e3c8800001000000fcb0cb668000004000018e042ed77c0000100001ca8888151d,0x20022f0000000900cb3b680108800010891332553c000830000041c24ad7e500000400001670e2810880000100005e2c4c0262c,0x1000011e838fe6fd80022c0000117362719ac00001000000b4747b30b,0x40001b2a4a4525fe00001000005813d0b168000004000015a1d340ae800079000003ccd88f73d000004000016a0e1c3b980000b000003cc7426e52,0x20002e0001ac644ca27b380000400001171d20e4a000020000001793c04981]
private def certChunk5 : List Nat := [0x1000008b024f18f500029c00018cb0939aea800008000000584cbfdbd00000400001460429487000020000001044c45684,0x4000040f2c4884560000100001708d8ef5d5,0x800000041131f7a5400020000001044c62a5d000020000001613046bce0003b0001004cb0088dc,0x1000059ac2517b0b000004000018f182ea1fc000010001d8004cb3dbd000040000008113286a5400001000001bc60615a7,0x5f800038b50931c2d6000010000053c4cc334c,0x4000006f18431e6800020000001044c8aee700002000001011310ce8c00001000005981039ef8,0x1000010004d05a3e00095400004ab0e381a800000800003d044c9287200000400001660910769c00001000001bc602f9bc,0x8000000411346b7c800008000000584cf7919000004000006f183513600000b000000b4749b097800004000014f13251d38000010007e6fc6032a6d00000400004b72c0b9e3000255000012ac38224d300000400006ff1804d85400001000001bc6009ff7,0x1000001bc611d1620000040000400134524f400008000000584cab87000095400004ab0e26756e000010000060d144235f000004002dc9f180dfdac000010000033c600705e,0x8000000584d22a7880000400004862c3a2df00000100000df838d57240000200000016132e326400008000000584cb0b640000040000274092b99ac000010000053838a4f1800000400005301320f014000010004f7f9005fd4e000004000006f180e21b000008000000584c2d66f,0x40acd1ff1849a150000010000197860ff4aa,0x100000538108de290000040000530131b2f620004700000008d84c304,0x4000032e222f35380003e000005d474a25b0000020000020113261db4000830000041c248a78f800004000090c3b1c75cc00001000000fc6026e33,0x200065e016340b7180000100002368d8eee6300008000000811332a2420000b0000037874463a2,0x400001160e2490f40000b000007947425ee7,0x2c000002d1d3b1eb400001000000fc60b3cdd,0x200010000004044d268b5000004000006f18401ee8000010000005c4cd2c790001ac00000d71328701c00001000001bc60a0a8f000004000014f4025cfbc00001000031404c805800000040000166091cdbce00095000025444c6ddca,0x100000c704cfd2148000ac000000240378e8800001000000b474b92a60001ac00000d7132e0cc8000010000005c4c52af0000004000053e180592ae00020000002044c08570,0x4000060f183790cc00001000010004c4ef5e,0x40000017132b6e1e00010000004044cad9d9000004000027f180e84b400001000bf9d074059ad]
private def certChunk6 : List Nat := [0x200001000016191526ddd000004000053e184380220000b8000005874fe43f0008d4000046b311bf07c0000100003dbc605c8c58000200003b0113125f700006b0000035c4c37df9,0xb00008dfc8868128000004000006f18132e280000100000c704c2658c,0x8000800000081133931e8000010000005c4ca08ae0005f800002fd0921ddd8000830000041c2452f39,0x1000001bc60f6767000004000003f3b3a85b8000010000045838e5f07800020000020113327e340006b0000035c4c74d5e00000800004f631114ef20002080000008ec42d8c000004000012f090c975800001000035f8600a98b,0x830000041c74dc4fa0000040000ae222321c0000001000001bc60bac4e80037a00000de3b2e4648000ad0000056c3837b8d,0,0x2e000002e11348033800001000014c04d0e01a00004000005c113322a000000100057b004c95330,0xb800000b844d14096000004000031c1324d85800001000001bc60219af,0x1000211004d0570f0002e000002e11324d3640000800002e044c36bb3000020000001613036d500000100005c004c0cd6b,0x400017001348e8d800001000004bc38f5e9a000004000014d1d263c5c0000800002e044c680ce00029c000014f090ce0b000010000017044c29f32,0x2e000002e11349cfbc00008000000584d0634b00000400202a01339ca9c00001000010004c7bfb10000040000274091efdb8000b800000b844c7244f,0x4000006f18234c38000b800000b844c7126b00004000005c11316c05400008000000584c4c78a80a1ca000014e1d099df80000b000000b4742271a,0xf4000016f2c2f96c80000100005c004c9d743,0x4000d6301340675c000830000041c24b90948002e000002e1132312ac0000100005c004c6b2e5,0x83000076bc383d48a,0x4000012e1344de48000010000005c4d0250d80004000005c11318672e0005c000084444c52d6c000004000014e040f92d8000010000051c4c02b86,0x2000b800000b844cfffa0000004000012e0435df8c000830000041c38d56a100000400000171306ec5a000b8000153444c16c85,0x2000b800000b844d063fb80004000005c11327bac600008001e7ac44c9b49c,0x4002f8701329024800003000001cd28738390001ac00002e01308cfb8000010000005c4c1e073,0x2003678000006900a824e8002e000002e113256da6000b800000b844c32bad]
private def certChunk7 : List Nat := [0x2000010000059d00c2c1f00000400103803b2f2214000010000299c7492549,0x400005c31338024c00008000000584c6ea90,0x4000037e0e33da2a0000b8000005874a4fa7000004000042f1818ea28000010000060c3802495,0x3000002ed291d4760000200000016132cd8560000100000210747b753,0x8000000811341620c0006f00006b8c74e7cb500020c0000107091e724400001000004583809189,0x1000004bc392651e00000400003d20e3dfe2a0000f8000001928e75fa00029c000014f092a61d60006080000018ec8aec90000200000016130d3dc00000b0000191c882dd22,0x40000530134728ac00008000000584c8db8d000004000018f181e012000010000004044c670c3,0x254000012b093b0f0e0000f8000001928dc25480002000000023b234d3c00020000061044c298e20000040000166040112d00001000003d044c02e62,0x10000d14888b98d6000004000032e22170e28000010000059810345500004480000225090c37500000100000df83829616,0x100000a744cc40b3000004000006f182c21580003b000018b888b03218000200000182132bb89c000a70000053c24a976a00000400007901317512c00001000004bc600eb29,0x1000084b860f6bdb0000040000017132693a4000010000005c4c8ced780085a00000b23b1e96b000001000001bc605689b,0x20000b00000018747b450000004000e16f181c16780000100000518104b101,0x20000100015fd8b11951d80004000001011344f17e0000b8000005874886c1,0x4000010604484e7c00001000004b810f2ff6000004000006f180d332c000010000051c4c2f514,0x10000005c4ce7c72,0x8000800000081133b952000001000001bc6086396,0x1300000edd28c5c0000000400003d20e2d90c40000100000f4838a5639,0x2c0000a251d3ec03e00008000008044c51968000004000042f1811fa7a00010000004584c33566000004000006f18072bde001e800001e844c1c672,0x1000014c04c74a0400000400001160e108700000010000044c383d5ff0000200000016130dd61400001000009fc6015303,0]
private def certChunk8 : List Nat := [0x400000081132e63cc002dd00005ba4ec54570,0x10000059c38d7373000004000003f1834c774002e800001744ec361e4000004000072a22055d0000010000002044c0d72e,0x4000060f180f1fac00008000004044c01471,0x1000001bc611de3d00000400000851d33de4000008000005184c74a81000004000014e040f279000001000002147409365,0xb000000b474a631a000004000017e04220a5400008000004044c50b89,0x2000320c8c519961000020000001613384e3c000010000bafc60d82d800062400006253b32309800001000005383890a4e8000040000200131cdaec00001000001bc6062c16,0x3b0007830c88d582800007c000004a22352e3e00001000008004c739910000040001f0b0e1b11f400008000033844c319a70000040001f0b0e0975cc00001000014c04c22a7900000400369060e07a4c000001000001bc6003117,0x8000000584d2117580002e00000161d40c3ac00008000000584cc2cde00002c000237f221e383c000830000041c38637d5,0x8000000584d2677e00025c00002c8272753f60000100000238d85c107,0x10001c77c6092239,0x1000010bc6124094000004001e4da0e36aeda0001080000010ec9d3ec0000ec00000773624a28400020000002044c3f17f,0x10c000103b404206b0000010000170c4d01e77000004000006f1837c11601ae20000d71474c00040000200000016131d6d7800001000004f4c4061d7,0x4000012e1347548400001000005982452ed1,0x4000006f1846acb2000de80000378ecf3cce0000040000530133904b00000100000f48383122980002200000083b0a85d000083000076bc38127cf,0x4000231f18356db400001000005981090caa0000040000e441d16a4d800020000061044c23a4f,0x4000006f1832ab3e000010000e31900c6b56,0x4bc000071b2c3c652c000010000005c4c1fe8f,0x4000014d1d365874000010000053810b4deb0000040000017131bfdb600001000091f8b06115c000004000053e18172f780000100000a744c3f579,0x10000059c390cb6f000004000001713430f2800001000000fcb0e9d86800004000037e2c275e1800001000221084c7cbb7,0x100000418110e0b500000400000bf4a41fb50000350000123c88ff8d9000004000012f0e3bf2b600010000004044c63bfa]
private def certChunk9 : List Nat := [0x4000002d1d2e3b7c0000100002e144c358000000040000017130d0c4c00003000102acec30a67,0x400004001315130800001000000fc60152f6,0x400000171309730600008000002e8ec25496,0x20000001044ccbf4d00002000000161318999e0005d00000200ec0f630,0x8b0000045c4d1382a0000200000ce1133fc498000010000c7b888da22b00002c0004c672234da4c00008000000584ca6b9500000400007901322416400001000006f47482a1b,0x20000001044c1c3bb,0x80001600000024a49304400001000000fcb0e587700000400006cf402eb59000001000048e49c182d4,0x1000000fc610fb9a00002c000002d1d2894840000b00000aac7465f31000004000095e180cb85800010000006084c1a58f,0x200000016130a6c4000020000001044c0a2d9,0x40000400133f944c000010002f87860e2b98000004000079013338e9c00001000010004c1e953,0x400001830e47470400001000009fc60dbd4500002000000161330ef5000008000000584c9e22380000400000de1d269a2c00008000000584c6bc000000800000041131485680000100003910743ceb1,0xb800000b844d12d06000004000170013381390000b8000153444ca526d8009e000009e13b0c5be40000100005c004c1fa24,0x10000017044d19a9b,0x10000017044cfacae0000200000016132a8e6c00001000010004c610ca000004000012e04070cf40000100000f483811349,0xb800000b844ce78f380002e00000165e18037a0000100000040ec3bb7a,0x20000100000530752012d0000200000016133758bc0000100005c004c60e3e000004000017e041021440000100005c004c2673e,0x100005f904d25282000020000422113331c680000800002e044cc0b88000040000a9a1132eccb8000b800000b844c957ca00000400540cf18228c860003e800001f07434ffd,0x100005c004cfb22600002c00000175e329294000010004debc60c55b3000004000014e0e2ec2e000001000024c84c28fcf,0x1000009fc60e36408000040004b813b103500000010005a57c60195f8,0x100005c004cf2dde00000400000cf181d02cc0017e00000bf4243efb9]
private def certChunk10 : List Nat := [0x2000010000021075261f800075c00003af0e33d024000b5000010fcb0b8c40000004000014e0e20fafa000b8000153444c59aca0000040000bc61d0cadd00029f000014fcd8258268002e000002e11304a98e000b8000894844c0ca3b,0x2000080002bd844d137d20000040000017134154e600010000017044ca951080004000005c1131ad5800000100000598106a960,0x4000001713350364000010000053838be5150000040000017132f872c000830000041c24a239900020c000010709240bf6000b800000b844c6d3b200000400001171d0d95260005c00015ec44c1be01,0x40000017133433ce000b800000b844c235ae,0x95400004ab0e3f520a000b800000b844cc0f14000004000002d1d2a3656000b800000b844c7703c8002e000002e1130ca10200010000017044c0c4be,0x8002e000002e11342dd08000010000005c4cf5cae000004000053013304f00000010000063810b2891,0x400001660943f6720005d00000100ed0c9aa000004000001713317dda0000800002e044c69c838002e000002e11318edc60000800002e044c61963000004000027f180c1e78000010000005c4c29943,0x100014bbc60f272280000400000841d32c82800001000001bc60984490000200000016131c5c7800001000004bc381e9d8,0x400001160e3566c80003b0000c8fcd8bb3d1000004000060f181dff380015a00000ad424666f60000200000146130fcfc000008000000584c054fe,0x800007a044d097820000200000016133b49d000001000010004c9528a0000080009f7d311a6e18000010000123c605bddb,0x10000004044d13d2800008000000811336d0c000001000606fc60d0349,0x800001c531415da400001000001bc609a82800000400005060e15be14000010000044c38512b780000400000103b0e1dc00000100009b7c602c925,0x10000044c38c1828000004000053e1824052c0000100028638b07d009,0x4000006f182fe2d00000100003dbc6098088000004000006f182533f000001000008b0241534e,0x20000b0000001874d563c800e6c001361340318e6800008000000584cb9d91000004000012f0e26be3400008000000584c2c5a1,0x1000004181113c08000004000006f183a486c00001000004bc6081cd7,0x4000006f184842d200008000008044d1e1130000040000116043d004e00010000004044cde5630000040000abf182b98c8000010000183c60a0ac8000004000001713104b4400001000098f86008329,0x5f000002fd28adc6500000400001bd1d2a0a6400001000001bc60156e1,0x4001401f1842507000001000056386002e58,0x1000001cd28d66bf000004000003f2c1c6f380000100001568c465065]
private def certChunk11 : List Nat := [0x100000214751dd3080008000000811340e2a800002000001f474ea99d0000080001c951d1ff9bc00001000010bc60089c5,0x1000001bc60d1e81000004000001713335bcc000010000053810b521300002c000002d1d2a910400001000004bc386b516000004000006f180494a00000100000cb88805ef7,0x4000002d1d43c4480006b000019c04d036800000040000017133250fc00001000004bc248eada,0x20001080000010ec541a2,0x80002c00000061d1ca1d60004080000100ec092cf,0x1000001e844cb03e70000800000041131eec840000100002fc8882a257,0x1120000a2b4247998b00000400017e4131dcd8000001000005383876fa1,0x8b0000045c4cb33cc00002000000161323909800020000001044c78ef2800004000020013163b7a0000580000009285228c,0x80008200000083b37122c00010000002044cd2478000004000014e0433c57800001000014c04c68426000004000002d1d0c4bf40000100000538600e843,0x8000000584d0cc3300008000000411342d12a00008000000f8ecacc3c00033800006711329ad0400001000014c04c8ce2b,0x2000009511346a1d8000010000053838f0c6e0000800000041133ada340000100000458107efef0002e8000017e1d171f4e0000b00000018740ffb7,0x1000345fc60479f60001e400000f336065eec00001000010004c0e904,0x20000580000009291eca48000ee0000076363053c800255000012ac38088e8,0x8000000411332b15a0003080000010ec8180700000400000d5591d919400020000001044c464c6,0x29c00018cb093c77480000100000df8386c1d0000004000031c1319ca5e0000b000000204c64fc3,0x254000161f09457a1e0000b000000204ce7203,0x8000040000298132faa8c000010001443d8cb90bb00000400001062c1b6eb000001000012792857c7c,0x20000b00000018751b0938000d400002134a35183a0002900000008c43aace00014c00001f34a0e93820000b000000187408b04,0x1000056386077691000004000014e0e1bc6e60001b00007f6cb007af4,0x200002000006d874e6b41000ff800007fd452322ca00001000002107431653]
private def certChunk12 : List Nat := [0x1000005181117e5c0000040000106043ec5f800002000013d8c4856cf000568000335d091251180000100000998102fa09,0x100000c10251268180002c00000081322b43a0000100000a604c7e1b9000004000010604158c6e0007100000029280bc69,0x8000a40000002312f52ca0000100001aa0eca853180010c00000081328a3340004300000434c49bb3d800004000028e2c1cbc10001c500001c54745d7a78001e600000f236164ca00000100000458104a397,0x80017a000000245457d900001b0000028cb0f5cdd80000400000f41336463c000250000c80c88b10f480000800001f21d08c9100000100000598101646a,0x254000082722451e9600001000003d04c8dd73,0x4000012e0440c33c000010000044c38d22598000040011c854534721c0000100007b109c64f4e,0x80000400000b2363cf89c0004f000004f4ecd55a680000400000de2c3317780011f000062ac8868b4100029c000014f090f110600001000015a04c10f82,0x4000065e1847700400001000006f4750b58080000400001d8134151cc00001000006f474d21e580003e00000064a2f3aa0000a30000051cc46faba000004000012f0e11255e00043000000204c3a2a6,0,0x10000059824e8004000004000053e1831fc9c000010000012cecb987d000004000018b2215a6ea004038000000900418c880000400018cf310fb9f6000010000059d002f7b3,0x20c00001070e276f38000830000041c248992e80000400001e62c1541f80000100000638101a3ff,0x1000157288927ebd000004000015a1d3ff110000010000121874d3af500000400003134a30494c000490000024c74813fa0000040001afd1304a53e0000100000238d80c67c,0x1000012409d049eb0000a4000025c313f14d00000100000f4838f0d8e8000a4000000e453726860000100001d70747ad4f80002c00000064a123da60004380000218d839388,0x80036e00001b61d3e1ef20024f80000008b08ab2e000448000022509079a520009e800004f0740a430,0x4000018b2241b80c000010000121874f73fa00075c00003af0e39aaf00000b000007604cb062b0000040000146042290ea0000b800000587482337,0x200002000006d874cd6b50000040000147222e5566000010000021074a632380031c00000044526e9ac00001000346584c3439e0000040000057400a549c0000200000714c408fcf,0x95000004ac24f3e4b0000040000ede223a87b60002f0000001928c14f980010c000001a40168ccc0000100000c10242781f,0x1000037fcb0ed4c580000400002d44528dbe80005300000ad09c8bf928001ac000000a311c6ad60004300000029281744f,0x2000da800006d07422924000004000001713051316000498000024874024df,0x14c00000a71340f9060000100005c0d28dcf2e80022c0000002312977640000100000c10246e9a100000400006851d110978000830000041c2433649]
private def certChunk13 : List Nat := [0x11200000894246774f000008000013d1d1820900000100002e144c39384,0x10000005c4d10fc40000040000304093fab5c000010001b12874a78cf0000040000017130f74320000b00000018741a65b,0x4000018a09341c4e0000b80000058747388d800004000019431173fe60000b800000587423416,0x2000010000021075229230000d4000023e22439b600000100006b8c74b117b00000400000171317b8c800001000004181016559,0x6b0000035c4d1a4e10000040000017132deef800001000005853caccf5800814000040b362123320062e8000317114528fe00000400001670e0ac0b200001000016191428be9,0x2000010000064928bbfdf00020c00001070920cc28000010000005c4c05788,0x10000c7b889142920000040000166040ad49400001000000b4741c971,0x83040200001004f3848400006b0006b0053ccc1b00010880001089132a9c1400001000004b81024414,0x5c000202a44d1626c8002cc00014fb4a40f7bc001030000081d148ecc80000040000146041673ec0000b000001704c2222f00000400001660906c0360000f80000019281768700022c00008441301f708000010000044c3806255,0x1700004a091343da14000010002025c250da2200002c000005c131456bc000010000053c4c3fa4d00000400002b6040693760028980000058740c7bb,0x2e0001ac644c773ce00002c000005c1317915400001000000fcb050fb7,0x80001600000024a45c8060003d00007fbcd89f0d780007e00000023b219ebc000010000170c4c6cf2000000404b6b7a22169e80000010000adf04c1f9e20001bc00001bd1d03f82a00292800000391406bff,0x100001cdd011e3e5000004000012f3644a07400001000077504ce03a3800c4800000023b2eaee000001000109604c6993600000800004f63109f6ea000010009e05cb01d5a2,0x801dbe0000ede3643c8c800079000003ccd83fda7,0x2c0035b7722409b68000010000005c4cd3c5d00000400001062c21e8200011200000894241c233,0x4000001713357a62001e900001e94ec6b549,0x10c000010d314706a800001000005bcb0ab02a,0x80002c00000061d3e234c000010000060c38e8e6b0000040011e0b4a0a25e80000100002b8888287e3,0x4000056e182d2e0c00001000015b8609be0f80002e00000161d0723b8000010000059c38017c7,0x10c000010d311478100006b000042204c21ff7]
private def certChunk14 : List Nat := [0x80004c00000064a465360000010000005c4d1604c0000040001dd4134056d4000010000005c4ce9583000004000014e0e2b458000001000004f4c4a3f94,0x15a00000ad42525f7b00004c00000274a445040000010000005c4cab626,0x10000015d0110a680000d400001a94f3adca60003d00000058d895e83000004000053e1817ea6800001000025786030a9b00002c000005c130846b4001120000a2b42420845,0x95400087430e4a0c88000010000041c4d05ca4800a4a000000e451e260400001000077504c6a7b1800c8c00006471d1860ce0000f80000019282b5a3,0x5c000189e44d1e56e800e24000071331414fd00000b000001704cfde0b8000040002d0c1d39e41e00539000029cd143423a000004002af4740082d0a0006b000116e04c1c707,0x2c000005c13315074000010000015d00a004d00002c0000b431d1e41880000b00004af47433374,0xb000001704d14db80000040001dd4133e854a000010000021074b12f500000800002751d2be90c00001000045709c94440000004000065e181eb838001d700000ebc383d04a,0xb000001704d0f6c300000400001670e3048dc000b300000b3474b92e600002c000005c13166a8c00001000001ecd83c9fa,0xb000001704c9b9bf8015bc0000002401ceb2c0000b000001704c45b2d,0x1000008b02497dd300002c000005c131b65980000b000001704c132fc,0x80003e00000024a4901320000b000000204d11a7c000004000ed9d1d3b71d80000b0000191c88c96d5,0x10000083515142ef00000800007d5593a11500000100000bf49cd857e800224000045e40283d7c0000b000003cc746cabf8000a400138a14f1771f00000100000f483833626,0xb3000005991341d34e000a3000000204cd9b2680000400003c8131dce6a0000b000000187466d21,0x40009bb02740c01a0000f8000000928ad7af80002e00000161d21811c0383c0001c1e44c31df6,0x8000f6000000236470d3800001000264204d0020d000004000011604332aac000010005ace04ca52a400000400001bd1d0ab1d4000010000059c3827d17,0x20000100000d09291368900000400007a45944888a0000100000a604cd644b8002ea00001741d1f5d540004300000434c473bf58000a4000000231184e940011f000062ac8828b31,0xf8000007c53ce3ac78000040000298132970c400001000025786061b2600095400004ab0e1496b8000950000587c24205b6,0x1a480000d254545911e0000b000000204cf42bc00022c0003a24133ad4960053b0007074d0070924,0x670000033cd8b741700000400008da362d3914000010001e274749605c000004000012e0416a05800001000cc6e49c4683a,0x300000a3cecdfd89]
private def certChunk15 : List Nat := [0x200001000008904d2521680014c00000041d45f02400001000012409cb5d8700000400008da362c0bc40004300000434c4a911d00006c00107e32c18c5120000100000650c41d3b0,0x4300000434c47a798,0x100000f4838fd61f0000040000339133c31b00000b0000191c74a4444,0x10006107914d1e2a80010c000000813073e900004300000434c40cdf2,0x95400004ab0e38259200001000003d04cb09c9000254000012b0929ba4800001000004b84c5acc0,0x20000100000628d927f3e00002c000064722488b44000010000197860da36400000400001670e26d0cc0011200000894244c7fc000004000012e130a60ec0000100000a3cb027f7e,0x1000004bc38a788600000400000851d29399400001001311b8609275a,0x2c000002d1d2e11b4000010000051810708bb00002c00000175e0547e200043000000204c063b7,0x100089c7c891c1af0000040000057403c584800001000000b474e72cd80064e00000024017abee0012f00000008b0475c38000fa000007c1d10c0960006f00000008740ae43,0x1000004b810c9aa800002c00001d8132f8cea000de800006f07494df1000004000049027241ddc003a1000349ec38734ff000004000017e1807d5be00001000002c8d80e3ea,0x100000f4839052fd00002c00003081340468a000010000045c74d13cd00000800001c53132e99400001000c06813cbe432000004000016a0e175cbc000830000041c242f813,0,0x4000012f0e1f6d6400001000056386055380,0x800d0c000209f4a4914e80001f000048ad28c4e508000040000194312bb1620000b0000257c7484cb980137600001f24a17a8fc0011600001164ec4559c800c8c00006471d073e600000100081359281c065,0x4000014e18180f0a000030008e4ecec0b86d,0,0x37000001bd28eba98000004000540c1d3723ae0006d00000018ecd5cc18001ea000007a592fbfea00074000000093c67852,0x86400004331d42655800001000012409c8ebf20000040000112451d0904000010000005c4c5809e,0x1000008b0250af0a0000040001b5e1839c75c000010000005c4ca1726,0x4000014e0e47da140001f0000122888f287100017c0084ab64a283ca80001000043e849c9765d00010c0004dff312492bc002050000102cd82a035]
private def certChunk16 : List Nat := [0x40000017132b158400001000012ac7413569,0x1ac00000d7130f877400001000004bc241b0f3,0x200013000000192922ba40000040000b85134710ac000010000005c4c42d6b8000940000c6f400b2fb6000ba800005d0740de14,0x10000060c38fe07a80010000000164f305a3c001120000089424842a0,0x400002fd273b6528000010000044c38e7cbd80000c00000be4a33a6a4000010000127928a08a40000040001e6d1d0f9c440000102a68770c4322fd,0x4000115c273f074000001000002fd2844c00800f5600000062c1045880000b000000b47439145,0x400309991348359c000010000053838ff62d0001f40006785633c76c40000100000eb8ecdbe780000040000ae2220e04200000100005538b00053a,0x20000100000210751be2600000400001160e46f3e800001000008b024dfed7,0x40000166041fb6400000b0000c86c88456d1000004000013d310cba520000b000003787422a30,0xb0000079474f43de00000400355862c297664000010000051c8899f24000004000012e132090ec00112000008942480123000004000018e041b567000001000005f81007183,0x95400004ab0e43ea980017e00000bf424bae4d8000040000194312d365c00001000005ac4ca06d600002c000002d1d08bc9c00255000012ac380f3d4,0x1000082a889018320000040000275133c02fc00001000000b474caea90000040000166092afcd80000100000598109c16a,0x95400087430e36ee740000100000df838c818b00062400003133b22aeb40000100000d644c5e18480031c00000041d169c5000001000004bc24463ff,0x1000035f8d8daddc00002c00009332232b6e20011300002afd28beb82,0x1000000b4742e65b,0x8b00000b988911698000004000032740409c34000a600000534c500a6480003e00000064a3271380189e000189e44cb553b80037a00001bc1d24eb800000b000001704c44f8d,0x100000cd4c4cdb2f,0x4000014e0e377c900001b0000028cb0c4b5880027800000061d2610ba0000b80000058745fdf180002e00000161d10d2800000b000001704c07cf9,0xb801776991321f32e0000f80000019285ae1980001600000024a116ba400053000007cc743b09b,0x2bd80002bd91346ac2c0000b000001704d1077080002c00001e51d438b100000b000001704ca584000000400004902725e96c0189e000189e44c946e18015bc0000002402103f000001000006282473601000004000009f1d1744b80016a00000b54c453c54000004000016a0e0e63200000100000c10241930c]
private def certChunk17 : List Nat := [0x1000008344cda42a000004000053e18316784000950000beec88507bf000004000016604006aa80008b000008b44c000eb,0x20014e80000a70750624c00002c000005c13314a4a0001f00005a1cecc0133000004000014e042b7c3c000010000021cc4648e580000400007a41d17bdb80000100421294741aff7,0x800256000012a454049bc00001000000b4742a140,0x400000171343ebcc000010000062824f0de20000040000087312376b8000010000adf04c6c65d,0x2c0004c67223b2568001030000081d14accac80627800062791317de400001f00000128884b5af000004000031c130962d80000135f2cb409c2420e0005a800002d5310603bc0000100000cd4c413a19,0x100000cd4c4fa84f80044800000061d3b7c2e0017480000060eced3aa8010880001089133183380000100001568c4b70b88010880001089131f95a4001d700000ebc385c628800170003cf5913040e4c0000100000c9d0004cf6,0x1000014f8604560000000400003353110cf20000010000059c38370f7000004000037e0e06ddb8000010000009d280c10c,0x254000012b36417cd40006d0000036d14df01c00038800001c5312644200000100000295145276f,0x100006ca928e21e80000040001dd4132bc9e8000010005c41d289c62b,0x400000171349fa98000010000059824c34d3,0x100005538b069b9a,0x2000010001ac604cb6eaa0002e800001751d2601780000100000c704c51c57,0x80000400107f04f31e38c00001000009d024aac0c80003e00000024a1968f40006a00001dd5644e9a0,0x10000adf04d1e8bd0054d00002a6913216ac400001000005383872921,0x100000df839162ae00047c00018ab22457e5a0022f0000000900db2970000040000bbf2c316f7c015340000a9a44caec75800004000007c632515e40000100000458102ef8c,0xa600000534c4e174700017800000ca2731bc480000100000df838981cd000004000056e181e85440000b000001704c60701000004000055a311612a40017e0000e2d4242daef,0x2000010f5097204cfc4e900019c00000cf3625529a000010000053c4c20d14,0x8008be000001a401b450c0000100010c053c1601c,0x4000be1e1847ed0400001016cc8288904cde,0x20012a000009556457365]
private def certChunk18 : List Nat := [0x20002b00001da900e2b1400056800002b509389f3800001000005a838cec8e5616b805616b9132ad2c000001000009d024404b5000004000018a090e928e000010000021074212f2,0x1bc00001bd1d47cadc00001000001ecd8fb81500000400001062c3d452c00001000098f860f2d6e00000400004861d26e248000010000021cc473f5000075c00003af0e16c1a0000a70000053c243030a00029c000014f360bdb1e0000f8000001928249f9,0x100001ca88860e908007da00000024f0b64480000100002f691428ef4,0x80001600000024a3c0790000010000012c74c8e4d00000400000851d22967c00001000002147464a0a,0x400003b51d23537e00049800002487452908,0x48c00006d32c47a86c000c100000c14c51320c0000040000add3143403c000010000036c74f451400056800002b5093b267a0006f00000008745a7a5000004000031c1315437000001000000b47443ece,0x100001ca88898901,0x10000c7b888f639600047c00018ab2236935e0000100000798b058b8e8001bc00000021d04310400001000004bc3808617,0x1000012409d1cb0d00000400001ad314652d40010300014bdc88984cc000004000033531223cae0027180001388c47c7410000040000017131f1c480000100067b50743bc910000040000017130de854000010002a4d84c26b1f,0xb0000191c891f44580000400000de1d475cd8000ba000005d475175ff80002c00000061d45b13a000db800006d874f52de000004000017e18105e260000b0000001874064bd,0x1000007cc74adc18000004000115c2723f2a00012e000009751407c57,0x13000002fd28f48a2,0x400000171344e2e4000010000dbb860f8369000004000030409366b140001f00000128884f73c,0x10000b4249d1f0f200020c00001070e37cb6e0005f000000192862f47,0x10000005c4d1d502,0x100005b58891d03f00007c000008e223bb4400000b000000b474b286400002c000002d1d1bc4c20008380000418743e8fd0000040000017130d744800001000006b4c43086f,0x100000f4838386f4,0x8003b00000002134462ec0000100000f4838dda6f00000400046251319d45c0017e00000bf424041b3,0x8000040000b831d466416000de80000378ecb1a93000004000047a0e2aaa640017e00000bf4247ff8f000004000f56e18161f520004980000248744536400000400001130e0ce7580000100000d644c2facb,0x8000fa000007c1d497d3a0001600000019646f35d000004000093d1d0bf7a000001000006381016b59]
private def certChunk19 : List Nat := [0x40000112454452f200216800002c8ec7b467,0x10000060c3905efb0000040000c493b0e8dfc00001000005f860033e5,0x10000f9b8d8f2aa700000400007374039ec3000255000012ac38880cb000004000018a0912ac8c000790000299c8845c06800610000000213100b5400001000004bc2431a88,0x800004000014f2c45e1ac00001000004b84cb3ef8000004000051f311596b4000830000041c383f61a0000040009a6b310f8e120004b80000079282ab0b,0x568000335d09412b6a0000b8000005874aad268000d80000002592277ee0000b000000204c55ecc801fc200000024f0bf44400001000005f8600587b,0x100000598111af6280000400000841d2f21d400001000005981091c8900000400001670e1a32840000100001868885a7fb80000400000841d07d20a0000b000000204c1d3ea00000400001bd1d06da1c0000100006b8c74101dd,0x800c8c00006471d4656bc0000b00008dfc890f3a980002c00000de1d40124a0000b000000204cca446,0x2000010000170c4d0a69880099e00000f64a4287ce0000b000000213cd2e5080001600000024a33b7b8000010000c7b888ceba600000400016d71d1962a400035000017d888536310000040001a2d3107921400001000004181013476,0x4000016a0e3f8bd2001e900001e94ece0ac600000400000851d33720800001000014f860a479800002c000321b22271a56000f9800007c8748fb2c80002c0000008131b4a3800001000009d0245a353,0x10000012cecd27e6800f5600000062c2268da0000100006e913c80dd5000004000029f4a134fb80009d0000225c8825b84,0x4000002d1d4423840000100003e3860beeca,0x100000418110628180037a00001bc1d375b8e0000b000000204c15fa3,0x40001a80272fdcee0000b000000204c9a65a80002c00000061d2178ba0000100002a78b084763,0x4000747e4041e70c000010000a23c38d637680019c0000002402e4610000010000ba3c9c96f02000004000017e400726c80000100000cd4c410be7,0x40000e4b2219ac66000bf00000bf564613d5,0x20000b8000005874e44120000040000116043649ec000010000063810bf97080027800000061d1109540000100000418b0042b0,0x400002fd274913c80009500034acc24b531e0000040001a802710fcd0000010000baf8880517f,0x100000cd4c4e89330002fc0000a7322272d000003b000001dcd8279d1,0x200001000007604cb2ed50000040002f1e1d2479c00000100000a3cb050c85,0]
private def certChunk20 : List Nat := [0x100000f4838fefd7000004000003f2c3674980000100000cd4c4d274c000004000031c133421c00000100000eb8ec85fc0000004000053e18126830000010000c7b88826c8d,0x20006b000000084d2168a8002cc00002cd31462fc8000010000186888f29d2000004000037e0e34931000001000000b474cf2e10000040000ae22227b6280009d000006c8887ce148000fa000007c1d1be568000010000044c3851c74,0x4000037e0e49998a0000100000a604c4da5c80002c000000813097a4800001011fd9d11420693,0x80002c0000008134868bc000010005ea3860e4682000004000288f0e3685ea0001f00000029282722680002c00000204f08401000001000025c09c01a4c,0x20000100000f204c9473300044800304c50921f01a0000b00000018745d2f8,0x8001e600000f2362ba48a0000b8000005874a7ac600006400000f64a1df67a0003b800001d8d8411d4,0x2000010000170c4d0c0a2800004000014f1336ac6000001000008b024b72f682dfd200000083b1d29c00011f000062ac886b7ff,0x896dae00001723130da460000b000000204cb86d0,0x5f8133373d0948c024000010000051c891dea90000f800000a61d3eca88000010000197860b63fd00000400004872c2b8d8a0003d00000018b09c88e80000400003c81326aca60000b000000204c41177,0x4000014e043650fe0000b000000204c9c4bc,0x10000051810ec85a,0x95000004ac242c350,0x20000b0000001875267560000040498329134848a60027180001388c4d5378,0x1000004b810a35240000040000146041fd17600001000007604c63346000004000012f0917e60c00001000008b474208eb,0x800de40000004453bb0b800001000006f474e7f4a00002c000006f4a37cbaa00001000015a04cdde1680000400001d8132c75a60022f0000000900a11b0000004000065e1811c22e00043000000204c363c3,0x95400004ab0e2e88ea0000100000830ec2ec7e,0x4000022c094910fe0014100000008ecbfa8a00019c00000cf362e12280000100000c704c0df80,0x80010c0000008132fcbfc0000100000ce44c76ef4,0x400002ab1d4930000000100000c704cff67f00000400002274a2b7c2800219000010cc74a03ce000004000106b221f4f840000100000458106dcc4,0x1000024c84c7b22e]
private def certChunk21 : List Nat := [0x100000c704d27f5d00007c000004a2249bc1c00001000015b860e3d3400000400001670e2270cc0000100002b888876eb3,0x20003b800001d8d9114390000040009bb0273f0dd80000100003bb0c41522c,0x4000072a2248ff8c000a70000053c24825fd,0x800004f6313d60c80000100000638108cd1000095400004ab0e1e67fc0009d000004ecd87436f800004000008e361756f4000010000027c741e7fb,0x1000000fcecfda5000000400004902727f35e00539000029cd1445f79,0x80002c000001e4a3d1a90000010000045810af658000004000066d1d2ac58400001000011e83880290000004000012e04155d700000b000000b47441a3c,0x20004980000248745fa9a80020e0000002400aad20000010001cc29281643f,0x4000022c090b8b7800001000098f8600f7ab,0x20004a80000251150ae6900014400001162c2e35d800001000106009c3cbfd80037a00001bc1d0c42940000100001ca8881de73,0x80000400000de1d29a7180006500074634c47d26800022c0000459131ca9c0000010000005c4c696a2,0x400012e731435058000010000005c4ccec980000040009908132d4586000010000083514945db8018ba0000c5c4520f2d000001000008b4746ffec80002e00000161d11913400003000001cd2828f89,0x800004000028e1d24fe2a000010000062c74760ff80000400000841d1709580000100003bb0c44c530,0x940000ab3223e7344000010000021cc406aed,0x2fc00008f51d495ea20003b800001d8d8d353e000004000027409250884000010000005c4c7ee708061aa000186a311ef2be0004300000538d868d97,0x1000001bc60783e2,0x4000006f1833005c000010000baa87494567,0x1000001bc61033d7000004000042f182a56fe0001880000060ec9e52100020c00001070e18bdfc00020000002044c2b49b,0x4000402f1846736000008000008044d190de00067000006711336bcdc000010001c0404c9c5b500000400001830e1fef4c0000100001e404c79f050000040001ace2703f28a0000100dff9113c0a832,0x8000000584c9f98a0000040000166042032980000100000ed4747cdf500020c00001070e1ba43c00008000000584c3965d,0x40000f6f183a4360001120000089424d38a3000004000006f182c837000001000001bc60aa808000004000061a22266da800001000000b4742c226000004000012f0e086b18000010000c238600ad74]
private def certChunk22 : List Nat := [0x4000053e1844b3540000100001e404d0ff5100020c00001070937f2540001000003d044caee63000004000016a0e2605ca00005800000092854332,0x40000400133cd9e800008000000584c9d67f0002e800001751d169e24000010000060c3843580,0x4000006f18451822001120000001874a411a000004000056e1818a35800001000014c04c14437,0x4000001713377c0c005e300002f1cd8d069e00014c00001f31d311a0c0000100002afc606d681,0x400003d20e3f4ca4000010001ffbc60c63d180ab7a00001741d30e9c000001000001bc60928210000040002d09272306e80006f000006f474005a0,0x200010000004044c5f9988000800000ec1130cf350000010000027c6025a12,0xb000000b474af866000004000006f182280a0000a600000534c480e92,0x4000ce922741183000001000000b474ff09a000004000003f183f482000001000001bc60efb698000200000201132d980c00001000000b4748e2c1,0x80008000000811316b284000010000005c4c12719,0x4000072a2241520e00020000002044cf059c00000400000171339dd66001128000089074cb59980017a00000024521e9360000b00000018746dc330000040000790131951ec000010000005c4c43592,0x12440017673224795100005e000137649cdc5dd0000040000d7f1335d32800020000001044cb39ff000004000006f180fd4a000010000044844c1fa65000004000018e040378940000100000538380470c,0x100000eb8ec21283,0x200000016134991940003b000041a8d84c66c000004000022c0913171c000010000021cc40b310,0x1000010004ce07f200002c000002d1d0aec3c00001000010bc6022a18,0x200000016132f87e800001000000b474af25d0000800000041132592a000008000000584c77602000004000002d1d1dae5c00008000000584c5a0670000040007600130dde5200001000008004c2bbd4000004000061a220a16940000800000044ec0ec5e,0xa600000534c526cb080003e00000064a3c7960000b90000d5ecc460048,0x20000b0000001874a20b60000400000081131b1a7400001000009d02449d7d,0x2007a080000100ed2376b8001fc000001259475bc800001000001bc610d1c10002fc00075e35e3c54640000100034b6c38d30f100000400071df182a51e800008000000584c75a2280008200000023b138d0c00001000001bc60009e9,0x1000001bc61282060002e000002e1133abb3c00001000001bc60e091400013c000009f312684880000100000df8388bc86000004000028f2c2194d80005c000084444c717a2,0xb800000b844cd9b8e0000040045b801334ccd000008000000584cadd19]
private def certChunk23 : List Nat := [0x8000000584d129af0000200000016133b9f040000b000000b47469ca6,0x8000000584d225a30000040005f413b2d890800008000000584cac090000004000016a0e1d34dc00001000000b47469a92000004000014f1317b7f400001000005f810540dd000004000017e041269f0000b800000b844c24e35,0x1000002951526d7c00002c00000f31d40164800001000002ed28f4dae00029c000a5b3093a94e800008000250444c973ca00000400000c13b0bf36000001000000fc601d86e,0x56800002b509473ca0000b800000b844cb3bb200002000101511326a4bc00001000009fc6044b0b,0x400003040946d2e4000b800000b844d0015900004000005c1133fc5dc0005c00015ec44cf54ac00000400001160e33ba1800008000000584c9a6b3800008000425d1d1edcc000008000000584c4ba0a,0x1000004b81121be900000400017001345471800001000014c04ce6e08000020000001613346a24000010000051810c817080000400000841d26502c0001000045b844c73858000004000006f181a5c3e0001f00000e8d28310d3,0x10000005c4cb9eb68002e00008b711327453a0000800002e044c8f3dd0000040000106041cc0f800001000011e83811cb2,0x400017001348f082000b800000b844cdf06a000004000060f181fd1ac00255000012ac386a87b80017c00000064a0714640000100002b888805477,0x2000b800000b844cdaafd0001bc00001bd1d1a825200010000017044c5e897000004000018a091556340002000000204ec2171a,0x400001660449c434001d700000ebc38d782c000004000018b2230b036000b800000b844cb57cc80004007e8e61131d3ac2000b800000b844c6ff14000004000006f18133b260002080000080ec204c1,0x80000c00000203b3bfd2200008000006084c6c27e8002e000054d113171aea000b800000b844c541ad80000400017034a1288880000100000c704c43aec000004000012e040af102000b800000b844c0e065,0x40000166044994600000100005c004ce99d180004000005c113069356000b800000b844c118a3,0x8002e000002e11332804400001000014c04c1cd16,0x200010000017044c382f60000200003d013b0b77a4000010000005c4c027f8,0x100028e3c60fb6740000200000016133b84d000001000000fc60e571000002000000161337a01c0000100000cd4c4dbd7300002000000161335b2d40001d0000eabd148934000000400003d20e1cab2c0000100000214744c283,0xb000000b47524cdb000004000014e0e4312ca0000800000008ed03bfa00000400003d20e2af13c00001000004b81088b49,0x1000004bc60f7afc00000400001130e0fafc000001000005f8102d9d1,0x940001487223ce3cc00020000001044c8191100000400003d20e1bfa38001e800000f444c2227c,0x8000000584cb8d360000200000016131b45a000001000014c04c54036000004000012e1309dd6400001000076bc6026b5d,0x11f000062ac891cf6600000400007d43b3d47da000010000170c4cc79c60007a000003d1131a700800008000000584c3b4ea]
private def certChunk24 : List Nat := [0x100001bfc60bc68b00029c007119b0929e0d000001000004583862467,0x20000010113447d0400008000000584cac741000020000010113174b0400008000000584c4346d,0x15a0000cd742527f6600020c00013730943d534001d700000ebc38f1cfa80004200000043b2f8224000010006da3860a1d5f00000400003373b1c10680000100001e404c07652,0x8000007d1d368d0400001000015b8609b3cc00000400001830e25619c00008000008044c749ae0000200000016131293f000001000005981027a20,0x8001e600000f236214ac80000b000000b474543b400000400053c30e083ab00000100000c102402d1b,0x4000006f183b5b28001d700000ebc388a24f000004000010604135af00000100040e00ec31acb,0x2c00006472232b80000001000014f86092519,0x4000027f1836f3cc000c700000c74c45d6b1,0x100001978612007100000400001160e14d1ac00020000002044c374c8,0x400000101133f9e6c000c700000c74c486e160000400000ce1131e11c4000010000945d146ba600000040000abf18170fdc000010000045838222a6,0x40000e441d48720c00020000002044cc9e8e,0x1000005f8110029f000004002799f18277e9800001000224004c934d100000400044af2c21e5180017e00000bf4243498a,0x8000800000ec11348413c0000100000a3cb08161e,0x400001160e484c840000100000a744c038ba,0x10000ce004cfd9bc800814000040b361b66b800001000000fcb05727500000400001ad311273480000100000538601c27d000004000012f090696d4000010000053810164a3,0x4000006f1849629c0016a00000b54c470ca08001bc00000021d0e2dc8000010000027c601e667,0x8000400000101130a32b000001000004b84c271d8,0x1000010004d066c7000004000231f181ee8e80000100001e404c6f35b0000040000017131544e80000b0000191c88370d40000040000335310d2e8400001000009fc6008db3,0x4000065e1847fc00000010000005c4ce8afb0000040005283272f29d80005f000002fd289fe67,0x4000003f182f2758000010000005c4c8e6d00000040000017131fef4400001000005f8605e15e]
private def certChunk25 : List Nat := [0x8002ea00001741d396bac0000100001e404c7ab59000bec00041932218be5600020000002044c0dc58,0x40000f8e181c20780015a00000ad42418c7d,0x5000003787514e5f00001400000de1d447ab40000b000003d04ccbd72,0x6c00000a32c41efd40000200000bb874ef003000004000051f36345d90000010000005c4cc10af00075c00003af0e29b7f600182000018244c7ddee,0x40000017134113940015a00000ad424f83ce8002cc003e9491338fa9c00001000004bc24cf14100000400000dd1d2f7134000010000d7e44c63ca700003c00000971d1843180003d000005bcb01910a,0x67000003391341a55a000010000037874f54ba0000040004bff0e33eb72000010000037874833e000000400001830e1fafa20000580000028d868365,0x4d8000026d1d37ef8a0000b000000204c98f218000040000eb14f1d72ba0000b000000204c59764,0x200005000001f07513f81800014000007c1d3db33e0000100001bf074af2a680027a000013c1d1cdcbc0000b00008dfc8872198800016000000a36155a5200043000000204c151a9,0x4000017e043867140000100000ce44c8cc9a0004d8000026d1d093ffc0000100066370241db0c,0x800014000007c1d27e6b40008b000116e04c634ba,0x1000000ccd83afd6,0x400001130e4922f60000100000374752407800000800002ee1d1db71800001000000ccd801e87,0x400001130e43b03c0015a00000ad42502323,0x800016000000a3642b1a4000010000059c38cdb488000040000d531d274ebc000010001211074639ee000004000001713109ab00000100000638100a5b6,0x20006380000059651c9ef000254000012b092aeb0800095000004ac24a2781,0x200000bb875190a700000400000871343cc14000010000041810dd349000014000000b3636f58e0004a80000008c4a95ab80003c00000971d2a0848000010003b65cb026c52,0x14000000b362aefd6000ec000000084ca6be48000040000166361911640000f0000025c745d5ca00000400000333615574c00136000009b47411ad7,0x20004a80000008c4f1b6500020c0001373093a17c80000f00000b507490d15800016000000a360aa1ca0000b000000204c28ea9,0x80001400002db3648ed960000100000f204d0a4af80002c0000008134044b20000f0000025c74c759b0000040000106042cd82400001000002147471d54,0x80002c0000008134175e60000b000000204ce122d00000400004902733352c000010000060c38a739400000400001673128260400255000012ac385c2840000040000146040dfbe800001000005381015156]
private def certChunk26 : List Nat := [0x136000009b474d38570000040000147183358ac00136000009b4748e0f1000004000032e22140274000010000113074288f6,0x400000851d45c3e0000010000baa874d2d9000000400003eb1d23b8ac000010003ccac7419178,0x1000005a8390be5b000004000049e4a3a7b600000100005f904cdfca380012a00000023129ef8400001000018249c85bdd80000400004431d0ebd1400001000004bc381652b,0x1000039d47516d25000004000044c1d4258d20000580000028d8aa41a00000400001160e1fb684000830000041c2413419,0x10000113074e5d6c80000400528971d08f7f80000100020968d80a152,0x2fc0000a73224346b20000100000374745709780003c00022931d14c5440000100000518103fa19,0x800014000007c1d48b442000010000037474fc12e000014000000b363ad8c00000100000c1024e7e6c00000400001830e363bf400001000093b8604f80500020c0000107090f47fc00001000059ad281b453,0x3c00000971d43a170000010000005c4cee35300000400354bd1d39f238000010000005c4c98da6000004000154a1d1e61e4000010000005c4c69de9,0x400001670e39d0a20000f0000025c7429547,0x100001a1c74bbd010000400000081130ff6480000200000bb8741cac4,0x800886000000a363f240e0003d00000018b08b7a700002000009511309e37c00001000004b8101066d,0x200000016132bba6c00001000015b87496866800016000000a36168404000010000037474500ac00000400003d20e10d4d0000010000113074312e0,0x10000044c3923058000020000001613470e0800001000008b024f7a240000040000530132211f000020000002044c047a3,0x8000040000016184275140000100000c10249b7b70000040000116040f80600003d000005bcb02616a,0x200020000003584d021f9000004000003f184032ba000010000037474dcb7000000400007d43b28a5c2000010000354c74038ba,0x1000211004d2440100000400001160e308f3400008000000584c9c00400002000000161325785c000b800000b844c959ef000040000a9a1131c4afc00008000000584c292b7,0x50000037874f03700000200000b811328f5d400008000108844c44283,0x10000005c4d0ddb88000200000b811320d9bc000a70000053c2472ca7,0x20000800002e044d0428b000004000011604400bd0000010000005c4ce691e8002e000002e11331cb44000010000005c4ca4a7e8002e000002e1131c94440000100005c004c5461300056800002b5091380ee000b800000b844c2bbb1,0x8000000584d0349d8000140000086361f56280000100001ffc740720b]
private def certChunk27 : List Nat := [0x400001d811343241800001000000fc60faa6a000004000027f182d74ea0000100000374748ef39,0x1780004dd9274346fe0000580000028d88a59180000400001061810d2a0000010000027c6016e8b,0x10000041811138bb80000400000161835348000001000010004cc9479,0x4000011604238c34000010000005c4c17fc2,0x10000005c4cd75c400000400000171335b0be0001900000058d8ad07d00022c0000598131fe3b40000100000374747033b8002540000951131bca5c000010000093cd85a43e,0x1000008b024b56a08000040000016182c6c3000005000024bcd88aa3b00000400001160e114d78001120000a2b4240d492,0x1000009fc6101056000004000028d3128b7b800008000000584c728d5000004000037e0e1763aa0098d00004c6c741c8f7,0x10000051811117670000040000edf1828e9fc00020000001044c813f980000400000161819e6dc00001000000fc606142e000080000004113147864000010000c7b88840d87,0x40000107134996ae000010000354c750e1880000200000016133926be0001980000008d88da0f8000140000f5b1d1b3ee000001000009fc60597be00000400000cf180fe65200001000003787420b08,0x8000000584cdd7a800075c00003af0e22f6f800010000002044c68049,0x8000000584cfb2b9,0x10002675074a90bb000004000016604255320000010000037474855ef000014000000b361747c4000050000002cd85b63a00000400000dd1d1699bc00001000004b84c56a4000000400000dd1d136cc40001900002fad3c3608800000400003d20e06598000008000000584c0fb47,0x400001830e1b9f50000010000063c605f0eb8000040000016180b65e8000010000005c4c25c15,0x1000014f860dd68b0000040003380132f21b000001000009fc6079ddd000004000027f181be10c0011200000894245289c,0x10000017044d11bc40002e000002e1133b3c9800001000009fc60aa9cf00004000005c1132912b000008000000584c779bc,0x400001130e44536000001000000fc60b47fb8000040000016182274dc000b800000b844c7901a,0x56800002b509497cd80000100000418111aa500000040000790133ef4d20000580000028d8cf79d000254000012b09323120000010000005c4c7883400000400024ee181cc3b6000100002a6844c2496c000004000047a0e038650000010000005c4c04b01,0x1000011e83926f46800020000af6113446cc200010000017044ce032a00000400000171330a5840000500003d6c74b16db00000400000171325459c0000100000a744c867c900029c000014f0905db60000830000041c380821d,0x80000ec044d166440000040000790133abbf800001000011307485002800886000000a360e8ec0000050000002cd829b79,0x20000100000058611576e0000800000081133d69440000100000f4838e106880000400000161831e73c0000100001e404c9dd1e]
private def certChunk28 : List Nat := [0x800002ee1d467f6c00008000000584cdf556000004000158e1836bda00015a00000ad424cfa9c,0x200020000002044cd80b800000400000171315ffa800001000055287422d5a,0x20000580000028d91b70c800080000008113438b9c00001000004b84cf2da00000040000d7e182ee3f0000010000005c4c25a8b,0x400000dd1d418bc2000010000005861049670000040000017133f5420000830000041c38a9d0200000400003d20e218f8a0008b00000048b006738,0x200000016134129ca000010000037874eda49000004000003f182009f800001000004bc38329c4000254001a43b090b9df000001000005f8101bd59,0x254000161f092712ce0000100000058609091b002634000131b1d17f6ec0000100000374741d289,0x800000041132a34d400008000000584c6c1bf0000040003380131a3ec40000100000518105441f000004000014e0e13cc3a0000100000058604c990,0x1000068dcd8edbd000000400000dd1d38c63800005000009d0743ab16,0x1700002bd913484028000010000376d64fac4b000004000012e1327d8460000f0000025c744870c0000040000107130e6a80015340000a9a44c0c4d5,0x800016000000a360d5f900000f0000025c742069d,0x830000041c38f2c74000004000040f2c27d6c00000100001b28746d47a,0x4000012f0946e2f4000010000391074682d3,0x100001a1cd8f7a8b000004002845c133db62200005000003c8d86727c00000400000dd1d072dac000010000021d0006bb1,0x400086130e27d1680000100001130748cc3b000004002fd8e18113dac00001000005383801756,0x2000ec000000084cde21c80030400000062c146968000010000015d00136c3,0x800016000000a36337de800001000004581061f0b,0x10000060c392754380003c00000971d3edd7a0001980000008d8c00ce80002c000000813227eda0000580000028d83df730002380000196450b15b800001000185784c13048,0x20000b000000204d190008000040002ac71d2e25b60000b000000204c6e6ab000004000479e1818491c0000100001130743d15000007c000008e220b9ca200001000003747412f0c,0x4000007b3643579c000010000060c38a1477,0x80337de51d3e03f200001000007604cbb65380000400001d813244e0c00001000041ac880f1f5]
private def certChunk29 : List Nat := [0x20000100000374748c50280000400004431d0b2a0600005000001f0740de1b,0x4000012e0446e838000010000257860d96ed00006c00000a32c30892000001000012409c7bdaa0000040000033361d56180000f0000025c746287700003c00000971d147fa800001000004b8100d38d,0x400000851d341c24000010000021474aa901,0x40004258131dbab80000100001ca8884e6d5,0x1b00000608b04de29,0x4000012e043a271a0012e8000097074de3990000040000017132b1028000010000053838a17f3,0x1000004bc3911d7900029c000014f09318c0000001000004b8107759c,0x80027a000013c1d3fa6720000f0000025c74e0c5280000400000dd1d3634720000100000378746941d,0x1000005f86075358,0x10000005c4d0b75680000400000dd1d2bad6400001000005982473bf500000400000171315150400001000005381032db1,0x800016000000a361d3b74000830000041c380741c,0x200029000000391510ee100000400000dd1d2c4954000010001f1dc603a371,0x20000100000a604d0dc7580002c0000008130790d20000100000f204c11917,0x20001980000008d9274f180000400000dd1d3e50ee000010002d1104c50755800066000000236126026000010000354c7447bd380000400000f4130902a000001000121107419fb3,0x8001ac000000213488b80000130000198d511473d0000040000146041a862800001000003747429170,0x20000b71514aca4780006600000023613024800001000000ccd844540000004000014f13083aec0000200000bb874119be,0x80000400000dd1d3ca37600001000003747460450,0x200000714c4e9577000014000000b3633b3f80000f0000025c746f1ca,0x10005ff2874a059900000400001660425b8ec000530000029c4c45f3a,0x80000400000dd1d40bc300000200005d4874d8dcd0000040000017131e0d080000100001130741e1a3]
private def certChunk30 : List Nat := [0x2fb0001064c8915875000004000c6021d329a920012a000012a44cb45bd00000400001830e1dde7c000010000005c4c2059700000400000171305715800001000109604c055f8,0x40017fca1d388f7c00136000009b474cd4e500000400001062c16ca580000100000f48384678680000400000de2c0fe97c002710000138cd82fb3c,0x200001000c479c7500c2f0000040001a802739a5660000f0000025c74c6b9b00000800002ee1d154f4c00001000009d44c23123,0x20000100000374749942380002c000000813184dc600005000001f0743041e80000400000dd1d01e60c0000b000003d04c023b9,0x1000061b8885c7ab0002540064e8f090b8fba0001900000058d81788f,0x100000538610fbfc800004000018a362be83800095000012a44c8464000002c000237f221a45880008300004dcc24654ce00000400000851d15429c0000100001130741f7fc,0x4000053e183e092c00001000004bc24ab02c000004000072a22188d520001b00000368b022eeb,0x10000059810d9ba5,0x800016000000a3648b2300000f0000025c7511246000014000000b3628d82200001000007604c82c08,0x1000004f4c4cbed7,0x1000005f810fb78f80002c0000008131bcaf8000050000223c745b05a,0x400001160e3c96c4000010000045c60bdddb00000400d8b67182f04520002900000039148a74e00003c00000971d177af00000f0000025c7426421000014000088f1d096c3c0000100003910740691f,0x80000400001d8134593e20006f00000010ed05c7c00000400060a72c2810a000001000009d02496f8e00006c000007a2c1a5c1000001000005181020efe,0x50000002cd8edccf000004000014e04257e0c0000100000518103ab5a,0x100003b18b1268eb0000040000033364632b400002000026e874c360100002c0000f63592718b00000b000066744c5b165,0x530000029c4d20715002634000131b1d23128000001000004b84c88223,0x100001ec8750f13c80003c00000971d25863c000010000051c888ce11000004000044c1d181256000010000037474574f0000004000018e04055218000010001cd504c0455a,0x4000047a0e3ca7c800001000005a8389714400000400003af2c070088000050000002cd8159f4,0x400000dd1d30119c00001000000ccd89fa87000004000115c272215080000100003b18b07c19d,0x4000016609215eec00002000026e8743e280]
private def certChunk31 : List Nat := [0x40002b7c133738ec000010000005c4cd6ab700002c0004c6722288c66000050000223c749e2b58000b80110fd913173b7a00422000042244c5ce14,0x15340000a9a44cc223d80000400016631d2e90e40000b000001704c33381,0x17000001821344c93800001000003747505d68000004000016a0e400b0400001000012409cdb8310000040000d7e1830f5c000001000077504cb4dc080000400005c313244c500005c000042244c6ddc7000004000011604170e580000200000bb87448109000004000014e040ceef000002000026e874324eb,0x100001ec8742745b,0x4000014f1336e5b6000010000005860c55670000040000400132418ec000010000123c602e781,0x100047ffcb0ff172000004000014e043f25c400001000024c84ce027e,0x400001130e42d5740000100000cb888aec5980008000000811320f2340000100000c704c48ccb,0x29c00018cb0938a8440000b0008a2ac88ca6bc00006c00000a32c246ea80000100000cb8887a2d4000080000004113169a5400008000000584c4b1c4,0x8000000584d1e99d000004000022c0922d78c000010000113074088ff,0x17002022d113410a500000100000538105a5028000040000106180ff58800001000358c04c0bfdf0000200000b811301da840000100000458100765a,0x200015341133d42e000001000004bc24d9376000020000001613328abc0000100001a1cd8aec0500004000116e1132563f80000100005c004c571140002e000002e11302da18000010000059c380737f,0x80004000005c11349680a000010000037474e8d718002e000002e11323c1e00000200000714c464eb3,0x40000166093dcdcc00001000166004cb88bb000004000d630132af214000010000005c4c86e1b80004000005c1131fd5fc00001000009d0246be6400000400000171311c21a0000800054d044c42e9f8002e000002e1130a9f740015a00000ad4241d5a5,0x1000004bc38c22be00029c0000224092e6174001d700000ebc38a1b69000004000014e0414f1d8000050000002cd8248fa800016000000a3608f556000010000005860002ae,0x10002855c4c90bd1000568000335d090e5ea6000010000005860327df,0x80003c00000971d37235c00001000014c04c55b340000800000041130f83c000008000000584c09376,0x100000598252509f00000400006ee1841e8b800001000000fc60fb70c800016000000a362a2cb80000100000f981099811,0x8e00000659150871a00000400000851d2e7cf80000800004a844c16869,0x15a00000ad42473fbd,0x10000037474e84a90000040000017133109cc00001000000ccd8bc6bf]
private def certChunk32 : List Nat := [0x10000005c4d1b29700000400000171346a618000010000113074f188e00044800002250924e648000010000005c4c6372400000400000851d0872aa0001980000008d8162e4,0x10000005c4cee0ca00000400000171338463400001000009fc6029486,0x4000022c093ed6b40015a00000ad424dff7000000400000dd1d28352400001000000fc60742db0000200002cc113144cf800001000003747418356,0x80000400000dd1d43bcfc00001002cfbbc60f85ef00000401a3dcf1832ce9000010000004044c0989d,0x200020000002044c1aacf,0xf0000025c7457ffa,0xf0000025c750e8b0000004000014e183fe03c000a70000632c2455059,0x20000580000028d911412000004000027f1843c2b8000010000060c38cd3f8000080000004113303b50000ce000019c44cb76e780003c00000971d27822800001000009fc60740a78000040006fc03b07f22c00001000005f810194fa,0x800002e044ce410780000400002fd310c20b80000100005c004c103df,0x8000000584d07c3f0002e000054d1134069c800001000004bc24ecd170004480000225091557260000580000028d832f260000040001700130856ac00001000014c04c1583380000400000dd1d04c40000002000026e874119bc,0x2000b800000b844cb3204000004000012e13167268000010000005c4c0cfbe,0x2000b800000b844d10df78002e000002e1133953ee000b800000b844c7a89700000400002740917a208000010000005c4c4e2f7000004000012f09103cb400001000060fc600bb92,0x400001830e471fb000136000009b4751563a0000040000c50133d7988000010000027c60da24500000400000dd1d3111b8000a70000632c24c1b94000014000000b36302f140000100001130742d6ca,0x20000100000058610464c0000200000101131bdf360000f0000025c74674fe,0x10000060c392016700000400001130e3d0734000010006a77c2451fba,0x4000014e041dc7de00001000000586008447,0x20000f0000025c7525bc1000004000095e183af6d400010000004044c98832000004000079013210d9c000010000053c4c25c21,0x400007cf2c3fca5000010000004044c88ea0,0x200000bb874e6d4900000400003d20e07502400001000006381012624,0x40000b8513427c9a000010000005860d767d]
private def certChunk33 : List Nat := [0x1000009fc607fbe4,0x4000044c1d49202600005000001f07472ed380002c0000008131c66140000100104348744154a,0x400000dd1d4097500000100000374740541c,0x4000049027448e0e0000f0000025c74ae34f,0x3c00000971d3e3d180004700000b9888bb301000004000014e18207610000010000036d786d9ee,0x40000106043a17800000200000bb874856f10004480010fdd091f2b4600001000003747471be1,0x14000000b361d9638000010000044c385354d00002c0000308130d97520000580000028d81a0e400003c00000971d04129e0002580000128c4087a0,0x100000c10251c52200000400000171336320c0000200000bb874bbe97000004000003336225e920012a000012a44c64b9c0000040007f3f2c082be4000c700000c74c4209cc,0x400000dd1d4a1af800001000012409cab35900003c00022931d1b485c00001000010644c51fdf,0x100001130749ebbe80044a00002241d1a4d1600001000003747434d5b,0x100468fa04cf446800000400000dd1d2fd2240000100182838740c273,0x400001160e4767da0002e000006084d0bbf3000014000000b3628774a00005000001f07486f7b000004000027409212c220000200000418c44c84f,0x4000014e18379a5e00422000042244cbae2f000014000000b361c18200000500001bf07441682,0x95400004ab0e44a5e6000050000223c74eb06600047c00018ab2223ca40000050000002cd866ef4,0x10000037475125f900002c000005c1340cd3a0000580000028d8de7e4002634000131b1d2d99d20000100000458c43906800000400000dd1d0ddc780000100000f483832390,0x4000037e0e38edae0000100000374744019e000004000022c090a9f90000010000053c4c07a9e,0x400000dd1d25ebb80000100000458105fe2600000400000873109e24c00001000025c09c0a738,0x1000022b474fb44b0000040023f3c1d2cca9400001000004b84c1311e,0x10c000029813459e7e000010000354c74ed1f5800014000007c1d2eba00000010000005c4cb2de680000400000dd1d296fbc00010000035049c8d05a800016000000a361c59400000100000628240f8e5,0x1000008b024d10080000040000017132797340000100001130746a51700022c0000459130d7b340000100006ca92817021]
private def certChunk34 : List Nat := [0x1000002147510b160000040000490273543c800001000010644ccf6a80000040000116041de36e0000580000028d80daa2,0x14000000b36496f940000200000bb8744caf800000800009ba1d1247f8000010009fe344c2d593,0x14000000b3648a58200001000009d07410eff,0x80000400039a6364627ca0000100000a604d188c6000004000014e0e2944be000010000110c749aea200044800028ad091f96300000b000015a04c3d03580000400006871d0c14880000b00008dfc8828045,0x1000fcce888ce6e3000004000008731218f980000100001218747571f00022c0000117131ca10800001000011307403594,0x1000009d0245cb8e,0x40001a8027469f80000830000041c2414ffc,0x200001000008344d16bd0000254000012b0940e8a400001000008b0245d40d,0x4001854d1d46359400002000026e874e538e000004000012f092f313e00001000003d04cb1bc8,0xa70000632c24da53f00000400001062c2f10d800001000014f860549f3,0x1000004b81111931000004002c4e72240ec84000010000051810d51a7000004000044c1327a39000035000017d888692ef00000400017e4130fd9b00000500000978b039489,0x17e0000e2d425281a200000400000972c2ff020003110000188c4cbdf5c8002cc00002cd312bae520002b0000006900acaf70000940001487221803f60000100000210745b534,0x19000000cc4c3c835,0xfa000007d514c6818,0x200005000010bc4cfa52f000004000044c132965340000100000538606618b,0x400037c6223f0b6400019000000cc4c80de2,0x1000001bc4cb72c18000d400000084f2c8578000010000045838a26dc005b540002dab45132ab800001000025c09c4a8300000040000146040ebdf40000100000c513c17a7a,0x20002900000008c4d8bf70000040000ae22226eeb000255000012ac744fbea,0x40000490274268020008b00000008c4e37a5,0x1000011304d17ec0000004000047a0e22f9400000100000458102e434]
private def certChunk35 : List Nat := [0x1000003744d0c5f500000400000dd1339297400019000001944c637ec,0x400000dd1343973c00001000005f810dd5a280ab7a00001741d2879b40000100000c102479db7,0x10001587c24c348e00001400001f5132f8d6c00001000025c09c6ddf6,0x1000891187518a3200000400031ee22417dd400005000007d44c9a87380012600000921d23b0600000b000000b4747e0cc000004000056f2c1a63540000100000638104715f,0x1000070304ccae6f000004000002d1d206f48000ad0004290c384305c80000400014762c0b4b8000001000000b47426bde,0x640000598133ae50800019000001944c703a00000040000304090a3dc0000ad00009ccc380e9ab,0x400001660947842800001000011304cc0c700000640000065131c71e400019000001944c6ed8f,0x5000021744cff97a0000140000033133718cc00005000000cc4ca896400000400000972c26a220000050000007cb011ce8,0x20000b000000187525d26000014000085d1329aa180009d0000225c88a3ac50000040000b3745149fac000010000051810354f7,0x11200000894246b306,0x1000006e44d0d74b000004000832b2240bd200000100001a184cb6a1280002e00000161d2a1d0c0000100000c704c7e0a100002c00009332215cf6c00005000000cc4c1ae6c,0x20000100000798b0f46c98000a40000002313aa0480011f000062ac88072b6,0x40010960273cad6800001000006e44cf232f8005d200000183b341ca8000830000041c381f39a,0x4000016a0e48a60400005000000cc4d033f400002c00006472235914000001000008b024d4d87800004000005e4a34114c00001000006e44ca6b1600091c000048f4f25b78800001000006e44c86918,0x40006c9913354734000350000123c88d0811,0x12400000931d49a8d4000a30000051cc51800300053c000029f13296c02000010000044cc42564f000004000002d1d08a21800001000006e44c14e64,0x4000015a1d474f80000010000baa8751a7f680000400000161841a0320000100007bbcc503e7b00000400030d4133894e80000b000000b4748fc32802dc200000063b209d6000005000004004c67b3f,0x20000100000058610aa400000040000790134138760006f00000008745e01500020c00001070e0b3db800005000010bc4c0f3fb,0x800001c5314252c80000100001a184c54ed3,0x14000001f2c27baa40002000003b044c6a2270000040000530130e9c3c00019000001944c0b576]
private def certChunk36 : List Nat := [0x4000031c1349071000005000004004d0263000000400abc903b3ba316000010000005860cf17e00006400000651330662c00019000001944cae34a00000400000dd131d4dc8002cc00002cc44c62c1d0000640000065131456a800001000004583828f8e,0x100000df838bcc3d000004000037e0e2c4a48001d700000ebc388c55b0000dc000006f5e1a090800001000011e83806bd8,0x80010c00000024049a7a800020000002044d234e9000004000044c131c3bf400001000006282415fac,0x20c00001070922334c00001000000fc605ea7b8000040000016180c125400001000010004c1e04c,0x500002b744cdba28000004000018e0418e8760001080000040ec451d4,0x2c000002d1d47dc9000001000000fc60d9233000014000003313214ebc00005000068b44c6ea01,0x5000000cc4c997cb8000040000016181f9e4800001000008b02446ee180000400007272c0688a800001000000b4740817a,0x40000a3c1343704c00005000000cc4c63d7100007c000004a22114e740000100003c544c03de1,0x5000000cc4c45e2b,0x140000033134814f00004300000434c517cd80000040000146043c38bc00001000005f810c6dfa000004000009f1831840000001000008b024a7e4a0000140000100131aeb2800001000006e44c6b447,0x10001503074fbdef000004000044c133849240014f00000a7c4cde3bb00075c00003af0e2294720000b800000587448a07000004000018e04107dde0000b800000587439dc9,0x8000040000016184556aa0000100000058608c2a6000004005109c1d21c71800005000000cc4c7226400000400001b9131761f000005000004004c20edb,0x1000011304c9c1d7,0x5000000cc4c84ee8000004000007b361de3400000100004e244c2c3ba000004000018f180afc5400112000008942413e0d,0x19000000cc4d258f700000400001130e3f70c4000010000053838c7a51000064000003313278d5c00001000010004c9a14a0000040004a1f181c61e00000100001a184c3d000806b8800035c51d058b860001880000060ec0ec54,0x1000000b474ffee30000800000041133c82060000100000628d8bec88000004000006f131e0ec800005000004004c1c8dd,0x3b000001d844d057a100000400036ee1828a73400001000088dc382b8db,0xad0000056c39043f980000400000de1d403084000830005c5dc24bf94800000400001130e1c8f5800001000010004c466ee,0x200005000010bc4d164f780000400000c03b3c15a800005000003ec4ce2c2a00000800000813b2c6e2800448000022444ca411a00000400001670e0fe3480002500078308881d926,0x80002e00000161d391f6000001000da0089ce06d0]
private def certChunk37 : List Nat := [0x1000010004d1bcdc000004000012e133ce270000010003801cb0d19e280000400002541d1cde2a000010000539c4c5fe90,0x80001400000801333713c001e800000f444c5ae6c0000040000530131471080000200000104ec15272,0x1000011304cf5aaf8000ee0000076363618e000001000005f860496e1,0x448000022509103e1a00001000015bcb0117a2,0x50000007cb10dceb00025401b8d0f223cc01000019000001004c28c60,0x1000011304d0cc0500001400001001317d6b800020000002044c5b1e6000080000008113136998000010000062824234a4,0x4000018e043fd1020000b0000001874cc78f00000400000dd13329d6800001000010004c80f4a0000640000b8713092aac00020000002044c05762,0x1000000fc60dfdf1000064000006513342aea00001000000586003679,0x80096c003f0255940632e0002580000128c42a65a,0x200002000006d874d3f19000004000047a0e31c57400005000007d44cc3142000004000014e0e1465d400001000003744c49740,0x1000003744d26889000004000047a0e43d57c000010000563860bb2488000040000016182a85560001000000018eca083400013c000009f310aac6000001000003744c0137d,0x75c00003af0e30761800001000027144c95af080000400001471821a1e60000100001c9cb02c74d,0x80006200000083b42ab7800001000006e44d04ff380004000000063b3e0d840000100000ed4749cded,0x805a1800000021d4577f8000010000053838a1c69800080000029e1326d26c00001000006e44c9021c00000400001160e1ac41000001000073284c2e0d9,0x40001cca1346cefa0005d00000040ec83fd300000400000274a1c653400001000009d0241155c,0x400fcaef1347abb400001000060fc60ff7b880000400005c2363fa6a40000100001a18b0fabf780002c00000061d329cc600001000009d074755ea00000400000fb131024cc00001000005381023332,0x2000b300000b34c4e884a80000400008764a31b5c000001000009d024a5d05000004000012f091db0bc00005000000cc4c5f3ee00000400000fb131454280000500011ad44c0f67d,0x400000fb1336f3a0000830000041c24d344d80008000000811314c87c00001000003ec4c2e778,0x400001b9133ded12000010000005860f3a440000040000400133c660800002000007f4c4d363f000004000018e041622400003e000005d474260030000f800001751d01203600001000015bcb001451,0x4003a2401343c5e40000100000418110d35d000014000003313302ed800001000006e44c6cd3c00000400001b91315d018000010001c0404c5044e00000400003d20e0e9c3800001000004bc38061f1]
private def certChunk38 : List Nat := [0x400001660433bdc800005000000cc4c64bf500000400001b913072cc0000050000188c4c0c701,0x20000001044d223d7800df800000021d35a2f400001000001bc4caf9bd00029c00018cb092a7c580008300004dcc24771660000040000146041841fc001e800000f444c5893000001400000fb130bbbc80000100000c704c1342f,0x5000003ec4d1f4b28000140000080133c1f0400019000000cc4ce024e80000400000ba3b28a8e0000010000138c4c9f32f,0x4000040013422e9200005000002004c1b26c,0x1000001bc4caf186000004000047a0e276180000010000f4004c5c20200000400001160415416c00001000011304c33124000064000004013090af800019000000cc4c053a0,0x2000010000005861045c6000004000079013409e0e00005000002004cb7030000004000003f1813d95800001000008b02411066,0x15a0000cd742528087000004000006f13417576000010000021074f0da100000401331de1337c9be0006080000020ecda33680002c00004bb5e33d62000019000000cc4cc4695,0x806576000012e40188a6c000950000587c24014df,0x4000006f134666080000100005638607f870000004000014604190d6400001000005f81029d63,0x800000041133d20f4000950000587c2497ca2,0x200005000010bc4d1fde9000004000006f13281c40000050000007cb08cc5a00000400009702713123a000010000045c743620d,0x800224000045e403bb1440000b0000191c746e80580002e00000161d170b8e0002580000128c42de8200000400008854504035c0000100002215140bf45,0x2c00004bb5e33fec400019000000cc4ccd3148000040003e563128f2040000100008ef8b03fa56,0x100000538111e96b00002c00006472244a2020000b0000079474e593180029c0000002402b2a0e00205000001d8d87aba700000400001130e106088000010000059c383287b,0x1940000195313524e800019000000cc4ca764300001400000fb13237f080000100002f5cb07befc8000140019ae7130fdf4000001000001bc4c1c4ac,0x40000166093c11a800001000001bc4cee2f380053c000033813366036000498000024874caa3600075c00003af0e27a2ba000010000062c74911d4,0x4000044c133fdec800001000000b474b949a800004000005231266b8800019000000cc4c724ca0000040003fac1318779800001000000b47435c8d,0x8000040003fdf2c3c19220000b0000d71074e9ed50000040002bbb0e2caabc00001000039107449c388000040000116310ea24e00005000010bc4c0991e,0x40009d272c270924000050000007cb06e9f280002c00000061d1023660002580000128c416539,0x7400015875e3ea3f200001000002c8d8e1f1900044800002250920738c000050000007cb015ffd00000400000dd1303bf900000100019edcb0048d2]
private def certChunk39 : List Nat := [0x20000b80000058751dfea000004000095e183c6afc00001000012409cd2dd680000400002986314ea3400001000028e4ec34f1300056800002b509086a760000b0007041d781182e,0x1000011304d107af00014c00002cc3142580000019000001944cf130f00006400000651331cf0000001000045709c6780200000400000dd130dbb7c000830000041c3833ffd,0x400000dd134060c000001000004bc247c4d5000254000012b0912feb000001000005981039e6e,0x500000978b126d6b000004000014e0e43ae20000050000345c4c5f998,0x44800002250947c2c800019000001944ce8aad000004000014e182abfb400001000011304c900650000140000add1311c916000010000053074282e000000400000dd1308be40000050000007cb007e42,0x122cf34349d1e37b800194001ed2b5e45f0c000001000011304caa68c00000400000dd13115dc00000100000df8380e00f,0x80000400001f24a29ddc0001120000089424779af,0x10000060c3920dc180000400000de1d444e5c000010000053810da97400000400000972c0e71580017e00000bf4242402e,0x4002db4b1346d95c00001000065e44ca4efd,0x1000006e44cd49ac8000e600000024a2304b40000100014d744c51659,0x100037c604d0652a000004000014e0e3f038c000050000007cb0e91ea8000ac000001a402ae2f40000100001ca88853c8e,0x1000009d024d5dfb0000040000166041a604400001000006b4c410402,0x20001ae94c502bde000004000056f133cd55000005000000cc4c8f4d400000400001b9131c09dc000010000041d0048f13,0x14000003313438684001120000089424fe9e00000040000274093dfd6c00001000006e44cb472b000004000047a0e210d1800001000004b81057e6b00000800001fd3114f3cc000050000007cb044f03000004000044c130882640000100047718ec15c52,0x14000003313163ebc00001000006e44c28dc4,0x5000000cc4cfd0ca000004000f56e2c3eee5c000010000a23c38efd160000040000a3c13399cd40000100000a5810de406000004000026e04348360000010000041810c996c00029c000014f091088d80000100056b904c3d5e5,0x10000cad44d014a780002c00000061d3f545400001000008b024dab93800096000004a312dbfe800001000008b0246db04,0x800000041133eae8e000010000005860dff5e00020c0001373091815ec0000100000c704c21d60,0x4000006f131ffe5c00019000000cc4c6c746,0x80001400000801345252400019000000cc4cd7b9200000400003040927952400019000000cc4c54fa3000814000040b3614f68000001000009d024494fd]
private def certChunk40 : List Nat := [0x10000002d78e82750000040000106043997fe0006b800000093ccd0a58002ea00001741d30516a000010000005860b605500001400000fb132b659400001000001bc4c8d122000004000012f0e231eb800005000004004c8803c0000040000ae72c09d6bc0000100015030741dae6,0x10000045839141180009540014b270e41767e000010000005860fa67500000400005301331f8180000100000598247bf498000140000080130b6d7c00001000073284c1c239,0x1400000fb131f1c5400001000014f86014b2d,0x4000017e0444fa1000020000001044d0368d,0x400003d20e3d124800019000030804cd64750000640000033132f014a02b1280000250c4a713080000400002001329429c00001000005a83860170,0x1000009fc60d2283000004000027f182b5cde0000100001bf0741cf4b,0x1000014c04d1767a0000640000065133127660000b000000187464a7280002c00000061d11e1cc001d700000ebc380a43c,0x20000002044d0f1bc000014000001f2c428d66000010000005860f67d90000640000065132bfe6a0000b000007947446876,0x1400001f5132ef76400001000003744c8a6c20005f800002fd09189a1000001000011304c53838000004000044c1314712800001000004bc24473ce,0x2000010000045c60fd2d40000040000116042b12a400019000001944ca97a700000400001670e29751600001000000586066aff,0x4000018e043760b0000ad00017fdc386f1b2000004000000b5e11b5e80006b0000035cc41c412,0x100000cb888ac048000004000037e0e0614d0001d700000ebc380ad75,0x100001e404c29922,0x8000fa000007c1d3a1460000a70000053c24b11ea00000400000dd131cb0ec0000100000aac745fd69000004000095e1809ee7000020000002044c1039e80000400000161803aaac00001000011304c0bf8f,0x400000dd133ca4b8000010000123c60ed1aa000004000195b1326607c000ad00009ccc382d675,0x1400001001348504000095000004ac24ecbe28000800000081133af8e000001000005a83839efb,0x10000053810e984a800004000001618390390000010000123c60cb21980000400000d6182b787000001000004b84c5100a,0x400001130e481db4000ba000005d4750cae000000400001b9134025e800001000011304ccf66000053c000029f1330f66c00005000000cc4c837880005f800002fd0913a9d000001000009fc601006f,0x400001160e47b5b400001000003ec4ce345600000400003d20e38cff800001000006e44c9aa1580000400000d6181f83f0000de000006f4746899d,0x4000047a0e4420820000200000a08ecba0c00000140000100132485560000b80000058745c81700000400001b91312f048000010000060c3849bb2]
private def certChunk41 : List Nat := [0x4000014e0437417000005000000cc4cc9e4b000004000009f181154be00002000006d87402b6c,0x1000004b84c3dc2f00000400003ae3b09b7580000100000538380742b,0x4000048f183a338c00003000001cd28a87db00001400009501322165c00005000025404c57503,0x5000000cc4d03add0000140000100133d283a000010000005860b9a6800000400029cd1323254600020000002044c3e336,0x10000257861172390000040000146043dfcb40000b000000b474f11690000140000add133589f800001002168dc60d42cc0004a800004a9132bcef800311000031144c789e40000640000065131a6710000010000539c4c15162,0x448000022509465da20003e800001f0751445900000400000dd1320921c00001000000b47423493000014000001f2c00acd000019000001944c00304,0x100006efd651f1d600001400001f51338282800001000011304cbcc950000040000bd72c2b8b140000100034d39506fdf4,0x6400000651317ecc4000490002c48888336f4,0x400000dd13480a98000de000006f47519c3f00000400000dd13456c1c0000b0001d2b9785278c,0x10000baa874c79e3000004000037f2c2bcac200059800000092890481,0x20000100000210750fdc2000004000078b1341919c0000100001e291501b5800075c00003af0e12864a00001000002107448cea,0x800004000016e2c46e7b800001000003744c8aa4800095400004ab0e192a0c000050000007cb039c50,0x4000012e044127b60000100005a7cb0ebbd5000004000037e0e2463480000100001a184c8ba168000ac000001a40198bfc00001000005982448001,0x40000b3745464d4800005000000cc4cdc1cf000014000085d132755d6000ba800005d0748b1a7,0x400001b9131193f00000100027994ec1932a,0,0x5000000cc4c0331c,0x400001b91343589800001000003ec4c1abcc,0x200002f68c488dd680002c00000061d17ca0000001000003ec4c214ff,0x400007272c488f0e0000100000eb8749004080002c00001bc1d217d10000790000299c882526d00040c00052f72208167000095000004ac2415f0a]
private def certChunk42 : List Nat := [0x100017a18b09172b000004000018e041afa5c00001000004bc24667a2,0x500000c504cdcf1280000400000841d3683fe0000100000210747327a000004000031c131995700000100001a184c2ced2,0x1000004b84cd07e28001e600000f2363060880015a0000cd74246e1f0,0x14000001f2c35f2b00001b000027ad6481f0f000014000001f2c1b6cf000001000001ecd850262,0x19000000cc4d1ebdd000014000001f2c3ba36c000010000697cb0ec55d,0x80000400004904f47f0ec00005000003ec4cfb1520000040000146042b372400001000001bc4c5ac85,0x6400000331327237800001000012dcb0456fe,0x4000014e0449bca00000100000c704cfba3200000400003274039df3800001000001bc4cb534c80002e00000161d221bc8001d700000ebc380a709,0x400001130e432e9200005000012a04cf0479000004000016604301c2a000010000095074b21ac000004000006f132756fc00019000000cc4c43444,0x10000044914fe20300000400001130e16626c000050000007cb02b536,0x6d00000a393b36829400001000028f04c9fb170000040000bc61d046e5e00001000004bcd8057f8,0x4000540c1d478ed000001000011304cf91a380002c00000024f3d1e1c00001000003744cf0ea000000400001471828227800001000003744c88611,0x255000012ac39154dc000008000ce7245374bb800001000000b474afacb000004000002d1d2879480000500003171147e0040000040005ad62216be740011200000894244a7b4,0x470005091c891a42a00006400000651345d07400001000028f04cca5cd80000400005a84f23fd90000bf000011ec742750500006400000651308353400005000005304c17191,0x350000123c8927af280002c00000061d2350ec000050000007cb03869a,0x40000274094477480000100001f50ed113f100000400001160434ea5c00001000003744c728d6001244000e453450c3ad0000010000053860226fd,0x400000dd1344dcd000019000001944cd879a000004003c62c132ec3d0000010000059824b93bf00000400000dd1326beae0000b80000058749725500000400001670e18bde000001000011e8384b9fc,0x5000007d44d27e0400006400000651348ee2000001000137184d0204e0000940000ab3223ba978001d700000ebc38c871f8001ec00000024a28cf4800019000001944c4ad79000014000042f130a74de000010000021074159e0,0x1000011304cee3a300001400001f513327d3800019000001944cbe14e000004000012f0e2603f00000100001e092860745000014000014c130b4a6c000ad0000056c3811221,0x400001830e3e488c000010000041810f67b4000004000024f2c3ac6d80015a00000ad424c22ff00000405f45a72c1f61240006d00001c507404f5a]
private def certChunk43 : List Nat := [0x800004000031c1d4822ac00005000005304d1f8b100000800002fd1d44e844000010000060c38f85ba0000140000c5c453c463000001000006e44cc313900002c000002d1d1d0d8800001000003ec4c369610000040000116040b778800001000006282403938,0x800814000040b3621ffc000005000000cc4c81cce8004a800004a91307f49c0000100000538381a88a,0x400007272c46a312005dd000000192806004,0x1000001ecd9004a10000040001f7e1818c09a000db800006d87439208,0xc0001a924a48dcc000001000006e44cacc3700000400001b9131e99b000001000008b02464431,0x130000009d28b1e0100004c00000274a22cecc00001000026dc60857f6,0x4000011718402bba0043b8000009928dfd7800001400006231328122c00001000004181083b8f0000080000bda31165ea000005000000cc4c2b8a9,0x400001b9133b0bb4000830000041c38a816400000400007cf2c262ab4000050000007cb073834,0x4000012f0923f3f20003980000009286ae3b00000400005e72c10105c0000100000638100d5e3,0x19000000cc4cd376d000014000001f2c2dedfe00079800003c8d89a59800020c00003ae0e1c53ac000010000baa874570bd00001400000fb1309fdc400001000025c09c13a31,0x50000007cb0dd33d00006400000331332b27c000490000024c740291f,0xb000003cc751a6368000040000167404201bc000010000051c88d2a8a000004000f56e2c1e35480000200007215145b593,0x6400000331329f78e0000100000a413c4a3b2,0x830000041c39277b9000004000006f133d307800001000001bc4c71d9b000004000078a4515e1f80000100002215145248e000004000006f130c578a00001000011790022595,0x20000100000598d8ca107000004000006f13197d1e0000b80000058746214c,0x80000400000841d49d4400000100000cb888fe8e58000f40000016361a461000001000001bc4c4e8bb,0x4000012e044019c800001000005f8108c866000004000006f131176180000100003e386022fe3,0x1000048e49c875ce00001400000fb1314f85800001000048e49c1c2f7,0x1000514609caf139000c4400006231327070c0000100000304ec74cb98000040000016180e953400001000001bc4c1fa44,0x2b4000015b0e3b411800001000000fc60904b2000004000006f131a4d2800001000001bc4c0142f]
private def certChunk44 : List Nat := [0xb300000b34c5279de00001400001001346521e00001000008004d16a17000004000006f133e68d000001000011304cee8a8000014000001f2c11c630000010000123c602bae6,0x4000018e042e4c1400001000000fc608dbc5000004000044c131dbe7400019000000cc4c6c8db00006400000331310f41400001000004b81028189,0x20000800000008ecf3c1b000004000006f130922480000100000c704c1b1b5,0x1000011e83903c4f0000040001239273340100000100001e404c9ec90800004000138b4a273700001e800000f444c6e855,0x1000000fc60582090000800000041131129d000001000000fc600ee93,0,0x400001130e4197dc00001000005f81104c8900000400001830e34b2000000100000c704cb4e15000004000006f1323b7a000255000012ac387f004,0x1000003744cdd4fe0000040000274092f216400001000003744cb295c0000640000065131e04a60000b000006f0743612e,0xc4800062413b43ff30001120000089424a09b400002c00006471d1b0ed8000050000007cb047cae000004000009f180248c800005000007d44c00c75,0x640000040132f3412000010000005860a72eb000014000001f2c148e2800001000003744c0c81f00029c000014f0902fa4c00001000004181006564,0x40000790132aa5f40000100000df8389eb9d00000400000dd131bc92a0000100000058602644d00000400000cf1807c524000050000007cb01d8e4,0x1000003744c6f382000004000012e1312450c00001000014c04c2152e00007c00066b16303875e0000100000058600018f,0x1400001f513482924000050000007cb0e9935000004000158e1833664a0000100000058609a4ca000014000001f2c10881400019000001004c23353,0x50000345c4cf07e1000004000044c13306b6c00001000014c04cc145c00000400005ae0e1ee02600001000003586074733,0x100000c1024e00a2,0x20c00001070e2e44080003b000009209cacef300001400001f5132228b0002cc00002cc44c1118f,0x1000005a838bf33880002c00001e51d267c300000100000538388a67d,0x4000044c132dcc180000b000667188894bc5,0x4000012e1330fbc800001000006e44cb280e800004000012f361907b800001000082a88819fba,0x20000100033da8d91a4eb0000040021ccc1d2ddee4000010000033c60990c3000254000012b0923eea40000100000bf4c416693]
private def certChunk45 : List Nat := [0x4000014e0e2e862000001000073284cb13cc0000040001b262c180c30000010000053860505f600000400007a7360f952a0000100000058601bb4f,0x2c000002d1d43d5d000001000006e44c99725000004000009f1826452c0000100019198d8746c8,0x2c000237f2249932a000398000000928ffb36000004000016609315ee6000010000005860a571580002200000083b287d8400001000003ec4c9bc398007a000007a113238e66000010000bff074839460000140000033131b4b7c000010001d8004c49a77000004000014e04125c6a0006f000000087433645,0x10000059824746f6,0x4001199e1811ff9000001000005982417246]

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
    ∀ p : Nat, 700000000000000000 < p → p ≤ 1000000000000000000 → p % 278460 = 1 →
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
  have hLOW : LOW = 700000000000000000 := rfl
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

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1_H2_R1.H3 :=
  main_proof
