import OMAStatements.S_oeis_a131262

open OMA.S_oeis_a131262
open Finset

namespace OMA.A131262

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma val_sum (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ p ∈ s, 0 ≤ padicValRat 2 (f p)) :
    0 ≤ padicValRat 2 (∑ p ∈ s, f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp]
    by_cases hz : f p + ∑ x ∈ s, f x = 0
    · simp [hz]
    exact (le_min (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))).trans
      (padicValRat.min_le_padicValRat_add hz)

lemma val_half : padicValRat 2 ((1 : ℚ) / 2) = -1 := by
  rw [one_div, padicValRat.inv]
  change -(padicValRat 2 ((2 : ℕ) : ℚ)) = -1
  rw [padicValRat.of_nat, padicValNat.self (by decide : 1 < 2)]
  norm_num

-- The von Staudt–Clausen correction has exactly one term of negative 2-adic valuation.
lemma val_bernoulli {k : ℕ} (hk : 0 < k) : padicValRat 2 (bernoulli (2 * k)) = -1 := by
  let s := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have h2 : 2 ∈ s := by
    simp [s, Nat.prime_two]
    omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ s, (1 : ℚ) / p at hz
  rw [← Finset.sum_erase_add _ _ h2] at hz
  let r : ℚ := (z : ℚ) - ∑ p ∈ s.erase 2, (1 : ℚ) / p
  have hs : 0 ≤ padicValRat 2 (∑ p ∈ s.erase 2, (1 : ℚ) / p) := by
    apply val_sum
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hprime : p.Prime := (Finset.mem_filter.mp hmem.2).2.1
    have hnd : ¬ 2 ∣ p := fun h => hmem.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
    rw [padicValRat.div one_ne_zero (by exact_mod_cast hprime.ne_zero), padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hnd, padicValRat.one]
    norm_num
  have hr : 0 ≤ padicValRat 2 r := by
    by_cases h : r = 0
    · simp [h]
    dsimp [r]
    rw [sub_eq_add_neg]
    refine (le_min ?_ ?_).trans (padicValRat.min_le_padicValRat_add (by simpa [r, sub_eq_add_neg] using h))
    · simp
    · simpa using hs
  have heq : bernoulli (2 * k) = -((1 : ℚ) / 2) + r := by
    dsimp [r]
    linarith only [hz]
  rw [heq]
  by_cases h : r = 0
  · rw [h, add_zero, padicValRat.neg, val_half]
  have hl : padicValRat 2 (-((1 : ℚ) / 2)) < padicValRat 2 r := by
    simp only [padicValRat.neg, val_half]
    omega
  have hsum : -((1 : ℚ) / 2) + r ≠ 0 := by
    intro hzero
    have : r = (1 : ℚ) / 2 := by linarith only [hzero]
    rw [this, val_half] at hr
    omega
  rw [padicValRat.add_eq_of_lt hsum (by norm_num) h hl, padicValRat.neg, val_half]

lemma val_num (q : ℚ) : (padicValInt 2 q.num : ℤ) = max 0 (padicValRat 2 q) := by
  rw [padicValRat_def]
  by_cases h : 2 ∣ q.den
  · have hnd : ¬ (2 : ℤ) ∣ q.num := by
      intro hn
      have ha : 2 ∣ q.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hn)
      exact (by decide : ¬ 2 ∣ 1) (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha h)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp
  · rw [padicValNat.eq_zero_of_not_dvd h]
    simp

lemma digitSum_double {k : ℕ} (hk : 0 < k) :
    (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  simp [Nat.digits_base_mul (by decide : 1 < 2) hk]

lemma val_tan {k : ℕ} (hk : 0 < k) :
    padicValRat 2 (tanCoeff k) = ((Nat.digits 2 k).sum : ℤ) - 1 := by
  have hB := val_bernoulli hk
  have hBn : bernoulli (2 * k) ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at hB
    omega
  have ht : ¬ 2 ∣ (2 ^ (2*k) - 1 : ℕ) := by
    have hdiv : 2 ∣ (2 : ℕ) ^ (2*k) := dvd_pow_self 2 (by omega)
    have hp : 0 < (2 : ℕ) ^ (2*k) := by positivity
    have hm := Nat.dvd_iff_mod_eq_zero.mp hdiv
    omega
  have hT : (2 : ℚ) ^ (2 * k) - 1 = ((2 ^ (2 * k) - 1 : ℕ) : ℚ) := by
    have hp : 0 < (2 : ℕ) ^ (2*k) := by positivity
    rw [Nat.cast_sub hp]
    norm_num
  have hpos : (1 : ℚ) < (2 : ℚ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have hodd : padicValRat 2 ((2 : ℚ) ^ (2*k) - 1) = 0 := by
    rw [hT, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd ht, Nat.cast_zero]
  have htwo : padicValRat 2 (2 : ℚ) = 1 := by
    change padicValRat 2 ((2 : ℕ) : ℚ) = 1
    rw [padicValRat.of_nat, padicValNat.self (by decide : 1 < 2)]
    norm_num
  unfold tanCoeff
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) (sub_ne_zero.mpr hpos.ne.symm)) hBn)
    (by exact_mod_cast Nat.factorial_ne_zero (2*k))]
  rw [padicValRat.mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num))) (sub_ne_zero.mpr hpos.ne.symm)) hBn]
  rw [padicValRat.mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    (sub_ne_zero.mpr hpos.ne.symm)]
  rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))]
  simp only [padicValRat.pow, padicValRat.neg, padicValRat.one, mul_zero, zero_add,
    htwo, mul_one, hodd, add_zero, hB, padicValRat.of_nat]
  have hf : padicValNat 2 (2*k).factorial = 2*k - (Nat.digits 2 k).sum := by
    simpa [digitSum_double hk] using sub_one_mul_padicValNat_factorial (p := 2) (2*k)
  rw [hf]
  have hle := Nat.digit_sum_le 2 (2*k)
  rw [digitSum_double hk] at hle
  omega

lemma digitSum_pos {k : ℕ} (hk : 0 < k) : 0 < (Nat.digits 2 k).sum := by
  have hnil : Nat.digits 2 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk.ne'
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hk.ne')⟩

-- Taking reduced numerators clips negative valuations to zero.
lemma valuation_eq {k : ℕ} (hk : 0 < k) :
    A130654 k = min (((Nat.digits 2 k).sum : ℤ) - 1) ((padicValNat 2 k : ℤ) + 1) := by
  have hB := val_bernoulli hk
  have hBn : bernoulli (2 * k) ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at hB
    omega
  have hT : tanCoeff k ≠ 0 := by
    unfold tanCoeff
    have hpos : (1 : ℚ) < (2 : ℚ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
    exact div_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (by norm_num))) (sub_ne_zero.mpr hpos.ne.symm)) hBn)
      (by exact_mod_cast Nat.factorial_ne_zero (2*k))
  have hd : (2 * (k : ℚ)) ≠ 0 := by positivity
  have hL : logSecCoeff k ≠ 0 := div_ne_zero hT hd
  have ht := val_tan hk
  have hl : padicValRat 2 (logSecCoeff k) =
      ((Nat.digits 2 k).sum : ℤ) - 1 - ((padicValNat 2 k : ℤ)+1) := by
    unfold logSecCoeff
    rw [padicValRat.div hT hd, ht]
    have he : (2 * (k : ℚ)) = ((2*k : ℕ) : ℚ) := by norm_num
    rw [he, padicValRat.of_nat, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hk.ne',
      padicValNat.self (by decide : 1 < 2), Nat.cast_add, Nat.cast_one, add_comm 1]
  unfold A130654
  rw [padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr hT)
    (by exact_mod_cast Rat.num_ne_zero.mpr hL), padicValRat.of_int, padicValRat.of_int,
    val_num, val_num, ht, hl]
  have := digitSum_pos hk
  omega

-- A binary numeral with a given number of ones is smallest when they occupy the low bits.
lemma lower_of_digits (l : List ℕ) (h : ∀ d ∈ l, d < 2) :
    2 ^ l.sum ≤ Nat.ofDigits 2 l + 1 := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    have hd := h d (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    have he : d = 0 ∨ d = 1 := by omega
    rcases he with rfl | rfl
    · simp only [List.sum_cons, zero_add, Nat.ofDigits_cons, zero_add] at *
      omega
    · simp only [List.sum_cons, Nat.ofDigits_cons]
      rw [add_comm 1 l.sum, pow_succ]
      omega

lemma digitSum_allOnes (n : ℕ) : (Nat.digits 2 (2 ^ n - 1)).sum = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    have he : (2 : ℕ) ^ (n+1) - 1 = 1 + 2 * (2 ^ n - 1) := by
      rw [pow_succ]
      omega
    rw [he, Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    simp [ih, add_comm]

lemma least_succ (n : ℕ) :
    IsLeast {k : ℕ | 1 ≤ k ∧ A130654 k = (n+1 : ℕ)} (2^n * (2^(n+2)-1)) := by
  have hu : 0 < (2 : ℕ) ^ (n+2) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  have hodd : ¬ 2 ∣ (2 : ℕ) ^ (n+2) - 1 := by
    have hm := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega : n+2 ≠ 0))
    omega
  have hx : 0 < (2 : ℕ)^n * (2^(n+2)-1) := by positivity
  refine ⟨⟨hx, ?_⟩, ?_⟩
  · rw [valuation_eq hx,
      Nat.digits_base_pow_mul (by decide : 1 < 2) hu,
      padicValNat.mul (pow_ne_zero _ (by decide)) hu.ne',
      padicValNat.pow, padicValNat.self (by decide : 1 < 2),
      padicValNat.eq_zero_of_not_dvd hodd]
    simp only [List.sum_append, List.sum_replicate, mul_one, add_zero,
      digitSum_allOnes]
    omega
  · intro k hk
    obtain ⟨hk, he⟩ := hk
    rw [valuation_eq hk] at he
    have hv : n ≤ padicValNat 2 k := by omega
    have hw : n+2 ≤ (Nat.digits 2 k).sum := by omega
    obtain ⟨m, rfl⟩ := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) (by omega : k ≠ 0)).mpr hv
    have hm : 0 < m := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hk
    rw [Nat.digits_base_pow_mul (by decide : 1 < 2) hm, List.sum_append, List.sum_replicate] at hw
    simp at hw
    have hh := lower_of_digits (Nat.digits 2 m) (fun d hd => Nat.digits_lt_base (by decide) hd)
    rw [Nat.ofDigits_digits] at hh
    have hp : (2 : ℕ) ^ (n+2) ≤ 2 ^ (Nat.digits 2 m).sum := Nat.pow_le_pow_right (by decide) hw
    exact Nat.mul_le_mul_left _ (by omega)

end OMA.A131262

open OMA.A131262 in
theorem OMA.solution : type_of% @OMA.S_oeis_a131262.main := by
  intro n
  cases n with
  | zero =>
    change IsLeast {k : ℕ | 1 ≤ k ∧ A130654 k = 0} 1
    refine ⟨⟨le_rfl, ?_⟩, fun k hk => hk.1⟩
    rw [valuation_eq (by decide : 0 < (1 : ℕ))]
    decide
  | succ n =>
    have he : (2 : ℕ) ^ (2 * (n+1)) - 2 ^ (n+1) / 2 = 2^n * (2^(n+2)-1) := by
      rw [show 2*(n+1) = n+(n+2) by omega, pow_add, pow_succ (2 : ℕ) n,
        Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_sub, mul_one]
    rw [he]
    exact least_succ n
