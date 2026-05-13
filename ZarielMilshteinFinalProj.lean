import Mathlib

--This is my  final Project! The theorem I'll be proving is the irrationality of root 2.
--As the code progresses I'll have notes to explain what I'm doing as I'm going along!

lemma odd_sq_odd (n : ℤ) :
    Odd n → Odd (n^2) := by
    intro h
    rcases h with ⟨k, hk⟩ --gives us the definition of Odd!
    rw [hk] --replaces n with 2k + 1 (def of odd)
    use 2*k ^2 + 2*k -- means we prove n squared = 2(2k^2 + 2k)+ 1
    ring

lemma even_of_even_sq (n : ℤ) :
    2 ∣ n^2 → 2 ∣ n := by
  intro h --assert our hypothesis of h : 2|n^2
  by_contra hodd --assume n isn't even so we see that is impossible
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq_zero_or_one n -- integers are now even or odd
  have hmod1 : n % 2 = 1 := by --define n to be odd
    rcases hmod with h0 | h1 -- Splits the cases into n % 2 = 0 or 1
    · exfalso --Prove False:
      apply hodd --Prove 2|n
      exact Int.dvd_of_emod_eq_zero h0 --n%2 = 0, 2|n
    · exact h1 --n%2 = 1
  have hodd' : Odd n := by --Odd(n)
    rw [Int.odd_iff] --Rewrite def of odd
    exact hmod1 --we already proved this before
  rcases hodd' with ⟨k, hk⟩ -- n = 2k + 1
  rcases h with ⟨m, hm⟩ --n^2 = 2m
  rw [hk] at hm --Sub in 2k+1 into n^2 = 2m so that (2k+1)^2 = 2m
  have hexpand : 4 * k^2 + 4 * k + 1 = 2 * m := by ring_nf at hm ⊢; linarith -- expands into 4k^2 + 4k + 1 so that it equals 2m PS. We can't just use ring here!
  have hone : 1 = 2 * (m - 2 * k^2 - 2 * k) := by nlinarith [sq_nonneg k] --1 = 2(m-2k^2 -2k) so we have the format we need
  have htwo_dvd_one : (2 : ℤ) ∣ 1 := by --staqte 2 | 1
    exact ⟨m - 2 * k^2 - 2 * k, hone⟩ -- t= m - 2k^2 - 2k, to prove 2 | 1, a witnes t, 1 = 2t so t = m-2k^2 - 2k, but hone proved that so 2|1
  norm_num at htwo_dvd_one  -- shows that 1 isn't divisible by 2!

theorem sqrt2_irrational :
    ¬ ∃ a b : ℤ, b ≠ 0 ∧ Int.gcd a b = 1 ∧ a^2 = 2 * b^2 := by
  intro h
  rcases h with ⟨a, b, hb_ne, hcoprime, heq⟩
  --Step 1: rewrite equation in divisibility form so that we see a^2 is divisble by 2
  have h1 : 2 ∣ a^2 := by
    use b^2
  --Step 2: apply the lemma we made before to get 2 ∣ a
  have ha : 2 ∣ a := by
    exact even_of_even_sq a h1 --so now we see that 2 | a^2 = 2 | a so a is even woop woop
  --Step 3: unpack divisibility of a
  rcases ha with ⟨k₁, hk₁⟩ -- we want to turn 2 | q into a = 2k1
  have ha_eq : a = 2 * k₁ := hk₁
  --Step 4: substitute into original equation, we go step by step to get (2k1)^2= 4k1^2 so now we
  --only have our original equation in terms of k1
  have sub1 : a^2 = (2 * k₁)^2 := by
    rw [ha_eq] --so a^2 = 2k1^2
  have sub2 : (2 * k₁)^2 = 4 * k₁^2 := by
    ring --2k1^2 = 4k1^2
  have sub3 : a^2 = 4 * k₁^2 := by
    rw [sub1, sub2] --ergo a^2 = 4k1^2
  --Step 5: equate with original equation by combining sub result with our original equation
  have eq1 : 4 * k₁^2 = 2 * b^2 := by
    rw [← heq, sub3] --finally we have 4k1^2 = 2b^2                   --REVIEW
  --Step 6: simplify equality one by one
  have eq1' : k₁^2 * 4 = b^2 * 2 := by
    have h : 4 * k₁^2 = 2 * b^2 := eq1 --yes obvious
    have hL : k₁^2 * 4 = 4 * k₁^2 := by ring --Mhm
    have hR : b^2 * 2 = 2 * b^2 := by ring -- Yes this reformats b^2 to show that it is even
    rw [hL, hR, h]
  --Step 7: show 2 divides b^2
  have hb_sq : 2 ∣ b^2 := by --proving b^2 i divisible by 2
    have h_base : 4 * k₁^2 = 2 * b^2 := eq1 --renaming hbase ase 4k1^2 = 2b^2
    have h_left_side : 4 * k₁^2 = 2 * (2 * k₁^2) := by --splitting 2 times 2k1^2 so that we get an
                                                       --equation that resembles 2X = 2Y
      ring
    have h_combined : 2 * (2 * k₁^2) = 2 * b^2 := by --build 2 2k1^2  2b^2
      rw [← h_left_side] -- rewrite backwards 4k1^2 = 2(2k1^2)
      exact h_base
    have h_two_pos : (2 : ℤ) > 0 := by --show 2 is positive so that later the multiplier is nonzero
      norm_num
    have h_two_ne_zero : (2 : ℤ) ≠ 0 := by --2 is never 0
      linarith
    have h_b_eq_step : 2 * k₁^2 = b^2 := by -- we cancel out 2 so that 2k1^2 = b^2
      apply Int.eq_of_mul_eq_mul_left h_two_ne_zero --if a not 0 and ab = ac, then b = c, so lean
                                                    --cancels out 2
      exact h_combined -- so 2 2k1^2 = 2b ^2
    have h_final_relation : b^2 = 2 * k₁^2 := by --2k1^2 = b^2, so that b^2 = 2k1^2
      exact h_b_eq_step.symm --.symm takes the symmetric form of equality
    have h_is_even_b : Even (b^2) := by --Proving b^2 is even
      use k₁^2
      rw [h_final_relation] -- subs in b^2 = 2k^2
      ring
    have h_dvd_final : 2 ∣ b^2 := by -- converts even to 2 | b^2
      rcases h_is_even_b with ⟨w, hw⟩ -- Even(b^2), b^2 = 2w
      use w -- 2 | b^2 = b^2 = 2w
      rw [hw]
      ring
    exact h_dvd_final --thus proving 2 | b^2
  --Step 8: apply lemma again
  have hb : 2 ∣ b := by
    exact even_of_even_sq b hb_sq -- so we can see using our lemma from before that 2 | b^2 = 2| b
  --Step 9: unpack divisibility of b
  rcases hb with ⟨k₂, hk₂⟩
  have hb_eq : b = 2 * k₂ := hk₂ -- we want this written explicitly so that we can use it...
 --Step 10: Rebuild 2 ∣ a and 2 ∣ b to ℕ so we can use Nat.dvd_gcd
  have ha : 2 ∣ a := by --prove 2 divides a
    rw [ha_eq] --replaces a with 2k1 in the GOAL
    use k₁
  have hb : 2 ∣ b := by -- basically doing the same thing here
    rw [hb_eq]
    use k₂
  --Step 11: Assume coprime condition, prepares for Int.dvd_gcd ha hb, if 2 divides a and b then it divides gcd(a,b)
  have hg : Int.gcd a b = 1 := hcoprime --our premise
  have h_gcd_even : 2 ∣ Int.gcd a b := by
    exact Int.dvd_gcd ha hb --2 Divides their gcd, foreshadowing the contradiction
  --Step 12: final contradiction step
  --We prove that 2 dividing 1 is impossible by converting types and using inequalities.
  have h_two_dvd_one_nat : (2 : ℕ) ∣ 1 := by --Prove 2 divides 1 in natural numbers
    rw [← hg] -- replaces 1 with gcd(a,b) in goal
    exact h_gcd_even
  have h_dvd_int : (2 : ℤ) ∣ (1 : ℤ) := by
    exact Int.ofNat_dvd.mpr h_two_dvd_one_nat --Converts 2 : N mod 1 into (2:Z)∣(1:Z)
  have h_impossible : False := by --Final stretch prove the contradiction
    have h_one_pos : (0 : ℤ) < 1 := by norm_num -- prove 0<1
    have h_le : (2 : ℤ) ≤ (1 : ℤ) := by apply Int.le_of_dvd h_one_pos h_dvd_int --theorem says if a | b and b > 0, then a <equal to b
    have h_not_le : ¬ ((2 : ℤ) ≤ 1) := by norm_num --prove that its false
    exact h_not_le h_le -- h_le is 2 < 1, NOT_  le is that statement false, getting False.
  exact h_impossible --Proves root 2 is not rational Yay!
