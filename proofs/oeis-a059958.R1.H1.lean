import OMAReductions.R_oeis_a059958_R1

-- Step oeis-a059958.R1.H1: hypothesis H1 of reduction oeis-a059958.R1
-- Credit: @vincent-sjh
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 7 → a n = base n - 1

namespace WilsonSmall

open OMA.S_oeis_a059958

private theorem consecutive_count (m : ℕ) :
    (m * (m + 1)).primeFactors.card =
      m.primeFactors.card + (m + 1).primeFactors.card := by
  have hcoprime : m.Coprime (m + 1) := Nat.coprime_self_add_right.mpr (by simp)
  rw [hcoprime.primeFactors_mul, Finset.card_union_of_disjoint hcoprime.disjoint_primeFactors]

/-- An exact count at the first candidate meeting the threshold gives both minima. -/
theorem case_of_min {n m : ℕ} (hm : 1 ≤ m)
    (hexact : m.primeFactors.card + (m + 1).primeFactors.card = n)
    (hbelow : ∀ k : Fin m, 1 ≤ (k : ℕ) →
      (k : ℕ).primeFactors.card + ((k : ℕ) + 1).primeFactors.card < n) :
    a n = base n - 1 := by
  have minimal (k : ℕ) (hk : 1 ≤ k)
      (hcount : n ≤ k.primeFactors.card + (k + 1).primeFactors.card) : m ≤ k := by
    by_contra! hlt
    exact (not_lt_of_ge hcount) (hbelow ⟨k, hlt⟩ hk)
  have hmA : m ∈ {k : ℕ | 1 ≤ k ∧ n ≤ (k * (k + 1)).primeFactors.card} := by
    exact ⟨hm, ((consecutive_count m).trans hexact).ge⟩
  have ha : a n = m := by
    apply le_antisymm (Nat.sInf_le hmA)
    have haMem : 1 ≤ a n ∧ n ≤ (a n * (a n + 1)).primeFactors.card :=
      Nat.sInf_mem ⟨m, hmA⟩
    exact minimal (a n) haMem.1 (by simpa only [consecutive_count] using haMem.2)
  have hmB : m + 1 ∈ {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n} := by
    change 2 ≤ m + 1 ∧ (m + 1).primeFactors.card + (m + 1 - 1).primeFactors.card = n
    rw [Nat.add_sub_cancel]
    exact ⟨by omega, by simpa only [Nat.add_comm] using hexact⟩
  have hb : base n = m + 1 := by
    apply Nat.le_antisymm (show base n ≤ m + 1 from Nat.sInf_le hmB)
    have hbMem : 2 ≤ base n ∧ (base n).primeFactors.card + (base n - 1).primeFactors.card = n :=
      Nat.sInf_mem ⟨m + 1, hmB⟩
    have hprev : base n - 1 + 1 = base n := Nat.sub_add_cancel (by omega)
    have hcount : (base n - 1).primeFactors.card + (base n - 1 + 1).primeFactors.card = n := by
      rw [hprev, Nat.add_comm]
      exact hbMem.2
    have hmin := minimal (base n - 1) (by omega) hcount.ge
    exact hprev ▸ Nat.add_le_add_right hmin 1
  rw [ha, hb, Nat.add_sub_cancel]

end WilsonSmall

set_option maxRecDepth 70000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact WilsonSmall.case_of_min (m := 1) (by decide) (by decide +kernel) (by decide +kernel)
  · exact WilsonSmall.case_of_min (m := 2) (by decide) (by decide +kernel) (by decide +kernel)
  · exact WilsonSmall.case_of_min (m := 5) (by decide) (by decide +kernel) (by decide +kernel)
  · exact WilsonSmall.case_of_min (m := 14) (by decide) (by decide +kernel) (by decide +kernel)
  · exact WilsonSmall.case_of_min (m := 65) (by decide) (by decide +kernel) (by decide +kernel)
  · exact WilsonSmall.case_of_min (m := 209) (by decide) (by decide +kernel) (by decide +kernel)
  · exact WilsonSmall.case_of_min (m := 714) (by decide) (by decide +kernel) (by decide +kernel)
