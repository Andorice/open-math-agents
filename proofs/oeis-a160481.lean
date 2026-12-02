import OMAStatements.S_oeis_a160481

open OMA.S_oeis_a160481 Finset

private theorem rowSum (n : ℕ) : a n = ∑ i ∈ range (n - 1), beta n (i + 1) := by
  simp [a, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_comm 1]

private theorem recurrence (k : ℕ) :
    a (k + 2) = 4 * ((k : ℤ) + 1) * k * a (k + 1) - (2 * k).factorial := by
  have tail : ∑ i ∈ range k, beta (k + 2) (i + 1 + 1) =
      ∑ i ∈ range k, ((2 * (k : ℤ) + 1) ^ 2 * beta (k + 1) (i + 1 + 1) -
        beta (k + 1) (i + 1)) := by
    apply sum_congr rfl
    intro i hi
    rw [beta, if_neg (by simpa using hi), if_neg (by omega)]
    push_cast
    ring
  have shift := sum_range_succ' (fun i => beta (k + 1) (i + 1)) k
  simp only [sum_range_succ, show beta (k + 1) (k + 1) = 0 by rw [beta, if_pos le_rfl],
    add_zero] at shift
  rw [rowSum, rowSum, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
    sum_range_succ', tail, sum_sub_distrib, ← mul_sum, beta, if_neg (by omega), if_pos rfl]
  simp only [Nat.mul_succ, Nat.add_sub_cancel]
  push_cast
  linear_combination - (2 * (k : ℤ) + 1) ^ 2 * shift

theorem OMA.solution : type_of% @OMA.S_oeis_a160481.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  simp [Nat.add_comm 2 k, show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [recurrence, ih, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp [Nat.factorial_succ, pow_succ]
    ring
