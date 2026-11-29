import OMAStatements.S_oeis_a270643

-- Problem: A270643: The sequence a of 1's and 2's starting with (1,2,2,1) such that a(n) is the length of the (n+3)rd run of a.
-- Upstream: formal-conjectures statements/oeis-a270643.lean:0 (declaration OMA.S_oeis_a270643.main)
-- Credit: @borkchop
-- Idea: the word built from 1,1,2,2 is 1 followed by the word built from 1,2,2,1, one step behind.

namespace OMA.A270643Proof

open OMA.S_oeis_a270643

theorem build_ne_nil (k : ℕ) : build [1, 2, 2, 1] k ≠ [] := by
  induction k with
  | zero => simp [build]
  | succ k ih => simp [build, ih]

theorem shift (k : ℕ) : build [1, 1, 2, 2] (k + 1) = 1 :: build [1, 2, 2, 1] k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [build, ih, build]
    simp [List.getLastD_eq_getLast?, List.getLast?_cons]
    cases hl : (build [1, 2, 2, 1] k).getLast? with
    | none => simp_all
    | some x => simp

end OMA.A270643Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a270643.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [OMA.S_oeis_a270643.a, OMA.S_oeis_a270643.A270642, OMA.A270643Proof.shift]
  simp
