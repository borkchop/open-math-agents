import OMAReductions.R_OeisA234809_conjecture_R1

-- Credit: @Dolcruz
-- Write m=n-k and d=m-phi(m). Then the two required primes are n-d and 2*d+1.
-- A fixed table of 37 totient values supplies witnesses for every n from 3 to 4000.
-- Each case tries the witnesses in order of how often they apply.

namespace OMA.A234809Finite

theorem witness (n m t : ℕ) (hm : 0 < m) (hmn : m < n)
    (ht : t = m.totient) (hp : (n - (m - t)).Prime)
    (hq : (2 * (m - t) + 1).Prime) : 0 < OeisA234809.a n := by
  have htm : t ≤ m := by simpa [ht] using Nat.totient_le m
  have he : n - m + t = n - (m - t) := by omega
  have hn : n - (n - m) = m := by omega
  have hq' : n - (n - m + t) = m - t := by omega
  have hp' : (n - m + t).Prime := by rwa [he]
  have hq'' : (2 * (n - (n - m + t)) + 1).Prime := by rwa [hq']
  unfold OeisA234809.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  dsimp only
  rw [hn, ← ht, if_pos ⟨hp', hq''⟩]
  exact Nat.zero_lt_one


set_option maxRecDepth 4096 in
theorem w2 (n : ℕ) (h : 2 < n ∧ (n - 1).Prime) : 0 < OeisA234809.a n := by
  exact witness n 2 1 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w4 (n : ℕ) (h : 4 < n ∧ (n - 2).Prime) : 0 < OeisA234809.a n := by
  exact witness n 4 2 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w9 (n : ℕ) (h : 9 < n ∧ (n - 3).Prime) : 0 < OeisA234809.a n := by
  exact witness n 9 6 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w34 (n : ℕ) (h : 34 < n ∧ (n - 18).Prime) : 0 < OeisA234809.a n := by
  exact witness n 34 16 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w75 (n : ℕ) (h : 75 < n ∧ (n - 35).Prime) : 0 < OeisA234809.a n := by
  exact witness n 75 40 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w38 (n : ℕ) (h : 38 < n ∧ (n - 20).Prime) : 0 < OeisA234809.a n := by
  exact witness n 38 18 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w78 (n : ℕ) (h : 78 < n ∧ (n - 54).Prime) : 0 < OeisA234809.a n := by
  exact witness n 78 24 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w99 (n : ℕ) (h : 99 < n ∧ (n - 39).Prime) : 0 < OeisA234809.a n := by
  exact witness n 99 60 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w95 (n : ℕ) (h : 95 < n ∧ (n - 23).Prime) : 0 < OeisA234809.a n := by
  exact witness n 95 72 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w26 (n : ℕ) (h : 26 < n ∧ (n - 14).Prime) : 0 < OeisA234809.a n := by
  exact witness n 26 12 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w54 (n : ℕ) (h : 54 < n ∧ (n - 36).Prime) : 0 < OeisA234809.a n := by
  exact witness n 54 18 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w185 (n : ℕ) (h : 185 < n ∧ (n - 41).Prime) : 0 < OeisA234809.a n := by
  exact witness n 185 144 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w207 (n : ℕ) (h : 207 < n ∧ (n - 75).Prime) : 0 < OeisA234809.a n := by
  exact witness n 207 132 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w12 (n : ℕ) (h : 12 < n ∧ (n - 8).Prime) : 0 < OeisA234809.a n := by
  exact witness n 12 4 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w294 (n : ℕ) (h : 294 < n ∧ (n - 210).Prime) : 0 < OeisA234809.a n := by
  exact witness n 294 84 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w161 (n : ℕ) (h : 161 < n ∧ (n - 29).Prime) : 0 < OeisA234809.a n := by
  exact witness n 161 132 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w93 (n : ℕ) (h : 93 < n ∧ (n - 33).Prime) : 0 < OeisA234809.a n := by
  exact witness n 93 60 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w10 (n : ℕ) (h : 10 < n ∧ (n - 6).Prime) : 0 < OeisA234809.a n := by
  exact witness n 10 4 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w60 (n : ℕ) (h : 60 < n ∧ (n - 44).Prime) : 0 < OeisA234809.a n := by
  exact witness n 60 16 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w25 (n : ℕ) (h : 25 < n ∧ (n - 5).Prime) : 0 < OeisA234809.a n := by
  exact witness n 25 20 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w522 (n : ℕ) (h : 522 < n ∧ (n - 354).Prime) : 0 < OeisA234809.a n := by
  exact witness n 522 168 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w39 (n : ℕ) (h : 39 < n ∧ (n - 15).Prime) : 0 < OeisA234809.a n := by
  exact witness n 39 24 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w98 (n : ℕ) (h : 98 < n ∧ (n - 56).Prime) : 0 < OeisA234809.a n := by
  exact witness n 98 42 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w329 (n : ℕ) (h : 329 < n ∧ (n - 53).Prime) : 0 < OeisA234809.a n := by
  exact witness n 329 276 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w231 (n : ℕ) (h : 231 < n ∧ (n - 111).Prime) : 0 < OeisA234809.a n := by
  exact witness n 231 120 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w42 (n : ℕ) (h : 42 < n ∧ (n - 30).Prime) : 0 < OeisA234809.a n := by
  exact witness n 42 12 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w386 (n : ℕ) (h : 386 < n ∧ (n - 194).Prime) : 0 < OeisA234809.a n := by
  exact witness n 386 192 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w494 (n : ℕ) (h : 494 < n ∧ (n - 278).Prime) : 0 < OeisA234809.a n := by
  exact witness n 494 216 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w545 (n : ℕ) (h : 545 < n ∧ (n - 113).Prime) : 0 < OeisA234809.a n := by
  exact witness n 545 432 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w114 (n : ℕ) (h : 114 < n ∧ (n - 78).Prime) : 0 < OeisA234809.a n := by
  exact witness n 114 36 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w204 (n : ℕ) (h : 204 < n ∧ (n - 140).Prime) : 0 < OeisA234809.a n := by
  exact witness n 204 64 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w21 (n : ℕ) (h : 21 < n ∧ (n - 9).Prime) : 0 < OeisA234809.a n := by
  exact witness n 21 12 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w72 (n : ℕ) (h : 72 < n ∧ (n - 48).Prime) : 0 < OeisA234809.a n := by
  exact witness n 72 24 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w45 (n : ℕ) (h : 45 < n ∧ (n - 21).Prime) : 0 < OeisA234809.a n := by
  exact witness n 45 24 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w305 (n : ℕ) (h : 305 < n ∧ (n - 65).Prime) : 0 < OeisA234809.a n := by
  exact witness n 305 240 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w395 (n : ℕ) (h : 395 < n ∧ (n - 83).Prime) : 0 < OeisA234809.a n := by
  exact witness n 395 312 (by decide) h.1 (by decide) h.2 (by norm_num)
set_option maxRecDepth 4096 in
theorem w539 (n : ℕ) (h : 539 < n ∧ (n - 119).Prime) : 0 < OeisA234809.a n := by
  exact witness n 539 420 (by decide) h.1 (by decide) h.2 (by norm_num)

end OMA.A234809Finite

open OMA.A234809Finite in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1.H1 := by
  intro n hn hN
  interval_cases n <;> first
    | exact w2 _ ⟨by norm_num, by norm_num⟩
    | exact w4 _ ⟨by norm_num, by norm_num⟩
    | exact w9 _ ⟨by norm_num, by norm_num⟩
    | exact w34 _ ⟨by norm_num, by norm_num⟩
    | exact w75 _ ⟨by norm_num, by norm_num⟩
    | exact w38 _ ⟨by norm_num, by norm_num⟩
    | exact w78 _ ⟨by norm_num, by norm_num⟩
    | exact w99 _ ⟨by norm_num, by norm_num⟩
    | exact w95 _ ⟨by norm_num, by norm_num⟩
    | exact w26 _ ⟨by norm_num, by norm_num⟩
    | exact w54 _ ⟨by norm_num, by norm_num⟩
    | exact w185 _ ⟨by norm_num, by norm_num⟩
    | exact w207 _ ⟨by norm_num, by norm_num⟩
    | exact w12 _ ⟨by norm_num, by norm_num⟩
    | exact w294 _ ⟨by norm_num, by norm_num⟩
    | exact w161 _ ⟨by norm_num, by norm_num⟩
    | exact w93 _ ⟨by norm_num, by norm_num⟩
    | exact w10 _ ⟨by norm_num, by norm_num⟩
    | exact w60 _ ⟨by norm_num, by norm_num⟩
    | exact w25 _ ⟨by norm_num, by norm_num⟩
    | exact w522 _ ⟨by norm_num, by norm_num⟩
    | exact w39 _ ⟨by norm_num, by norm_num⟩
    | exact w98 _ ⟨by norm_num, by norm_num⟩
    | exact w329 _ ⟨by norm_num, by norm_num⟩
    | exact w231 _ ⟨by norm_num, by norm_num⟩
    | exact w42 _ ⟨by norm_num, by norm_num⟩
    | exact w386 _ ⟨by norm_num, by norm_num⟩
    | exact w545 _ ⟨by norm_num, by norm_num⟩
    | exact w494 _ ⟨by norm_num, by norm_num⟩
    | exact w114 _ ⟨by norm_num, by norm_num⟩
    | exact w204 _ ⟨by norm_num, by norm_num⟩
    | exact w72 _ ⟨by norm_num, by norm_num⟩
    | exact w21 _ ⟨by norm_num, by norm_num⟩
    | exact w539 _ ⟨by norm_num, by norm_num⟩
    | exact w45 _ ⟨by norm_num, by norm_num⟩
    | exact w395 _ ⟨by norm_num, by norm_num⟩
    | exact w305 _ ⟨by norm_num, by norm_num⟩
