---
title: Infinitely many consecutive pairs of refactorable numbers
date: 2026-11-30
summary: There are infinitely many n such that both n and n + 1 are divisible by their number of divisors; the pairs are of the form (z² − 1, z²), built from a Chinese-remainder progression and a square-divisor sieve. This settles Colton's 1999 conjecture.
author: AI draft (Claude Code, claude-opus-5-5)
problem: RefactorableNumber.infinitely_many_consecutive_refactorable_pairs
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

A positive integer $n$ is *refactorable* (or a *tau number*) if it is divisible by its number of divisors $\tau(n)$. Examples are $1, 2, 8, 9, 12, 18, 24, 36, \dots$ ([A033950](https://oeis.org/A033950)). Cooper and Kennedy introduced these numbers in 1990 and showed they have natural density zero. Simon Colton rediscovered them in 1999 with his theory-formation program HR (*Refactorable Numbers — A Machine Invention*, J. Integer Sequences 2, 99.1.2). Zelinsky (J. Integer Sequences 5 (2002), 02.2.8) proved that no three consecutive integers are all refactorable.

Pairs of consecutive refactorable numbers do occur, for example $(1, 2)$ and $(8, 9)$. **Colton's conjecture** asks whether there are infinitely many such pairs. [Wikipedia](https://en.wikipedia.org/wiki/Refactorable_number) lists it among the open problems about refactorable numbers.

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/RefactorableNumber.lean) `RefactorableNumber.infinitely_many_consecutive_refactorable_pairs` says that the set $\{n : n \text{ and } n+1 \text{ are refactorable}\}$ is infinite. **The Lean proof establishes it.** For every bound $L$ it produces a pair $(z^2 - 1, z^2)$ of refactorable numbers with $z^2 - 1 > L$.

## The idea

Choose $z$ so that both $z^2$ and $z^2 - 1$ are a large prime power times a squarefree number with few prime factors:
$$z^2 = 3^{2a}\,u^2, \qquad z^2 - 1 = 2^{e+3}\,v,$$
with $u, v$ squarefree, $3 \nmid u$, and $v$ odd. Then the divisor counts are
$$\tau(z^2) = (2a + 1)\cdot 3^{\omega(u)}, \qquad \tau(z^2 - 1) = (e + 4)\cdot 2^{\omega(v)},$$
where $\omega$ counts distinct prime factors (`refact`). Now pick the exponents so that these counts are pure powers of $3$ and $2$:

* $2a + 1 = 3^b$, so $\tau(z^2) = 3^{b + \omega(u)}$, which divides $3^{2a} \mid z^2$ as long as $b + \omega(u) \le 2a$;
* $e + 4 = 2^c$, so $\tau(z^2 - 1) = 2^{c + \omega(v)}$, which divides $2^{e+3} \mid z^2 - 1$ as long as $c + \omega(v) \le e + 3$.

Since $a$ and $e$ are exponentially larger than $b$ and $c$, both inequalities hold as soon as $u$ and $v$ have at most about $a/2$ prime factors. That is automatic for squarefree numbers of the relevant size.

## How the proof works

**Step 1: a Chinese-remainder progression** (`construct`). Let $M = 3^{a+1}\cdot 2^{e+3}$. Choose the residue $r \bmod M$ with
$$r \equiv 3^a \pmod{3^{a+1}}, \qquad r \equiv 1 + 2^{e+2} \pmod{2^{e+3}}.$$
Every $z \equiv r \pmod M$ is then exactly divisible by $3^a$, so $z = 3^a u$ with $3 \nmid u$. Also $z - 1$ is exactly divisible by $2^{e+2}$ and $z + 1 \equiv 2 \pmod 4$, so $z^2 - 1 = (z-1)(z+1)$ is exactly divisible by $2^{e+3}$. That gives $z^2 - 1 = 2^{e+3} v$ with $v$ odd.

**Step 2: a square-divisor sieve** (`sieve`, `bad`, `bad_card`, `badUpTo_card`). Among $z = r + Mk$ with $0 \le k \lt M^3$, the proof finds one for which none of $z - 1$, $z$, $z + 1$ is divisible by $p^2$ for any $p \ge 5$ coprime to $M$.

* For each such $p$ and each of the three shifts, at most $M^3/p^2 + 1$ values of $k$ are bad.
* Summing over all $m \ge 5$, not only primes, and using $\sum_{m \ge 5} 1/m^2 \lt 1/4$ by telescoping, at most $3\,(M^3/4 + 2M^2)$ values of $k$ are bad for $p \lt 2M^2 + 5$. This is fewer than $M^3$ once $M \ge 32$.
* Larger $p$ cannot occur, because then $p^2$ exceeds the numbers involved.

**Step 3: squarefreeness.** For the chosen $z$, $u = z/3^a$ is squarefree. It is odd and not divisible by $3$, and no $p^2$ with $p \ge 5$ divides $z$. Also $v = (z^2-1)/2^{e+3}$ is squarefree: $3$ divides neither $z \pm 1$, a prime $p \ge 5$ cannot divide both $z - 1$ and $z + 1$, and neither is divisible by $p^2$.

**Step 4: few prime factors** (`few_primes`). A squarefree $m \le 2^{50a}$ has at most $a/2$ prime factors once $a \ge 2^{132}$. At most $2^{128}$ of its prime factors are below $K_0 = 2^{128}$. Each of the others is at least $2^{128}$, so there are at most $50a/128$ of them. Both $u$ and $v$ are below $z^2 \le M^{10} \le 2^{50a}$.

**Step 5: the exponents** (`main`). Take $b = L + 2^{132} + 1$ and $a = (3^b - 1)/2$, so that $2a + 1 = 3^b$ (`growth3`). Take $c$ with $a \lt 2^c \le 2a$ and $e = 2^c - 4$. Then $b + \omega(u) \le 2a$ and $c + \omega(v) \le e + 3$ hold comfortably. By `refact`, $z^2 = 3^{2a} u^2$ and $z^2 - 1 = 2^{e+3} v$ are both refactorable. Since $z \ge M > L$, the pair lies beyond $L$, so there are infinitely many pairs.

The pairs produced are astronomically large: $a$ exceeds $3^{2^{132}}/2$. The proof is a pure existence argument with an explicit, if enormous, construction. Small examples such as $(8, 9)$ (here $z = 3$), $(1520, 1521)$ ($z = 39$) and $(50624, 50625)$ ($z = 225$) follow the same $(z^2 - 1, z^2)$ shape. These small examples are our own check, not part of the Lean proof.

## Credits

The accepted proof is credited on Left to Solve to [@MrSeizy, using Codex and GPT-6.2 Astra](https://github.com/lefttosolve2/open-math-agents/pull/20448) (`proofs/RefactorableNumber.infinitely_many_consecutive_refactorable_pairs.lean`, 232 lines, kernel-checked with only the standard axioms). The site classifies it as an open problem solved. The conjecture is Simon Colton's (1999). Refactorable numbers were introduced by Cooper and Kennedy (1990), the density-zero theorem is theirs, and the three-consecutive result is Zelinsky's (2002). The formal statement is from Google DeepMind's Formal Conjectures, following the Wikipedia article.

This is an AI-drafted exposition of the accepted Lean proof. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The description follows the cited Lean lemmas and the proof's own header comment. We did not search the literature beyond Wikipedia and the cited papers for an earlier proof. Corrections and a human-checked version are welcome.
