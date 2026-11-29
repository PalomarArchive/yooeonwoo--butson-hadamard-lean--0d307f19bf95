# Butson-Type Hadamard Matrices: Prime Divisibility and Universal-Existence Disproof in Lean 4

A standalone, sorry-free Lean 4 / Mathlib (`v4.35.0-rc2`) formalization of two theorems on Butson-type Hadamard matrices matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean) verbatim:

1. **Butson's Prime Divisibility Theorem (1962)** (`ButsonHadamardMatrix.butson_prime_divisibility`): If $p$ is prime, $n \ge 2$, and an $H(p, n)$ matrix exists, then $p \mid n$.
2. **Disproof of Universal Existence of $H(p, mp)$** (`ButsonHadamardMatrix.not_forall_odd_prime_mul_exists`, de Launey 1984 / Winterhof 2000): Not every pair $(p, m)$ with $p$ an odd prime and $m \ge 1$ admits a Butson-type Hadamard matrix $H(p, mp)$. (The compared Challenge statement asserts this universal-existence disproof; internally, the proof witnesses it at $(p, m) = (3, 5)$ via Eisenstein-integer determinant norms.)

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0. See [LICENSE](LICENSE).
