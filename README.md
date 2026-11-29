# Butson-Type Hadamard Matrices: Prime Divisibility and Nonexistence of $H(3, 15)$ in Lean 4

A standalone, sorry-free Lean 4 / Mathlib (`v4.35.0-rc2`) formalization of two theorems on Butson-type Hadamard matrices matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean) verbatim:

1. **Butson's Prime Divisibility Theorem (1962)** (`ButsonHadamardMatrix.butson_prime_divisibility`): If $p$ is prime, $n \ge 2$, and an $H(p, n)$ matrix exists, then $p \mid n$.
2. **Disproof of Universal Existence of $H(p, mp)$** (`ButsonHadamardMatrix.not_forall_odd_prime_mul_exists`, de Launey 1984 / Winterhof 2000): No $H(3, 15)$ matrix exists, since $\det(M) = a + b\omega \in \mathbb{Z}[\omega]$ would satisfy $a^2 - ab + b^2 = 15^{15} = 3^{15} \cdot 5^{15}$, impossible because the $5$-adic valuation of $a^2 - ab + b^2$ is always even.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0. See [LICENSE](LICENSE).
