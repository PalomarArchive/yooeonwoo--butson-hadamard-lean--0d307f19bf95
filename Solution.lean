/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ButsonHadamard.Defs
public import ButsonHadamard.Proof

@[expose] public section

namespace ButsonHadamardMatrix

/--
**Butson's prime divisibility theorem** (1962): if $p$ is prime, $n \ge 2$, and a Butson-type
Hadamard matrix $H(p, n)$ exists, then $p \mid n$.
-/
theorem butson_prime_divisibility {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hex : ∃ M, IsButsonHadamard (n := n) p M) :
    p ∣ n :=
  ButsonHadamardProof.butson_prime_divisibility_proof hp hn hex

/--
**Disproof of the odd-prime-multiple existence claim** (de Launey 1984; Winterhof 2000): it is
not true that a Butson-type Hadamard matrix $H(p, m p)$ exists for every odd prime $p \ge 3$ and
every positive integer $m \ge 1$ (for instance, no $H(3, 15)$ matrix exists).
-/
theorem not_forall_odd_prime_mul_exists :
    ¬ ∀ (p m : ℕ), p.Prime → 3 ≤ p → 1 ≤ m →
      ∃ M, IsButsonHadamard (n := m * p) p M :=
  ButsonHadamardProof.not_forall_odd_prime_mul_exists_proof

end ButsonHadamardMatrix
