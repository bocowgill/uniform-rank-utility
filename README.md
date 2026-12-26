# Uniform rank and utility laws for stable assignments

A market has $n$ firms and $n+k_n$ workers. Each firm–worker pair has two utilities, one for each participant. All utilities are independent rate-one exponential random variables. An assignment matches every firm to a distinct worker. At switching cost $\varepsilon_n$, an unassigned pair blocks if the firm gains strictly more than $\varepsilon_n$ and the worker is either unmatched or gains strictly more than $\varepsilon_n$. An assignment is stable when no pair blocks.

Write $R_F$ and $R_W$ for the mean one-based partner ranks of firms and matched workers. Each firm ranks all workers, and each worker ranks all firms. Write $A_F$ and $A_W$ for the mean utilities of the same populations. Let $\gamma$ denote the Euler–Mascheroni constant.

Assume $k_n/n\to 0$, $\varepsilon_n\ge 0$, and $\varepsilon_n\to 0$. For each fixed tolerance $\delta>0$, the probability that **any stable assignment** violates the corresponding bound tends to zero.

1. **Uniform rank-product law.** The bound is $|R_F R_W/n-1|\le\delta$.
2. **Uniform utility calibration.** The bound is $|A_D-\log(n/R_D)-\gamma|\le\delta$ on both sides, for $D\in\{F,W\}$.

The probability is over the ordinary random market. The laws hold simultaneously for all stable assignments in a typical market, so they apply to any rule that selects a stable assignment. The second law controls the error in the original utility units. Its calibration is specific to the exponential utility model.

`Solution.lean` exports the two theorems as `UniformGeometryRegistry.uniformRankProduct` and `UniformGeometryRegistry.uniformUtilityCalibration`. `Challenge.lean` gives the same statements with Mathlib imports alone. [Proof outline](PROOF.md).

Codex helped formalize the results in Lean.
