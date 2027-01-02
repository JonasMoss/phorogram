module
public import GridCounts.WindowWeightCutoff
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-! # The lattice correction under the growth hypothesis

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The natural
choice w = L^(-2/5) converts the smallness assumption at the cutoff
to L^(4/5) log L = o(T). The resulting row estimate is simultaneous
over all levels and over lattice steps between zero and 1/T.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Filter Asymptotics

private theorem length_scale {L : ℝ} (hp : 0 < L) :
    L*(L^(-(2:ℝ)/5))^2*√(L^(-(2:ℝ)/5)) = 1 ∧ L*√(L^(-(2:ℝ)/5)) = L^((4:ℝ)/5) := by
  rw [sqrt_eq_rpow,← rpow_mul hp.le,← rpow_mul_natCast hp.le]
  constructor
  · rw [mul_assoc,← rpow_add hp,mul_comm,← rpow_add_one hp.ne']
    norm_num
  · rw [mul_comm,← rpow_add_one hp.ne']
    norm_num

/-- The little-o hypothesis from Lemma 2 suffices for every sufficiently
large index, uniformly in Y. Only the one-step probability bound remains
an input to the weighted sum. -/
theorem weighted_level_eventually {ι : Type*} {F : Filter ι} {L T : ι → ℝ}
    (hL : Tendsto L F atTop) (hT : ∀ᶠ i in F, 0 < T i)
    (hsmall : (fun i => (L i)^((4:ℝ)/5)*log (L i)) =o[F] T)
    {C : ℝ} (hC : 0 ≤ C) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in F,
      let w := (L i)^(-(2:ℝ)/5)
      ∀ {D t Y a : ℝ}, 0 ≤ D → 0 ≤ t → t ≤ 1/T i → 1 ≤ Y → D ≤ B*w^3 →
        0 < a → a ≤ c*Y*w → ∀ {P : ℕ → ℝ},
          (∀ j ∈ range ⌊L i*(c*Y*w)⌋₊, P (j+1) ≤ transitionBound C D t a (((j+1:ℕ):ℝ)/L i)) →
          ∑ j ∈ range ⌊L i*(c*Y*w)⌋₊, P (j+1) / √(((j+1:ℕ):ℝ)/L i) ≤ Y^2*√Y/16 / √a := by
  obtain ⟨c,hc,hc1,hcut⟩ := weighted_level_cutoff hC B
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hT,
    (tendsto_log_atTop.comp hL).eventually_ge_atTop 1,
    hsmall.def (by positivity : 0 < c/4)] with i hL1 hT' hlog hq
  change 1 ≤ log (L i) at hlog
  have hpl := zero_lt_one.trans_le hL1
  have hlg := zero_lt_one.trans_le hlog
  obtain ⟨hs,hs'⟩ := length_scale hpl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_pos hT'] at hq
  intro w D t Y a hD ht ht1 hY hprice ha hax P hP
  refine hcut hL1 hD ht (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)) hs hY hprice ?_ ha hax hP
  calc
    _ ≤ 1/T i * L i * √w * (4*log (L i)) := by gcongr; linarith
    _ = 4 * ((L i)^((4:ℝ)/5)*log (L i)) / T i := by
      rw [← hs']
      unfold w
      ring
    _ ≤ c := (div_le_iff₀ hT').mpr (by linarith)

end OracleCount.GridCone
