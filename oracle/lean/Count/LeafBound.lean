module

public import Count.Terminal
public import Count.WindowCharge
public import Count.Stopping
public import Count.UpperScale
public import Count.LeafSum

/-! A common random upper bound for all fitted histograms under a
samplewise loss budget. Only the loss budget has to be measurable. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount


theorem sampleTimes_injective (n : ℕ) :
    ∀ᵐ X ∂iidLaw linearLaw n, Function.Injective (sampleTimes n X).2 := by
  filter_upwards [linearLaw_pi_interior n, pi_ae_injective (μ := linearLaw) n] with X hx hi
  intro i j he
  exact hi (strictMonoOn_cdf.injOn (Ioo_subset_Icc_self (hx i)) (Ioo_subset_Icc_self (hx j)) he)

/-- The cost charged to a possible window has uniformly bounded fourth
moment, even though the choice to stop there can use the full data. -/
theorem potential_charge :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ a b : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 →
      b ≤ 1/2 → 1 ≤ (n:ℝ)*b →
      ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧
        Integrable (fun x => K x ^ 4) (iidLaw linearLaw n) ∧
        (∫ x, K x ^ 4 ∂iidLaw linearLaw n) ≤ M ∧
        ∀ᵐ x ∂iidLaw linearLaw n, ∀ v s l, Starts (sampleTimes n x) v s l →
          ( (n:ℝ)*b ≤ 2 ∨ HasEnergyOn v a (a+b) 1 ) →
          ((inWindow s a b).card:ℝ) ≤ √((n:ℝ)*b) * K x := by
  obtain ⟨M,hM,h⟩ := fixed_sample_potential
  refine ⟨M,hM,?_⟩
  intro n hn a b ha hb hab hh hnb
  let ε := 1/√((n:ℝ)*b)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb)
  have heq : (n:ℝ)*b = 1/ε^2 := by
    unfold ε
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  obtain ⟨K,hk,h1,hi,h4,hc,ht⟩ := h n hn a b ε ha hb hab hh hε hε' heq
  refine ⟨K,hk,fun x => zero_le_one.trans (h1 x),hi,h4,?_⟩
  filter_upwards [ht,sampleTimes_injective n] with x hx hi'
  intro v s l hs hstop
  rcases hstop with hlast | hu
  · have hch : ((inWindow s a b).card:ℝ) ≤ (countIn (Ioc a (a+b)) (sampleTimes n x) : ℝ) :=
      by exact_mod_cast hs.count_le a b
    exact hch.trans ((hc hlast x).trans (le_mul_of_one_le_left (zero_le_one.trans (h1 x))
      (one_le_sqrt.mpr hnb)))
  · exact hs.charge hi' hb hnb hu (fun u h => hx u h ε ⟨le_rfl,hε'⟩)

variable {n d J : ℕ} {T : ℝ}

/-- A cover suffices. Neither a disjointness check across levels nor a
measurability assumption on the choice of the cover is needed. -/
theorem starts_cover {w : Batch} {v l : ℝ → ℝ} {s : Finset ℝ} (hs : Starts w v s l)
    (L : ∀ j : ℕ, Finset (Fin (2^(d+j))))
    (hc : ∀ x ∈ Ioc (0:ℝ) 1, ∃ j ≤ J, ∃ i ∈ L j,
      x ∈ Ioc (left (d+j) i) (left (d+j) i + width (d+j))) :
    (s.card:ℝ) ≤ ∑ j ∈ Finset.range (J+1), ∑ i ∈ L j,
      ((inWindow s (left (d+j) i) (width (d+j))).card:ℝ) := by
  let W (j : ℕ) (i : Fin (2^(d+j))) := inWindow s (left (d+j) i) (width (d+j))
  have hsub : s ⊆ (Finset.range (J+1)).biUnion (fun j => (L j).biUnion (W j)) := by
    intro x hx
    obtain ⟨j,hj,i,hi,hm⟩ := hc x (hs.range x hx)
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range_succ_iff.mpr hj,
      Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hx,hm⟩⟩⟩
  have hn : s.card ≤ ∑ j ∈ Finset.range (J+1), ∑ i ∈ L j, (W j i).card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
  exact_mod_cast hn

end OracleCount
