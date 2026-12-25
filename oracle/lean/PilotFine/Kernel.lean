module

public import KernelSlope.Condition
public import PilotFine.Main

/-! # Condition (S) and kernel pilots on fine grids

`blockSq` and `CondS` of `KernelSlope` state condition (S) of `grid-pilots.md` with a supremum over
each block. Here the suprema become the step function of `PilotFine/Main`, so Theorem 2(b) holds
for every pilot with condition (S), and for the kernel estimate with all bandwidths in a range at
once if n b³ is bounded below. This is Corollary 3 of the note, for Theorem 2(b). -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GeneralPilot SharpRisk GridGeneral GridH1 KernelSlope FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {R : ℝ}

/-- The supremum of ν over the block i of depth d. -/
def blockSup (d : ℕ) (ν : ℝ → ℝ) (i : ℕ) : ℝ :=
  (⨆ x ∈ Icc ((i:ℝ)/(2^d:ℕ)) (((i:ℝ)+1)/(2^d:ℕ)), ENNReal.ofReal (ν x)).toReal

/-- If the mean of the squared suprema is at most K, then ν is below the step function of the
suprema, and this has mean square at most K. -/
theorem blockSup_spec {d : ℕ} {ν : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : blockSq (2^d) ν ≤ ENNReal.ofReal K) :
    ∑ i ∈ Finset.range (2^d), blockSup d ν i ^ 2 ≤ K*2^d ∧
      ∀ x ∈ Ioc (0:ℝ) 1, ν x ≤ blockFun d (blockSup d ν) x := by
  let S (i : ℕ) : ℝ≥0∞ := ⨆ x ∈ Icc ((i:ℝ)/(2^d:ℕ)) (((i:ℝ)+1)/(2^d:ℕ)), ENNReal.ofReal (ν x)
  have h1 : ∑ i ∈ Finset.range (2^d), S i ^ 2 ≤ ENNReal.ofReal (K*2^d) := by
    have h2 : (∑ i ∈ Finset.range (2^d), S i ^ 2)/((2^d:ℕ):ℝ≥0∞) ≤ ENNReal.ofReal K := h
    have h3 := (ENNReal.div_le_iff (by simp) (by simp)).mp h2
    refine h3.trans_eq ?_
    rw [ENNReal.ofReal_mul hK]
    congr 1
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  have hfin (i : ℕ) (hi : i ∈ Finset.range (2^d)) : S i ≠ ∞ := by
    intro htop
    have h2 := (Finset.single_le_sum (f := fun i => S i ^ 2) (fun _ _ => zero_le) hi).trans h1
    simp only [htop] at h2
    simp at h2
  constructor
  · have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    rw [ENNReal.toReal_sum fun i hi => ENNReal.pow_ne_top (hfin i hi)] at h2
    simp only [ENNReal.toReal_pow] at h2
    exact h2
  · intro x hx
    have hlt := cellOf_lt (N := d) hx.1 hx.2
    obtain ⟨h2, h3⟩ := cellOf_spec (N := d) hx.1
    have hp : (0:ℝ) < 2^d := by positivity
    have hmem : x ∈ Icc ((cellOf d x:ℝ)/(2^d:ℕ)) (((cellOf d x:ℝ)+1)/(2^d:ℕ)) := by
      push_cast
      exact ⟨(div_le_iff₀ hp).mpr h2.le, (le_div_iff₀ hp).mpr h3⟩
    have h4 : ENNReal.ofReal (ν x) ≤ S (cellOf d x) :=
      le_iSup₂_of_le (f := fun y (_ : y ∈ Icc ((cellOf d x:ℝ)/(2^d:ℕ))
        (((cellOf d x:ℝ)+1)/(2^d:ℕ))) => ENNReal.ofReal (ν y)) x hmem le_rfl
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin _ (Finset.mem_range.mpr hlt))).mp h4

/-- **Theorem 2(b) for condition (S)** as in `KernelSlope`, with 2^dₙ blocks. The counts are
O_P(n^(4/15) G^(1/5)), uniformly for n^(1/3) ≤ G ≤ E n^(3/4). -/
theorem condS_upper (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) {dn : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {r : ℕ → ℝ → ℝ} {ν : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hS : CondS f g (fun n => 2^dn n) r ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (sampleLaw f n).real
        {X | C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf (g n X) G X} ≤ ε := by
  have := h.prob
  have key := pilot_upper_probability (pil := fun n X => {g n X}) (rn := r) (dn := dn)
    (an := fun n X => blockSup (dn n) (ν n X)) (R := 1) h h0 E hd hS.r_l2
    (hS.r_lim.eventually_le_const one_pos) (fun δ hδ => ⟨1, ?_⟩) hε
  · simpa only [mem_singleton_iff, exists_eq_left] using key
  filter_upwards [hS.bound, (ENNReal.tendsto_nhds_zero.mp (hS.small 1 one_pos))
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)] with n h1 h2
  refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans
    (ENNReal.toReal_le_of_le_ofReal hδ.le h2)
  by_contra h3
  obtain ⟨h4, h5⟩ := blockSup_spec zero_le_one (not_lt.mp h3)
  refine hX ⟨h4, fun p hp => ?_⟩
  rw [mem_singleton_iff.mp hp]
  refine ⟨hS.ac n X, ?_⟩
  filter_upwards [h1 X, ae_restrict_mem measurableSet_Ioc] with x h6 h7
  exact h6.trans (add_le_add le_rfl (h5 x h7))

/-- **Kernel pilots on fine grids.** Let b₂ → 0 and n b₁³ ≥ a > 0. Then the best histograms for the
kernel estimates with all bandwidths in [b₁,b₂] at once have O_P(n^(4/15) G^(1/5)) occupied bins,
uniformly for n^(1/3) ≤ G ≤ E n^(3/4). So the bandwidth may be chosen from the sample. -/
theorem kernel_upper (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) {b₁ b₂ : ℕ → ℝ}
    (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n) (hb0 : Tendsto b₂ atTop (𝓝 0)) {a : ℝ}
    (ha : 0 < a) (hnb : ∀ᶠ n : ℕ in atTop, a ≤ n*b₁ n^3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (sampleLaw f n).real {X | ∃ b ∈ Icc (b₁ n) (b₂ n),
        C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf (kernelPilot b X) G X} ≤ ε := by
  have := h.prob
  have hdep (n : ℕ) : ∃ d : ℕ, 0 < n → (n:ℝ)^(1/3:ℝ) ≤ 2^d ∧ (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) := by
    by_cases hn : 0 < n
    · obtain ⟨d, hd⟩ := exists_depth hn
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose dn hdn using hdep
  have hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => hdn n hn
  obtain ⟨⟨r, _, r2, r3, r4⟩, hK⟩ := kernel_tight (J := fun n => 2^dn n) h hb hb' hb0 ha hnb
    one_pos (hd.mono fun n hn => by rw [one_mul]; push_cast; exact hn.1)
  have key := pilot_upper_probability
    (pil := fun n X => (fun b => kernelPilot b X) '' Icc (b₁ n) (b₂ n)) (rn := r) (dn := dn)
    (an := fun n X => blockSup (dn n) (noiseSup f (b₁ n) (b₂ n) X)) (R := 1) h h0 E hd r2
    (r3.eventually_le_const one_pos) (fun δ hδ => ?_) hε
  · simpa only [mem_image, exists_exists_and_eq_and] using key
  obtain ⟨K, hK0, hK⟩ := hK δ hδ
  refine ⟨K, ?_⟩
  filter_upwards [r4, hK] with n h1 h2
  refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans
    (ENNReal.toReal_le_of_le_ofReal hδ.le h2)
  by_contra h3
  obtain ⟨h4, h5⟩ := blockSup_spec hK0.le (not_lt.mp h3)
  refine hX ⟨h4, ?_⟩
  rintro _ ⟨b, hb1, rfl⟩
  have hb2 := (hb n).trans_le hb1.1
  refine ⟨kernelPilot_ac hb2 X, ?_⟩
  filter_upwards [h1 X, error_deriv h hb2 X, ae_restrict_mem measurableSet_Ioc] with x h6 h7 h8
  rw [h7]
  exact (h6 b hb1).trans (add_le_add le_rfl (h5 x h8))

end OracleCount.PilotFine
