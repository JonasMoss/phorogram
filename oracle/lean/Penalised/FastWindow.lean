module
public import Penalised.FastMissFraction
public import Penalised.FastSearch
public import Penalised.FastWitness
public import Penalised.FastWindowScale
import Mathlib.Tactic

/-! Uniform miss bound in deterministic windows at fixed sample size. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {n k : ℕ} {δ L t w H : ℝ}

def Miss (Q : Measure ℝ) (n : ℕ) (t w H T : ℝ) : Set (Fin n → ℝ) :=
  {X | ∀ x, t ≤ x → x+w ≤ t+H → score Q (Ico x (x+w)) X ^ 2 < T}

theorem window_miss (hw : 0 < w) (hk : 0 < k) (hk' : k*w ≤ H)
    (hL : 0 < L) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hcell : ∀ x, t ≤ x → x+w ≤ t+H →
      0 < mean Q n (Ico x (x+w)) ∧ Q.real (Ico x (x+w)) ≤ δ^2/100 ∧
      √L/√(mean Q n (Ico x (x+w))) ≤ δ^2/100) :
    (law Q n).real (Miss Q n t w H ((1-6*δ)*L)) ≤
      exp ((1-δ)*L/2)/k + 2*(2*exp (-(δ^2*L)/4)) := by
  let x := fun i : Fin k => t + (i.val:ℝ)*w
  let I := fun i => Ico (x i) (x i+w)
  have hleft (i) : t ≤ x i := le_add_of_nonneg_right (by positivity)
  have hright (i : Fin k) : x i + w ≤ t + H := by
    have hh : (i.val:ℝ)+1 ≤ k := by exact_mod_cast (show i.val+1 ≤ k from i.isLt)
    unfold x
    linarith [mul_le_mul_of_nonneg_right hh hw.le]
  have hm (i) := hcell (x i) (hleft i) (hright i)
  have hdis (i j : Fin k) (h : i < j) : Disjoint (I i) (I j) := by
    have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    have hle : x i+w ≤ x j := by unfold x; linarith [mul_le_mul_of_nonneg_right hh hw.le]
    exact Set.disjoint_left.mpr fun _ hy hz => (not_lt.mpr (hle.trans hz.1)) hy.2
  have hpair : Pairwise (fun i j => Disjoint (I i) (I j)) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hdis i j) fun h => (hdis j i h).symm
  let a := fun i => (1-2*δ)*√L / √(mean Q n (I i))
  have ha (i) : a i ∈ Icc (0:ℝ) 1 := by
    have hh : 0 ≤ 1-2*δ := by linarith
    refine ⟨by unfold a; positivity, ?_⟩
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sqrt_nonneg L)
      (show 1-2*δ ≤ 1 by linarith)) (sqrt_nonneg _)).trans
        ((hm i).2.2.trans (by nlinarith))
  have hsub : Miss Q n t w H ((1-6*δ)*L) ⊆
      {X | ∀ i, score Q (I i) X ^ 2 < (1-6*δ)*L} :=
    fun _ hx i => hx _ (hleft i) (hright i)
  exact (measureReal_mono hsub).trans (likelihood_search hk (exp_pos _).le
    (fun _ => measurableSet_Ico) hpair ha fun i =>
    exists_witness measurableSet_Ico (hm i).1 hL hd hd' (hm i).2.1 (hm i).2.2)

def missRate (δ L : ℝ) := exp (-(δ/4)*L) + 2*(2*exp (-(δ^2/4)*L))

theorem missRate_zero (hd : 0 < δ) : Tendsto (missRate δ) atTop (𝓝 0) := by
  have h (c : ℝ) (hc : 0 < c) : Tendsto (fun L => exp (-c*L)) atTop (𝓝 0) := by
    simp_rw [neg_mul,exp_neg]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).inv_tendsto_atTop
  unfold missRate
  simpa only [mul_zero,add_zero] using
    (h (δ/4) (by positivity)).add (((h (δ^2/4) (by positivity)).const_mul 2).const_mul 2)

variable {f g : ℝ → ℝ} {a A : ℝ} {v : ℕ → ℝ}
local notation "Λ" => Fast.gap v
local notation "d" => countScale (Fast.gap v)
def window (v : ℕ → ℝ) (n : ℕ) := 1/(countScale (Fast.gap v) n * Fast.gap v n ^ 7)

theorem Dense.window_miss (hw : Dense v) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t + window v n ≤ 1 →
      (law (densLaw f) n).real (Miss (densLaw f) n t (v n) (window v n)
        ((1-6*δ)*Λ n)) ≤ missRate δ (Λ n) := by
  have := hf.prob
  let c := δ^2/100
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [hw.window_grid hd hd',hw.positive,eventually_ge_atTop 2,
    hw.gap_top.eventually (eventually_ge_atTop 1),
    hw.scales.mass_top.eventually (eventually_ge_atTop (1/(a*c^2))),
    hw.scales.count_top.eventually (eventually_ge_atTop (A/c))]
    with n hgrid hv hn hL hmass hd₀
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL' : 0 < Λ n := zero_lt_one.trans_le hL
  have hdpos : 0 < d n := lt_of_lt_of_le (by positivity) hd₀
  let y := (1-δ/2)*Λ n/2
  let k := ⌈exp y⌉₊
  have hk : exp y ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : 0 < k := by exact_mod_cast (exp_pos y).trans_le hk
  have hwidth : A*v n ≤ c := by
    have hvw : v n ≤ window v n :=
      (le_mul_of_one_le_left hv.le (by exact_mod_cast hk' : (1:ℝ) ≤ k)).trans hgrid
    have hle : 1/(d n * Λ n^7) ≤ 1/d n :=
      one_div_le_one_div_of_le hdpos (le_mul_of_one_le_right hdpos.le (one_le_pow₀ hL))
    exact (mul_le_mul_of_nonneg_left (hvw.trans hle) hA.le).trans (by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hdpos,mul_comm]
      exact (div_le_iff₀ hc).mp hd₀)
  intro t ht ht'
  refine le_trans (Fast.window_miss (Q := densLaw f) (n := n) (t := t) hv hk' hgrid hL' hd hd' ?_) ?_
  · intro x hx hx'
    have hl := ht.trans hx
    have hr := hx'.trans ht'
    have hmean := mass_eq hf hn hl (le_add_of_nonneg_right hv.le) hr
    have hq := hs _ _ hl (le_add_of_nonneg_right hv.le) hr
    rw [add_sub_cancel_left] at hq
    have hm : 0 < mean (densLaw f) n (Ico x (x+v n)) := by
      rw [hmean]
      exact mul_pos hn' ((mul_pos ha hv).trans_le hq.1)
    refine ⟨hm,?_,?_⟩
    · unfold mean at hmean
      exact (mul_left_cancel₀ hn'.ne' hmean).le.trans (hq.2.trans hwidth)
    change √(Λ n)/√(mean (densLaw f) n (Ico x (x+v n))) ≤ c
    rw [div_le_iff₀ (sqrt_pos.mpr hm)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hL'.le,mul_pow,sq_sqrt hm.le,hmean]
    have hh := (div_le_div_iff₀ (by positivity : 0 < a*c^2) hL').mp hmass
    linarith only [hh,mul_le_mul_of_nonneg_left hq.1 (by positivity : 0 ≤ c^2*n)]
  unfold missRate
  rw [show -(δ^2*Λ n)/4 = -(δ^2/4)*Λ n by ring]
  refine add_le_add ?_ le_rfl
  refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos y) hk).trans ?_
  rw [← exp_sub]
  exact le_of_eq (congrArg exp (by unfold y; ring))

def Hits (Q : Measure ℝ) (K : Finset ℝ) (w H T ε : ℝ) (X : Fin n → ℝ) :=
  ∃ G : Finset ℝ, G ⊆ K ∧ ((K \ G).card:ℝ) ≤ ε*K.card ∧
    ∃ x : ℝ → ℝ, ∀ t ∈ G, t ≤ x t ∧ x t+w ≤ t+H ∧
      T ≤ score Q (Ico (x t) (x t+w)) X ^ 2

omit [IsProbabilityMeasure Q] in
private theorem hits_of_few {K : Finset ℝ} {ε T : ℝ} (X : Fin n → ℝ)
    (h : ((K.filter fun t => X ∈ Miss Q n t w H T).card:ℝ) ≤ ε*K.card) :
    Hits Q K w H T ε X := by
  let G := K.filter fun t => X ∉ Miss Q n t w H T
  have he : K \ G = K.filter fun t => X ∈ Miss Q n t w H T := by
    ext t
    by_cases ht : t ∈ K <;> simp [G,ht]
  refine ⟨G,Finset.filter_subset _ _,he.symm ▸ h,?_⟩
  have hx (t) (ht : t ∈ G) : ∃ y, t ≤ y ∧ y+w ≤ t+H ∧
      T ≤ score Q (Ico y (y+w)) X ^ 2 := by
    by_contra! hh
    exact (Finset.mem_filter.mp ht).2 hh
  choose! x hx' using hx
  exact ⟨x,hx'⟩

theorem Dense.many_hits (hw : Dense v) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) (hd : 0 < δ) (hd' : δ ≤ 1/100) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ K : Finset ℝ, (∀ t ∈ K, 0 ≤ t ∧ t + window v n ≤ 1) →
      (law (densLaw f) n).real {X | ¬ Hits (densLaw f) K (v n) (window v n)
        ((1-6*δ)*Λ n) ε X} ≤ missRate δ (Λ n) / ε := by
  have := hf.prob
  filter_upwards [hw.window_miss hf hs ha hA hd hd'] with n hn
  intro K hK
  let A := fun t => Miss (densLaw f) n t (v n) (window v n) ((1-6*δ)*Λ n)
  have hsub : {X | ¬ Hits (densLaw f) K (v n) (window v n) ((1-6*δ)*Λ n) ε X} ⊆
      {X | ε*K.card < ((K.filter fun t => X ∈ A t).card:ℝ)} :=
    fun X hx => lt_of_not_ge fun h => hx (hits_of_few X h)
  refine (measureReal_mono hsub).trans ?_
  rcases K.eq_empty_or_nonempty with hz|hk
  · subst K
    simp only [Finset.filter_empty,Finset.card_empty,Nat.cast_zero,mul_zero,
      lt_self_iff_false,ofPred_false,measureReal_empty]
    unfold missRate
    positivity
  have hh := miss_fraction (A := A) (ν := law (densLaw f) n) hk he
    (fun t ht => hn t (hK t ht).1 (hK t ht).2)
  refine le_trans (measureReal_mono ?_) hh
  intro X hx
  exact le_of_lt (show ε*K.card < ((K.filter fun t => X ∈ A t).card:ℝ) from hx)

end OracleCount.Penalised.Extreme.Fast
