module
public import Penalised.FastShapeSparse
import Mathlib.Tactic

/-! Restoring observations on a random collection of exceptional tiles.
We count closed intersections, so endpoint ties and bins straddling either
edge are included. The estimate also covers separate counts for each tile
when a single bin meets several exceptional tiles. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawSparse
open Set Function Filter MeasureTheory ShapePacking ShapeSparse ScanSampleRate

variable {ι : Type*} {n : ℕ} {s t : Finset ι} {p q : ι → ℝ}
    {D : Bins} {f g : ℝ → ℝ} {w h L α z b U A M e g₀ J c τ T : ℝ}

/-- Disjoint open tiles may share endpoints. -/
theorem ico (hd : (s : Set ι).PairwiseDisjoint (fun i => Ioo (p i) (q i))) :
    (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)) := by
  intro i hi j hj hne
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y,hxy,hy'⟩ := exists_between (lt_min hx.2 hy.2)
  exact disjoint_left.mp (hd hi hj hne)
    ⟨hx.1.trans_lt hxy,(lt_min_iff.mp hy').1⟩ ⟨hy.1.trans_lt hxy,(lt_min_iff.mp hy').2⟩

theorem restrict_tiles (tiles : Tiles f s p q h L A M) (ht : t ⊆ s) :
    Tiles f t p q h L A M :=
  ⟨fun _ hi _ hj hne => tiles.disjoint (ht hi) (ht hj) hne,
    fun i hi => tiles.left i (ht hi),fun i hi => tiles.right i (ht hi),
    fun i hi => tiles.width i (ht hi),fun i hi => tiles.regular i (ht hi)⟩

/-- Physical tiles of width τh with a common Lipschitz bound T. -/
theorem physical (hh : 0 ≤ h) (hτ : τ ≤ L^3) (hT : 0 ≤ T)
    (hd : Pairwise (Disjoint on fun i => Ioo (p i) (p i+h*τ)))
    (hl : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, p i+h*τ ≤ 1)
    (hf : ∀ i ∈ s, ∀ x ∈ Icc (p i) (p i+h*τ), ∀ y ∈ Icc (p i) (p i+h*τ),
      |f x-f y| ≤ T*|x-y|) :
    Tiles f s p (fun i => p i+h*τ) h L τ (T*τ) := by
  refine ⟨ico (fun _ _ _ _ hij => hd hij),hl,hr,?_,?_⟩
  · intro i _
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hτ hh
  intro i hi
  left
  refine ⟨by linarith only,?_⟩
  intro x hx y hy
  have hxy : |x-y| ≤ h*τ := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  exact (hf i hi x hx y hy).trans ((mul_le_mul_of_nonneg_left hxy hT).trans_eq (by ring))

/-- Distinct bins touching at least one closed tile. -/
def count (D : Bins) (s : Finset ι) (p q : ι → ℝ) : ℝ := (meeting D s p q).card

/-- Sum of the individual counts, with multiplicity across tiles. -/
def total (D : Bins) (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, count D {i} p q

theorem count_le (hd : Valid w D) (hw : 0 < w) (s : Finset ι) (p q : ι → ℝ) :
    count D s p q ≤ 1/w := by
  have hlen : ∑ e ∈ D, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hd.1 (intervalIntegrable_const (c := (1:ℝ)))
  refine (Nat.cast_le.mpr (Finset.card_le_card (show meeting D s p q ⊆ D from
    Finset.filter_subset _ _))).trans ((le_div_iff₀ hw).mpr ?_)
  calc
    _ = ∑ _ ∈ D, w := by simp
    _ ≤ ∑ e ∈ D, (e.2-e.1) := Finset.sum_le_sum hd.2
    _ = 1 := hlen

/-- There are at most two edge bins per tile. Complete bins are counted
at most once, even when the selected tiles are adjacent. -/
theorem total_le (hd : Valid w D)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i))) :
    total D s p q ≤ count D s p q + 2*s.card := by
  have hsub : complete D s p q ⊆ meeting D s p q := by
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hd',hl,hr⟩ := Finset.mem_filter.mp he
    have h := (hd.1.proper e hd').2.1.le
    exact Finset.mem_filter.mpr ⟨hd',i,hi,h.trans hr,hl.trans h⟩
  calc
    _ ≤ ∑ i ∈ s, (((insideBins D (p i) (q i)).card : ℝ) + 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := meeting_card hd ({i} : Finset ι) p q
      simp only [complete,Finset.singleton_biUnion,Finset.card_singleton,mul_one] at h
      unfold count
      exact_mod_cast h
    _ = ((complete D s p q).card : ℝ) + 2*s.card := by
      rw [Finset.sum_add_distrib,card_complete hd hs,Nat.cast_sum,
        Finset.sum_const,nsmul_eq_mul,mul_comm (2:ℝ)]
    _ ≤ _ := add_le_add_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) _

/-- The coefficient is 12 times the tile budget 4 + 44 M² A/b. -/
def factor (b A M : ℝ) := ShapeAbsorb.K (ShapeSparse.budget b A M)

/-- m is the sum of marginal failure probabilities. The edge charge J
is zero for distinct bins and two for counts with multiplicity. -/
def bound (b A M w L e g₀ J m : ℝ) :=
  (factor b A M + J)*m + factor b A M*(g₀/L) + e/w

theorem controlled_count {X : Fin n → ℝ} {r : ℝ} (hL : 0 ≤ L)
    (hc : Controlled f X D s p q b A M h L r) :
    count D s p q ≤ factor b A M*(s.card+r/L) := by
  have h₀ : 0 ≤ ∑ e ∈ shorts (meeting D s p q) (h/L^6), square (densLaw f) X e :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hL) h₀)) hc.2

/-- One common exception and one common integrable excess, before
choosing the fit, the physical tiles or their local failures. -/
structure Ready (ι : Type*) (μ : Measure (Fin n → ℝ)) (f : ℝ → ℝ)
    (w h L α b A M e g₀ : ℝ) : Prop where
  width : 0 < w
  level : 100 ≤ L
  budget_le : 1 ≤ ShapeSparse.budget b A M
  packed : ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ μ.real E ≤ e ∧
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R μ ∧ (∫ X, R X ∂μ) ≤ g₀ ∧
    ∀ᵐ X ∂μ, X ∉ E → ∀ {z : ℝ} {D : Bins}, z ∈ Icc (98/100*L) (2*L) →
      NearMax w 1 (criterion α z X) D →
      ∀ {s : Finset ι} {p q : ι → ℝ}, Tiles f s p q h L A M →
        Controlled f X D s p q b A M h L (R X)

section Limits
variable {ι' : Type*} {u : Filter ι'} {N : ι' → ℕ} {V H W : ι' → ℝ}

theorem uniform (reg : Regime u N V H W) (hf : Dens f g) (hs : Slopes f b U)
    (hb : 0 < b) (hu : b ≤ U) (ha : 0 ≤ α) (A M : ℝ) (hA : 0 ≤ A)
    (k j : ℕ) (ι : Type*) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, Ready ι (iidLaw (densLaw f) (N i)) f (W i) (H i) (V i)
      α b A M (C/(N i:ℝ)^k) (C/(H i * V i^(j+1))) := by
  obtain ⟨C,hC,hready⟩ := ShapeSparse.uniform reg hf hs hb hu ha A M hA k j ι
  refine ⟨C,hC,?_⟩
  filter_upwards [reg.pos_w,reg.level.eventually (eventually_ge_atTop 100),hready]
    with i hw hL hi
  obtain ⟨E,he,hp,R,hr,hr',hint,hg⟩ := hi
  refine ⟨hw,hL,budget_ge hb hA M,E,he,hp,R,hr,hr',hint,?_⟩
  filter_upwards [hg] with X hX hx using (hX hx).2


theorem uniform_data (reg : Regime u N V H W) (hf : H1Density f)
    (hs : Slopes (ext f) b U) (hb : 0 < b) (hu : b ≤ U) (ha : 0 ≤ α)
    (A M : ℝ) (hA : 0 ≤ A) (k j : ℕ) (ι : Type*) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, Ready ι (iidLaw (densLaw f) (N i)) (ext f) (W i) (H i) (V i)
      α b A M (C/(N i:ℝ)^k) (C/(H i * V i^(j+1))) := by
  simpa only [hf.law_ext] using uniform reg hf.dens hs hb hu ha A M hA k j ι
end Limits


variable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {fit : (Fin n → ℝ) → Bins} {S : (Fin n → ℝ) → Finset ι}
    {Y : (Fin n → ℝ) → ℝ} {F : ι → Set (Fin n → ℝ)}

/-- Selection by the actual local failures. One may also supply a
smaller sample-dependent subfamily to the expectation theorem. -/
def failed (s : Finset ι) (F : ι → Set (Fin n → ℝ)) (X : Fin n → ℝ) : Finset ι := by
  classical
  exact s.filter fun i => X ∈ F i

@[simp] theorem mem_failed {X : Fin n → ℝ} {i : ι} :
    i ∈ failed s F X ↔ i ∈ s ∧ X ∈ F i := by
  classical
  exact Finset.mem_filter

namespace Ready
variable (rd : Ready ι μ f w h L α b A M e g₀)
include rd

/-- An integrable envelope exists even for a nonmeasurable choice of
tiles and fit. The indicator of the global height exception is charged
once, at most 1/w, independently of the number of failed tiles. -/
theorem envelope (tiles : Tiles f s p q h L A M) (hz : z ∈ Icc (98/100*L) (2*L))
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α z X) (fit X))
    (hsel : ∀ᵐ X ∂μ, S X ⊆ s ∧ ∀ i ∈ S X, X ∈ F i) (hJ : 0 ≤ J) :
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z μ ∧
      (∫ X, Z X ∂μ) ≤ bound b A M w L e g₀ J (∑ i ∈ s, μ.real (F i)) ∧
      ∀ᵐ X ∂μ, count (fit X) (S X) p q + J*(S X).card ≤ Z X := by
  obtain ⟨E,hE,hP,R,hr,hi,hG,hgood⟩ := rd.packed
  obtain ⟨N,hN,hcard,hmean⟩ := ShapeAbsorb.card_envelope s F hsel
  let K := factor b A M
  have hk : 0 < K := ShapeAbsorb.K_pos rd.budget_le
  have hL : 0 < L := by linarith only [rd.level]
  have he : Integrable (E.indicator (1 : (Fin n → ℝ) → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hE
  have hn := hN.const_mul (K+J)
  have hg := (hi.div_const L).const_mul K
  have hb := he.div_const w
  refine ⟨fun X => (K+J)*N X + K*(R X/L) + E.indicator (1 : (Fin n → ℝ) → ℝ) X/w,
    (hn.add hg).add hb,?_,?_⟩
  · have hng : Integrable (fun X => (K+J)*N X + K*(R X/L)) μ := hn.add hg
    rw [integral_add hng hb,integral_add hn hg,integral_const_mul,
      integral_const_mul,integral_div,integral_div,integral_indicator_one hE,hmean]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hG hL.le) hk.le))
      (div_le_div_of_nonneg_right hP rd.width.le)
  filter_upwards [hfit,hsel,hcard,hgood] with X hd hs hc hx
  have hcharge : count (fit X) (S X) p q ≤
      K*((S X).card+R X/L) + E.indicator (1 : (Fin n → ℝ) → ℝ) X/w := by
    by_cases h : X ∈ E
    · rw [indicator_of_mem h,Pi.one_apply]
      have := hr X
      exact (count_le hd.valid rd.width ..).trans (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem h,zero_div,add_zero]
    exact controlled_count hL.le (hx h hz hd (restrict_tiles tiles hs.1))
  linarith only [hcharge,mul_le_mul_of_nonneg_left hc (add_nonneg hk.le hJ)]

/-- The observable can be signed. Neither the counting function nor the
choice of bins has to be measurable. -/
theorem expected (tiles : Tiles f s p q h L A M) (hz : z ∈ Icc (98/100*L) (2*L))
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α z X) (fit X))
    (hsel : ∀ᵐ X ∂μ, S X ⊆ s ∧ ∀ i ∈ S X, X ∈ F i)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hm : AEMeasurable Y μ)
    (hy : ∀ᵐ X ∂μ, |Y X| ≤ c*(count (fit X) (S X) p q + J*(S X).card)) :
    Integrable Y μ ∧ (∫ X, |Y X| ∂μ) ≤
      c*bound b A M w L e g₀ J (∑ i ∈ s, μ.real (F i)) := by
  obtain ⟨Z,hi,hmean,hZ⟩ := rd.envelope tiles hz hfit hsel hJ
  have hb : ∀ᵐ X ∂μ, |Y X| ≤ c*Z X := by
    filter_upwards [hy,hZ] with X hx hX using hx.trans (mul_le_mul_of_nonneg_left hX hc)
  have hI := (hi.const_mul c).mono' hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hI,(integral_mono_ae hI.abs (hi.const_mul c) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hmean hc

theorem distinct (tiles : Tiles f s p q h L A M) (hz : z ∈ Icc (98/100*L) (2*L))
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α z X) (fit X))
    (hc : 0 ≤ c) (hm : AEMeasurable Y μ)
    (hy : ∀ᵐ X ∂μ, |Y X| ≤ c*count (fit X) (failed s F X) p q) :
    Integrable Y μ ∧ (∫ X, |Y X| ∂μ) ≤
      c*bound b A M w L e g₀ 0 (∑ i ∈ s, μ.real (F i)) := by
  refine rd.expected (S := failed s F) tiles hz hfit ?_ le_rfl hc hm ?_
  · exact Eventually.of_forall fun _ =>
      ⟨fun _ h => (mem_failed.mp h).1,fun _ h => (mem_failed.mp h).2⟩
  simpa only [zero_mul,add_zero] using hy

theorem per_tile (tiles : Tiles f s p q h L A M) (hz : z ∈ Icc (98/100*L) (2*L))
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α z X) (fit X))
    (hc : 0 ≤ c) (hm : AEMeasurable Y μ)
    (hy : ∀ᵐ X ∂μ, |Y X| ≤ c*total (fit X) (failed s F X) p q) :
    Integrable Y μ ∧ (∫ X, |Y X| ∂μ) ≤
      c*bound b A M w L e g₀ 2 (∑ i ∈ s, μ.real (F i)) := by
  have hs (X) : failed s F X ⊆ s := fun _ h => (mem_failed.mp h).1
  refine rd.expected (S := failed s F) tiles hz hfit
    (Eventually.of_forall fun X => ⟨hs X,fun _ h => (mem_failed.mp h).2⟩)
    (by norm_num) hc hm ?_
  filter_upwards [hy,hfit] with X hx hd
  exact hx.trans (mul_le_mul_of_nonneg_left
    (total_le hd.valid (restrict_tiles tiles (hs X)).disjoint) hc)

end Ready

end OracleCount.Penalised.Extreme.Fast.RawSparse
