module

public import H1Counts.Few
public import Count.BlockLaw

/-! Buffered blocks whose robust crossings avoid a prescribed small set. The
set may change from block to block, all constants are common. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical NNReal
noncomputable section
@[expose] public section
namespace OracleCount

/-- Every small curve has many robust crossings outside D. -/
def GoodOff (η β ε : ℝ) (D : Set ℝ) (s : Finset ℝ) : Prop :=
  (∀ t ∈ Icc (0:ℝ) 1, |postState ε s t| ≤ 129) ∧
    ∀ u, HasEnergyOn u 0 1 (η^2) → (∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ η) →
      β / ε ≤ (((crossings ε β s u).filter (· ∉ D)).card : ℝ)

theorem GoodOff.good {η β ε : ℝ} {D : Set ℝ} {s : Finset ℝ} (h : GoodOff η β ε D s) :
    GoodCrossings η β ε s :=
  ⟨h.1, fun u hu ha => (h.2 u hu ha).trans
    (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))⟩

theorem crossings_anti {ε β β' : ℝ} (he : 0 < ε) (h : β' ≤ β) (s : Finset ℝ) (u : ℝ → ℝ) :
    crossings ε β s u ⊆ crossings ε β' s u := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
  have := mul_le_mul_of_nonneg_right h he.le
  exact Finset.mem_filter.mpr ⟨h1, by linarith, by linarith⟩

/-- An admissible exceptional set for a window. -/
structure SmallSet (D : Set ℝ) (δ : ℝ) : Prop where
  meas : MeasurableSet D
  weight : Weight (ind D)
  small : volume.real (D ∩ Ico 0 1) ≤ δ

universe w

theorem crossings_off :
    ∃ η β δ ε₀ : ℝ, 0 < η ∧ 0 < β ∧ 0 < δ ∧ 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ε : ℝ} {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∀ D : Set ℝ, SmallSet D δ →
    ∃ G : Set Ω, MeasurableSet G ∧ 1/1024 ≤ P.real G ∧ ∀ w ∈ G, GoodOff η β ε D (τ w) := by
  obtain ⟨η₁, β₁, ε₁, hη₁, hβ₁, hε₁, h₁⟩ := robust_crossings.{w}
  let b := min β₁ (1/2)
  have hb : 0 < b := by positivity
  obtain ⟨η₂, δ, ε₂, hη₂, hδ, hε₂, h₂⟩ := few_crossings.{w} hb (min_le_right _ _) (half_pos hb)
    (by norm_num : (0:ℝ) < 1/1024)
  refine ⟨min η₁ η₂, b/2, δ, min ε₁ ε₂, by positivity, by positivity, hδ, by positivity, ?_⟩
  intro Ω _ P _ ε τ h hs D hD
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp hs
  have he := h.positive
  obtain ⟨G, hG, hp, hg⟩ := h₁ h he₁
  obtain ⟨F, hF, hq, hf⟩ := h₂ h he₂ D hD.meas hD.weight hD.small
  refine ⟨G ∩ F, hG.inter hF, ?_, ?_⟩
  · have h3 := measureReal_union_le (μ := P) (G ∩ F) Fᶜ
    have h4 : P.real G ≤ P.real (G ∩ F ∪ Fᶜ) := measureReal_mono (by
      intro x hx; by_cases h : x ∈ F
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h)
    linarith
  · rintro w ⟨hwG, hwF⟩
    obtain ⟨h3, h4⟩ := hg w hwG
    refine ⟨h3, fun u hu ha => ?_⟩
    have mono (η' : ℝ) (h0 : 0 < η') (h : min η₁ η₂ ≤ η') : HasEnergyOn u 0 1 (η'^2) :=
      hu.mono le_rfl le_rfl (pow_le_pow_left₀ (by positivity) h 2)
    have h5 := h4 u (mono _ hη₁ (min_le_left _ _)) (fun t ht => (ha t ht).trans (min_le_left _ _))
    have h6 := hf w hwF u (mono _ hη₂ (min_le_right _ _))
      (fun t ht => (ha t ht).trans (min_le_right _ _))
    let C := crossings ε b (τ w) u
    have h7 : ((crossings ε β₁ (τ w) u).card : ℝ) ≤ C.card := by
      exact_mod_cast Finset.card_le_card (crossings_anti he (min_le_left _ _) _ _)
    have h8 : ((C.filter (· ∈ D)).card : ℝ) + (C.filter (· ∉ D)).card = C.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := C) (· ∈ D)
    have h9 : ((C.filter (· ∉ D)).card : ℝ) ≤
        ((crossings ε (b/2) (τ w) u).filter (· ∉ D)).card := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (crossings_anti he (by linarith) _ _))
    have h10 : b/ε ≤ β₁/ε := div_le_div_of_nonneg_right (min_le_left _ _) he.le
    have h11 : b/ε = b/2/ε + b/2/ε := by ring
    linarith

def CoreOff (n : ℕ) (T p d η β : ℝ) (D : Set ℝ) (w : Batch) : Prop :=
  GoodOff η β (1/√((n:ℝ)*(d/T))) D (windowJumps (p/T) (d/T) w)

/-- Constants η, β, δ first, then any block length d. -/
theorem core_off : ∃ η β δ : ℝ, 0 < η ∧ 0 < β ∧ 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
    ∃ N : ℝ, ∀ (n : ℕ) (T p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ p → p+d ≤ T →
    ∀ D : Set ℝ, SmallSet D δ →
    ∃ E : Set Batch, MeasurableSet[regionField (zone T p (p+d))] E ∧
      1/1024 ≤ (batchLaw n).real E ∧ ∀ w ∈ E, CoreOff n T p d η β D w ∧
        |batchZ n T w (p+d) - batchZ n T w p| ≤ 129 := by
  obtain ⟨η,β,δ,ε,hη,hβ,hδ,hε,hcross⟩ := crossings_off.{0}
  refine ⟨η,β,δ,hη,hβ,hδ,?_⟩
  intro d hd hd1
  refine ⟨(1 + 1/ε)/√d,?_⟩
  intro n T p hT1 hN hn hp hpt D hD
  have hT : 0 < T := by linarith
  have H := (div_le_iff₀ (sqrt_pos.mpr hd)).mp hN
  have h1 : 1 ≤ T*√d := by linarith [show 0 < 1/ε by positivity]
  have h2 : 1/ε < T*√d := by linarith
  let e := 1/√((n:ℝ)*(d/T))
  have he : 0 < e := by unfold e; rw [block_sqrt hT hn]; positivity
  have he1 : e ≤ 1 := by unfold e; rw [block_sqrt hT hn]; exact (div_le_one (by positivity)).mpr h1
  have he2 : e < ε := by
    unfold e
    rw [block_sqrt hT hn,div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hε).mp h2
  have hr : ((n:ℝ≥0):ℝ)*(d/T) = 1/e^2 := by
    unfold e
    rw [NNReal.coe_natCast,one_div,one_div,inv_pow,inv_inv,
      sq_sqrt (by positivity : 0 ≤ (n:ℝ)*(d/T))]
  have hb := div_pos hd hT
  let P := batchLaw n
  have hle := windowField_le (a := p/T) hb
  have hm := window_mesh_laws n (by positivity : 0 ≤ p/T) hb
    (by rw [← add_div]; exact (div_le_one hT).mpr hpt) he he1 hr
  have ht := hm.trim hle (fun _ _ h => windowJumps_mem hb h) (windowField_cells _ _)
  have hp : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField _ _)), measure_univ]
  obtain ⟨E, hg, hprob, hE⟩ :=
    @hcross Batch (windowField (p/T) (d/T)) (P.trim hle) hp e (windowJumps (p/T) (d/T)) ht he2 D hD
  rw [measureReal_def, trim_measurableSet_eq hle hg] at hprob
  have hm' : MeasurableSet[regionField (zone T p (p+d))] E := by
    rw [zone,add_div]
    exact window_region _ hb _ hg
  refine ⟨E ∩ {w | Function.Injective w.2},hm'.inter (region_simple _),?_,?_⟩
  · refine hprob.trans_eq (measureReal_congr ?_)
    filter_upwards [poissonSample_injective (μ := uniformTime) n] with w hw
    simp [hw]
  · rintro w ⟨hw,hi⟩
    have hg : CoreOff n T p d η β D w := hE w hw
    exact ⟨hg, CoreEvent.endpoint (η := η) (β := β) hg.good hi hT hn hd hd1⟩

/-- The block event with any central event of probability at least h. -/
theorem block_with (h : ℝ) (hh0 : 0 < h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L d γ η β : ℝ, 0 < L → 0 < d → 0 < γ →
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T R p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ)=T^3 →
      0 < R → 0 ≤ p-4*L-R → p+2*d+4*L+R ≤ T →
    ∀ E : Set Batch, MeasurableSet[regionField (zone T p (p+d))] E → h ≤ (batchLaw n).real E →
      (∀ w ∈ E, CoreEvent n T p d η β w ∧ |batchZ n T w (p+d) - batchZ n T w p| ≤ 129) →
      ZoneSuccess n T (p-4*L-R) (p+2*d+4*L+R) q
        (fun w => LocalBlock n T A L d γ η β R p w ∧ w ∈ E) := by
  obtain ⟨A,hA,hguard⟩ := zone_guard
  refine ⟨A,hA,?_⟩
  rintro L d γ η β hL hd hγ
  obtain ⟨r,N₂,hr,hret⟩ := return_tube hd (by positivity : 0 < γ/4)
    (by norm_num : (0:ℝ) < 129) hh0
  obtain ⟨s,N₃,hs,hbefore⟩ := linear_tube (by positivity : 0 < 4*L)
    (by positivity : 0 < γ/8) zero_lt_one
  obtain ⟨u,N₄,hu,hafter⟩ := linear_tube (by positivity : 0 < 4*L)
    (by positivity : 0 < γ/4) zero_lt_one
  refine ⟨1/2*s*r*u*(1/2),max N₂ (max N₃ N₄),by positivity,?_⟩
  intro n T R p hT1 hN hn hR hl hh E hm hp hE
  simp only [max_le_iff] at hN
  have ht : 0 < T := by linarith
  have h₁ : ZoneSuccess n T (p-4*L-R) (p-4*L) (1/2) (fun w =>
      ∀ t ∈ Icc (p-4*L-R) (p-4*L), |batchZ n T w t - batchZ n T w (p-4*L)| ≤
        A + |t-(p-4*L)|) :=
    hguard n T _ _ _ hT1 hn hl (by linarith) (by linarith) ⟨by linarith,le_rfl⟩
  have h₂ : ZoneSuccess n T (p-4*L) p s (fun w =>
      LinearTube (batchZ n T w) (p-4*L) (4*L) 0 (γ/8)) := by
    have h := hbefore n T (p-4*L) 0 hT1 hN.2.1 hn (by linarith) (by linarith) (by norm_num)
    rw [sub_add_cancel] at h
    exact h
  have h₃ : ZoneSuccess n T p (p+2*d) r (fun w => w ∈ E ∧
      LinearTube (batchZ n T w) (p+d) d (batchZ n T w p - batchZ n T w (p+d)) (γ/4)) :=
    hret n T p hT1 hN.1 hn (by linarith) (by linarith) E hm hp (fun w hw => (hE w hw).2)
  have h₄ : ZoneSuccess n T (p+2*d) (p+2*d+4*L) u (fun w =>
      LinearTube (batchZ n T w) (p+2*d) (4*L) 0 (γ/4)) :=
    hafter n T _ _ hT1 hN.2.2 hn (by linarith) (by linarith) (by norm_num)
  have h₅ : ZoneSuccess n T (p+2*d+4*L) (p+2*d+4*L+R) (1/2) (fun w =>
      ∀ t ∈ Icc (p+2*d+4*L) (p+2*d+4*L+R),
        |batchZ n T w t - batchZ n T w (p+2*d+4*L)| ≤ A + |t-(p+2*d+4*L)|) :=
    hguard n T _ _ _ hT1 hn (by linarith) (by linarith) hh ⟨le_rfl,by linarith⟩
  have b₂ := h₁.append h₂ ht (by linarith) (by linarith) (by norm_num)
  have b₃ := b₂.append h₃ ht (by linarith) (by linarith) (by positivity)
  have b₄ := b₃.append h₄ ht (by linarith) (by linarith) (by positivity)
  obtain ⟨F,hF,hq,hB⟩ := b₄.append h₅ ht (by linarith) (by linarith) (by positivity)
  refine ⟨F,hF,hq,?_⟩
  intro w hw
  obtain ⟨⟨⟨⟨g₁,b⟩,e,z⟩,a⟩,g₂⟩ := hB w hw
  exact ⟨⟨by linarith,by linarith,b,(hE w e).1,z,a,g₁,g₂⟩,e⟩

/-- A buffered block whose crossings avoid D. Here D may depend on p. -/
theorem block_off : ∃ A η β δ : ℝ, 0 ≤ A ∧ 0 < η ∧ 0 < β ∧ 0 < δ ∧
    ∀ L d γ : ℝ, 0 < L → 0 < d → d ≤ 1 → 0 < γ →
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T R p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ)=T^3 →
      0 < R → 0 ≤ p-4*L-R → p+2*d+4*L+R ≤ T → ∀ D : Set ℝ, SmallSet D δ →
      ZoneSuccess n T (p-4*L-R) (p+2*d+4*L+R) q
        (fun w => LocalBlock n T A L d γ η β R p w ∧ CoreOff n T p d η β D w) := by
  obtain ⟨η, β, δ, hη, hβ, hδ, hcore⟩ := core_off
  obtain ⟨A, hA, hblock⟩ := block_with (1/1024) (by norm_num)
  refine ⟨A, η, β, δ, hA, hη, hβ, hδ, ?_⟩
  intro L d γ hL hd hd1 hγ
  obtain ⟨N₁, h₁⟩ := hcore d hd hd1
  obtain ⟨q, N₂, hq, h₂⟩ := hblock L d γ η β hL hd hγ
  refine ⟨q, max N₁ N₂, hq, ?_⟩
  intro n T R p hT hN hn hR hl hr D hD
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.mp hN
  obtain ⟨E, hE, hp, hE'⟩ := h₁ n T p hT hN₁ hn (by linarith) (by linarith) D hD
  obtain ⟨F, hF, hF1, hF2⟩ := h₂ n T R p hT hN₂ hn hR hl hr E hE hp
    (fun w hw => ⟨(hE' w hw).1.good, (hE' w hw).2⟩)
  exact ⟨F, hF, hF1, fun w hw => ⟨(hF2 w hw).1, (hE' w (hF2 w hw).2).1⟩⟩

end OracleCount
