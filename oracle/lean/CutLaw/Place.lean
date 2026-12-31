module
public import CutLaw.Peak
public import FactorFour.Top
import Mathlib.Tactic

/-! The place of the highest point is measurable, and nearly best displacements in the Gaussian
experiment have it as their limit in law. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HistogramAIC.Linear Information
variable {k n : ℕ} {w η a m : ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ}

theorem tame_mono {D D' d : ℝ} {p : Paths k} (h : Tame P η d D p) (hD : D ≤ D') :
    Tame P η d D' p := ⟨h.1.trans hD,fun a h' h1 h2 => (h.2 a h' h1 h2).trans (by linarith)⟩

/-- There is a measurable choice of the highest point. -/
theorem exists_place (hf : Density P.f) (hη : Room k w P.s η) {c : ℝ} (hcoer : Coercive P w c)
    (hj : ∀ j, j ≠ 0 → j ≠ Fin.last k → P.coef j ≠ 0) (hQ : Approx P Q) (hc : Continuous Q)
    {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d) (ht : ∀ᵐ p ∂paths k, Tame P η d (E p) p) :
    ∃ U : Paths k → Fin (k+1) → ℝ, Measurable U ∧ ∀ᵐ p ∂paths k,
      IsPeak (limitValue P Q p) (U p) := by
  classical
  have hpk := ae_peak hf hj hQ hc hη.pos hd ht
  have : Nonempty (Loc k η) := ⟨zeroLoc hη.pos.le⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Loc k η)
  let G : ℕ → Paths k → ℕ → Prop := fun n p i => ∀ l,
    payoff P n p (disp (e l)) ≤ payoff P n p (disp (e i)) + 1/((n:ℝ)+1)
  have hG (n i) : MeasurableSet {p | G n p i} := by
    unfold G
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le (payoff_meas _ _)
      ((payoff_meas _ _).add_const _)
  let H : ℕ → Paths k → ℕ → Prop := fun n p i => G n p i ∨ ∀ l, ¬ G n p l
  have hH (n p) : ∃ i, H n p i := by
    by_cases h : ∃ i, G n p i
    · exact h.imp fun i hi => Or.inl hi
    · push Not at h; exact ⟨0,Or.inr h⟩
  let V : ℕ → Paths k → Fin (k+1) → ℝ := fun n p => (n:ℝ) • disp (e (Nat.find (hH n p)))
  have hV (n) : Measurable (V n) := by
    refine (measurable_from_nat (f := fun i => (n:ℝ) • disp (e i))).comp
      (measurable_find (hH n) fun i => ?_)
    refine (hG n i).union (s₂ := {p | ∀ l, ¬ G n p l}) ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun l => (hG n l).compl
  let U : Paths k → Fin (k+1) → ℝ := fun p =>
    if h : ∃ u, IsPeak (limitValue P Q p) u then h.choose else 0
  have hU : ∀ᵐ p ∂paths k, IsPeak (limitValue P Q p) (U p) := by
    filter_upwards [hpk] with p hp
    unfold U; rw [dite_eq_left hp]; exact hp.choose_spec
  have hlim : ∀ᵐ p ∂paths k, Tendsto (fun n => V n p) atTop (𝓝 (U p)) := by
    filter_upwards [hU,ht] with p h1 h2
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hs⟩ := stable hf hQ hc hη.pos hd h2 h1 (half_pos hε)
    have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,hz.eventually_lt_const hδ] with n h3 h4
    have hex : ∃ i, G n p i := by
      have hbd := h2.bdd hd n
      obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup
        (show window P η n p - 1/((n:ℝ)+1) < ⨆ x : Loc k η, payoff P n p (disp x) from
          sub_lt_self _ (by positivity))
      obtain ⟨i,rfl⟩ := he x
      refine ⟨i,fun l => ?_⟩
      have := le_ciSup hbd (e l)
      change _ ≤ window P η n p at this
      linarith
    have hf : G n p (Nat.find (hH n p)) := (Nat.find_spec (hH n p)).resolve_right
      fun h => hex.elim fun i hi => h i hi
    refine (dist_eq_norm _ _).trans_lt ((h3 _ fun h' => ?_).1.trans_lt (half_lt_self hε))
    obtain ⟨l,rfl⟩ := he h'
    have h5 := hf l
    have h6 : 0 ≤ excess P (P.s + disp (e l)) :=
      (mul_nonneg hcoer.1.le (sq_nonneg _)).trans (hcoer.2 _ (hη.mem _ (e l).2.1 (e l).2.2))
    have h7 : 0 ≤ δ * ((n:ℝ)^2 * excess P (P.s + disp (e l))) := by positivity
    linarith
  have hm : AEMeasurable U (paths k) :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hV n).aemeasurable) hlim
  refine ⟨hm.mk U,hm.measurable_mk,?_⟩
  filter_upwards [hU,hm.ae_eq_mk] with p h1 h2
  rwa [← h2]

/-- Displacement h is best up to δ for the field v. -/
def Near (P : Problem k) (hw : 0 < w) (hη : Room k w P.s η) (m δ : ℝ) (v : Spot P.s η → ℝ)
    (h : Loc k η) : Prop := ∀ h', net P hw hη m (1+δ) v h' ≤ net P hw hη m 1 v h + δ

/-- Some nearly best displacement, together with its value, lies in F. -/
def Hits (P : Problem k) (hw : 0 < w) (hη : Room k w P.s η) (F : Set ((Fin (k+1) → ℝ) × ℝ))
    (m δ : ℝ) : Set (Spot P.s η → ℝ) :=
  {v | ∃ h : Loc k η, (m • disp h,net P hw hη m 1 v h) ∈ F ∧ Near P hw hη m δ v h}

theorem hits_meas (hw : 0 < w) (hη : Room k w P.s η) {F : Set ((Fin (k+1) → ℝ) × ℝ)}
    (hF : IsClosed F) (m δ : ℝ) : MeasurableSet (Hits P hw hη F m δ) := by
  unfold Hits
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun h => MeasurableSet.inter
    (s₁ := {v | (m • disp h,net P hw hη m 1 v h) ∈ F}) (s₂ := {v | Near P hw hη m δ v h}) ?_ ?_
  · exact (measurable_const.prodMk (net_meas hw hη m 1 h)) hF.measurableSet
  · change MeasurableSet {v | ∀ h', _}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun h' => measurableSet_le (net_meas hw hη _ _ _)
      ((net_meas hw hη _ _ _).add_const _)

theorem net_split (hw : 0 < w) (hη : Room k w P.s η) (m δ : ℝ) (v : Spot P.s η → ℝ)
    (h : Loc k η) : net P hw hη m (1+δ) v h =
      net P hw hη m 1 v h - δ * (m^2 * excess P (P.s + disp h)) := by unfold net; ring

theorem net_one (hw : 0 < w) (hη : Room k w P.s η) (m : ℝ) (p : Paths k) (h : Loc k η) :
    net P hw hη m 1 (pathField P.f P.s η m 1 p) h = payoff P m p (disp h) := by
  have := net_path (P := P) hw hη one_pos m p h
  simpa [shrink] using this

/-- In the Gaussian experiment nearly best displacements lie in F, up to a small probability, only
if the highest point of the limit process lies near F. -/
theorem hits_limit (hf : Density P.f) (hw : 0 < w) (hη : Room k w P.s η) {c : ℝ}
    (hcoer : Coercive P w c) (hQ : Approx P Q) (hc : Continuous Q)
    {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d) (ht : ∀ᵐ p ∂paths k, Tame P η d (E p) p)
    {U : Paths k → Fin (k+1) → ℝ} (hU : ∀ᵐ p ∂paths k, IsPeak (limitValue P Q p) (U p))
    {F : Set ((Fin (k+1) → ℝ) × ℝ)} (hF : IsClosed F) {ε : ℝ} (hε : 0 < ε) {b : ℝ≥0∞}
    (hb : paths k {p | (U p,limitValue P Q p (U p)) ∈ Metric.cthickening ε F} < b) :
    ∃ δ > 0, ∀ᶠ n in atTop, (paths k) ((pathField P.f P.s η (widthScale n) 1) ⁻¹'
      Hits P hw hη F (widthScale n) δ) < b := by
  let A : ℕ → ℕ → Set (Paths k) := fun j n => (pathField P.f P.s η (widthScale n) 1) ⁻¹'
      Hits P hw hη F (widthScale n) (1/((j:ℝ)+1))
  have hA (j n) : MeasurableSet (A j n) := pathField_meas _ _ (hits_meas hw hη hF _ _)
  let C : ℕ → Set (Paths k) := fun j => ⋃ n : ℕ, ⋃ _ : j ≤ n, A j n
  have hC (j) : MeasurableSet (C j) := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hA j n
  have hex (m : ℝ) (h : Loc k η) : 0 ≤ m^2 * excess P (P.s + disp h) :=
    mul_nonneg (sq_nonneg _) ((mul_nonneg hcoer.1.le (sq_nonneg _)).trans
      (hcoer.2 _ (hη.mem _ h.2.1 h.2.2)))
  have hmono (m : ℝ) (v : Spot P.s η → ℝ) (h : Loc k η) {δ δ' : ℝ} (hδ : δ ≤ δ')
      (hn : Near P hw hη m δ v h) : Near P hw hη m δ' v h := fun h' => by
    have h1 := hn h'
    rw [net_split] at h1 ⊢
    linarith [mul_le_mul_of_nonneg_right hδ (hex m h')]
  have hanti : Antitone C := fun i j hij => by
    refine iUnion_mono fun n => iUnion_subset fun hn => ?_
    refine subset_iUnion_of_subset (hij.trans hn) ?_
    rintro p ⟨h,h1,h2⟩
    refine ⟨h,h1,hmono _ _ _ ?_ h2⟩
    exact one_div_le_one_div_of_le (by positivity) (by have : (i:ℝ) ≤ j := by exact_mod_cast hij
                                                       linarith)
  have hsub : (⋂ j, C j) ≤ᵐ[paths k] {p | (U p,limitValue P Q p (U p)) ∈ Metric.cthickening ε F} := by
    filter_upwards [ht,hU] with p h1 h2 hp
    obtain ⟨δ,hδ,hs⟩ := stable hf hQ hc hη.pos hd h1 h2 hε
    have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((scale_top.eventually hs).and (hz.eventually_lt_const hδ))
    have hp' := mem_iInter.mp hp N
    simp only [C,mem_iUnion] at hp'
    obtain ⟨n,hn,h,h3,h4⟩ := hp'
    have h5 := (hN n hn).1 h fun h' => by
      have := hmono _ _ _ (hN N le_rfl).2.le h4 h'
      rwa [net_split,net_one,net_one] at this
    rw [net_one] at h3
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ h3 ?_
    rw [dist_comm,Prod.dist_eq]
    exact max_le (by rw [dist_eq_norm]; exact h5.1) (by rw [Real.dist_eq]; exact h5.2)
  have hlim := tendsto_measure_iInter_atTop (μ := paths k) (fun j => (hC j).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩
  obtain ⟨j,hj⟩ := (hlim.eventually_lt_const ((measure_mono_ae hsub).trans_lt hb)).exists
  refine ⟨1/((j:ℝ)+1),by positivity,eventually_atTop.mpr ⟨j,fun n hn => ?_⟩⟩
  exact (measure_mono (subset_iUnion₂_of_subset n hn subset_rfl)).trans_lt hj

end OracleCount.FactorFour.CutLaw
