module
public import Penalised.FastScanBinomial
public import Penalised.FastScanGood
public import Penalised.FastScanWindowLaw
import Mathlib.Tactic

/-! Pool the physical experiments over a tile's label slices. An exceptional
sample event can be kept separate from the count and coupling errors. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanPooled

open MeasureTheory Filter Set Real GeneralPilot HaarRisk
open ScanPhysical ScanSlice ScanDensityClock ScanHungarian ScanTransfer ScanPower
open OracleCount.Penalised.Local

variable {n : ℕ} {A : Finset (Fin n)} {f D : ℝ → ℝ} {y h τ σ C c L : ℝ}
  {P : Measure (Input A.card)} {a b ε δ : ℝ}

/-- The same threshold in L applies simultaneously to all physical tiles. -/
structure Ready (L : ℝ) : Prop where
  large : 1 < L
  failure : ∀ {m : ℕ} {τ C c d : ℝ} {G : ScanClock.Weight} {μ : Measure (Input m)},
    Experiment G τ C c μ → 0 < τ → 0 < c → d = 1/L^3 → ∀ hp : 0 < d,
    μ.real (ScanGood.fail hp m τ C L (6*log L/c)) ≤ (C+10*τ+12)/L^6

theorem eventually_ready : ∀ᶠ L : ℝ in atTop, Ready L := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), ScanGood.failure_poly] with L hl hf
  exact ⟨hl,hf⟩

/-- Physical assumptions for one tile, independent of the realised count. -/
structure Setup (f D : ℝ → ℝ) (y h τ σ C c L : ℝ) (n : ℕ) : Prop where
  ready : Ready L
  kmt : UniformKMT C c
  coef : 0 ≤ C
  rate : 0 < c
  dens : H1Density f
  tile : Tile (ext f) D y h τ
  start : 0 ≤ y
  stop : y+h*τ ≤ 1
  sign : |σ| = 1
  size : 256 * log L ≤ n * ScanDensityClock.mass (ext f) y h τ

abbrev data (f : ℝ → ℝ) (n : ℕ) := iidLaw (densLaw f) n
abbrev joint (f : ℝ → ℝ) (y h τ : ℝ) (A : Finset (Fin n)) (P : Measure (Input A.card)) :=
  (ScanPhysical.window f y (y+h*τ) A).prod P
abbrev readout (f : ℝ → ℝ) (y h τ : ℝ) (A : Finset (Fin n)) :=
  obs A f y (ScanDensityClock.mass (ext f) y h τ)

variable (s : Setup f D y h τ σ C c L n)
include s in
theorem Setup.mean_eq :
    mean (densLaw f) n (Ico y (y+h*τ)) = n * ScanDensityClock.mass (ext f) y h τ := by
  have ht := s.tile
  rw [mean,Measure.real,ScanQuant.tile_mass s.dens s.start
    (le_add_of_nonneg_right (mul_nonneg ht.scale.le ht.length.le)) s.stop ht.mass_pos ht.mass_eq,
    ENNReal.toReal_ofReal ht.mass_pos.le]

include s in
theorem Setup.bad_le :
    (data f n).real (ScanBinomial.bad (densLaw f) n (Ico y (y+h*τ)) L) ≤ 2 / L^6 := by
  have := s.dens.prob
  exact ScanBinomial.bad_le measurableSet_Ico s.ready.large.le (s.size.trans_eq s.mean_eq.symm)

theorem Setup.mesh (s : Setup f D y h τ σ C c L n) : 0 < 1/L^3 := by
  have : 0 < L := zero_lt_one.trans s.ready.large
  positivity

def miss (s : Setup f D y h τ σ C c L n) (A : Finset (Fin n)) : Set (Space A) :=
  Prod.snd ⁻¹' ScanGood.fail s.mesh A.card τ C L (6*log L/c)

theorem miss_meas (s : Setup f D y h τ σ C c L n) (A : Finset (Fin n)) :
    MeasurableSet (miss s A) := measurable_snd (ScanGood.fail_meas ..)

theorem on_success {s : Setup f D y h τ σ C c L n} {ω : Space A} (hw : ω ∉ miss s A) :
    ScanGood.Good s.mesh τ C L (6*log L/c) ω.2 :=
  ScanGood.success hw

/-- Both readouts use the same coupling. Its sample law is unnormalised and
its motion law retains the independent exterior, including the slice mass. -/
structure Coupled (s : Setup f D y h τ σ C c L n) (A : Finset (Fin n))
    (P : Measure (Input A.card)) : Prop where
  count : ScanBinomial.Good L (n * ScanDensityClock.mass (ext f) y h τ) A.card
  expmt : Experiment (ScanDensityClock.weight s.tile σ) τ C c P
  sample : MeasurePreserving (readout f y h τ A) (joint f y h τ A P)
    ((data f n).restrict (slice (Ico y (y+h*τ)) A))
  motion : MeasurePreserving (fun ω : Space A => (ω.1,pair s.mesh τ ω.2))
    (joint f y h τ A P) ((ScanPhysical.window f y (y+h*τ) A).prod (wiener.prod wiener))
  realised : ∀ᵐ ω ∂joint f y h τ A P,
    Fit (ScanDensityClock.weight s.tile σ) τ σ (n*h*ext f y) (n*ScanDensityClock.mass (ext f) y h τ) ω.2
      (observed (readout f y h τ A ω) (ext f y) σ y h) ∧
    ∀ x, x ≤ y ∨ y+h*τ ≤ x →
      leftCDF (readout f y h τ A ω) x =
        leftCDF (dummy A f y (ScanDensityClock.mass (ext f) y h τ) ω.1) x

theorem Setup.couple (s : Setup f D y h τ σ C c L n)
    (hA : ScanBinomial.Good L (n * ScanDensityClock.mass (ext f) y h τ) A.card) :
    ∃ P, Coupled s A P := by
  obtain ⟨P,he,hs,hm,hr⟩ := ScanWindowLaw.couple s.kmt s.dens s.tile s.start s.stop s.sign
    (hA.pos s.ready.large s.size)
  exact ⟨P,hA,he,hs,hm _ s.mesh,hr⟩

theorem Coupled.miss_le {s : Setup f D y h τ σ C c L n} (k : Coupled s A P) :
    (joint f y h τ A P).real (miss s A) ≤
      ((C + 10*τ + 12) / L^6) * (joint f y h τ A P).real univ := by
  have := s.dens.prob
  have := k.expmt.prob
  exact ScanAggregate.prod_error (s.ready.failure k.expmt s.tile.length s.rate rfl s.mesh)


variable {M N F G : Set (Fin n → ℝ)}

def cost (C τ L : ℝ) := (C+10*τ+12)/L^6

include s in
theorem Setup.cost_nonneg : 0 ≤ cost C τ L := by
  have ht := s.tile.length
  have hc := s.coef
  unfold cost
  positivity

include s in
theorem Setup.reject (A : Finset (Fin n))
    (ha : ¬ ScanBinomial.Good L (n * ScanDensityClock.mass (ext f) y h τ) A.card) :
    slice (Ico y (y+h*τ)) A ⊆ ScanBinomial.bad (densLaw f) n (Ico y (y+h*τ)) L := by
  intro X hx
  refine by_contra fun hh => ha ?_
  simpa only [s.mean_eq] using ScanBinomial.good_of_not_bad hx hh

theorem Coupled.real {s : Setup f D y h τ σ C c L n} (k : Coupled s A P)
    (hM : NullMeasurableSet M (data f n)) :
    (joint f y h τ A P).real (readout f y h τ A ⁻¹' M) =
      ((data f n).restrict (slice (Ico y (y+h*τ)) A)).real M :=
  k.sample.measureReal_preimage (hM.mono_ac Measure.absolutelyContinuous_restrict)

/-- Direct comparison on the good-count slices. The two error terms ε and δ
are per unit slice mass. The coupling failure is paid once in each position. -/
theorem upper (s : Setup f D y h τ σ C c L n)
    (hM : NullMeasurableSet M (data f n)) (hN : NullMeasurableSet N (data f n))
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (compare : ∀ A P, Coupled s A P →
      let Q := joint f y h τ A P
      let Y := readout f y h τ A
      Q.real (Y ⁻¹' M) ≤ b * (Q.real (Y ⁻¹' N) + (Q.real (miss s A) + δ * Q.real univ)) +
        (Q.real (miss s A) + ε * Q.real univ)) :
    (data f n).real M ≤ b * ((data f n).real N + (cost C τ L + δ)) +
      (cost C τ L + ε) + 2 / L^6 := by
  have := s.dens.prob
  refine (ScanAggregate.upper measurableSet_Ico hb (add_nonneg s.cost_nonneg hε)
    (add_nonneg s.cost_nonneg hδ) s.reject ?_).trans (add_le_add le_rfl s.bad_le)
  intro A ha
  obtain ⟨P,k⟩ := s.couple ha
  rw [← k.real hM,← k.real hN,← ScanAggregate.slice_mass k.sample, add_mul, add_mul]
  exact (compare A P k).trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add k.miss_le le_rfl)) hb) (add_le_add k.miss_le le_rfl))

/-- In the reverse direction rejected slices reduce only the reference count. -/
theorem lower (s : Setup f D y h τ σ C c L n)
    (hM : NullMeasurableSet M (data f n)) (hN : NullMeasurableSet N (data f n))
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (compare : ∀ A P, Coupled s A P →
      let Q := joint f y h τ A P
      let Y := readout f y h τ A
      a * (Q.real (Y ⁻¹' N) - (Q.real (miss s A) + δ * Q.real univ)) -
        (Q.real (miss s A) + ε * Q.real univ) ≤ Q.real (Y ⁻¹' M)) :
    a * ((data f n).real N - (cost C τ L + δ) - 2 / L^6) -
      (cost C τ L + ε) ≤ (data f n).real M := by
  have := s.dens.prob
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl s.bad_le) ha) le_rfl)
    (ScanAggregate.lower measurableSet_Ico ha (add_nonneg s.cost_nonneg hε)
      (add_nonneg s.cost_nonneg hδ) s.reject ?_)
  intro A hk
  obtain ⟨P,k⟩ := s.couple hk
  rw [← k.real hM,← k.real hN,← ScanAggregate.slice_mass k.sample, add_mul, add_mul]
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (add_le_add k.miss_le le_rfl)) ha)
    (add_le_add k.miss_le le_rfl)) (compare A P k)


/-- Sum a comparison with additional sample events on the right. The term F
can, for instance, be the event of a profitable replacement. G can encode
a separate geometry failure. Neither event is conditioned on success. -/
theorem pool (s : Setup f D y h τ σ C c L n) {r : ℝ}
    (hM : NullMeasurableSet M (data f n)) (hN : NullMeasurableSet N (data f n))
    (hF : NullMeasurableSet F (data f n)) (hG : NullMeasurableSet G (data f n))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (compare : ∀ A P, Coupled s A P →
      let Q := joint f y h τ A P
      let Y := readout f y h τ A
      a * Q.real (Y ⁻¹' M) ≤ b * Q.real (Y ⁻¹' N) + Q.real (Y ⁻¹' F) +
        r * Q.real (Y ⁻¹' G) + ε * Q.real univ) :
    a * (data f n).real M ≤ b * (data f n).real N + (data f n).real F +
      r * (data f n).real G + ε + a * (2 / L^6) := by
  have := s.dens.prob
  let R := data f n
  let S := Ico y (y+h*τ)
  let B := ScanBinomial.bad (densLaw f) n S L
  have hs (A : Finset (Fin n)) :
      let J := R.restrict (slice S A)
      a * J.real M ≤ b * J.real N + J.real F + r * J.real G +
        ε * R.real (slice S A) + a * J.real B := by
    dsimp only [R,S]
    by_cases hk : ScanBinomial.Good L (n * ScanDensityClock.mass (ext f) y h τ) A.card
    · obtain ⟨P,k⟩ := s.couple hk
      rw [← k.real hM,← k.real hN,← k.real hF,← k.real hG,← ScanAggregate.slice_mass k.sample]
      exact (compare A P k).trans (le_add_of_nonneg_right (mul_nonneg ha measureReal_nonneg))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) (le_add_of_nonneg_left (by positivity))
    rw [measureReal_restrict_apply' (slice_meas measurableSet_Ico A),
      measureReal_restrict_apply' (slice_meas measurableSet_Ico A)]
    exact measureReal_mono fun X hx => ⟨s.reject A hk hx.2,hx.2⟩
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun A _ => hs A)
  dsimp only [R,S] at ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ScanAggregate.sum_real measurableSet_Ico,
    ScanAggregate.sum_mass measurableSet_Ico, mul_one] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left s.bad_le ha))

/-- Upper comparison including the two sample failure probabilities. -/
theorem upper_with (s : Setup f D y h τ σ C c L n)
    (hM : NullMeasurableSet M (data f n)) (hN : NullMeasurableSet N (data f n))
    (hF : NullMeasurableSet F (data f n)) (hG : NullMeasurableSet G (data f n))
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (compare : ∀ A P, Coupled s A P →
      let Q := joint f y h τ A P
      let Y := readout f y h τ A
      Q.real (Y ⁻¹' M) ≤
        b * (Q.real (Y ⁻¹' N) + Q.real (Y ⁻¹' G) + Q.real (miss s A) + δ * Q.real univ) +
        Q.real (Y ⁻¹' F) + Q.real (miss s A) + ε * Q.real univ) :
    (data f n).real M ≤
      b * ((data f n).real N + (data f n).real G + cost C τ L + δ) +
      (data f n).real F + cost C τ L + ε + 2 / L^6 := by
  have hc := s.cost_nonneg
  have he : 0 ≤ b * (cost C τ L + δ) + cost C τ L + ε := by positivity
  have hp := pool s hM hN hF hG zero_le_one hb hb he
  have h := hp (by
    intro A P k
    have h := compare A P k
    dsimp only at h ⊢
    unfold cost
    linarith only [h,k.miss_le,mul_le_mul_of_nonneg_left k.miss_le hb])
  linarith only [h]

/-- Lower comparison including the two sample failure probabilities. -/
theorem lower_with (s : Setup f D y h τ σ C c L n)
    (hM : NullMeasurableSet M (data f n)) (hN : NullMeasurableSet N (data f n))
    (hF : NullMeasurableSet F (data f n)) (hG : NullMeasurableSet G (data f n))
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (compare : ∀ A P, Coupled s A P →
      let Q := joint f y h τ A P
      let Y := readout f y h τ A
      a * (Q.real (Y ⁻¹' N) - Q.real (Y ⁻¹' G) - Q.real (miss s A) - δ * Q.real univ) -
        Q.real (Y ⁻¹' F) - Q.real (miss s A) - ε * Q.real univ ≤ Q.real (Y ⁻¹' M)) :
    a * ((data f n).real N - (data f n).real G - cost C τ L - δ - 2 / L^6) -
      (data f n).real F - cost C τ L - ε ≤ (data f n).real M := by
  have hc := s.cost_nonneg
  have he : 0 ≤ a * (cost C τ L + δ) + cost C τ L + ε := by positivity
  have hp := pool s hN hM hF hG ha zero_le_one ha he
  have h := hp (by
    intro A P k
    have h := compare A P k
    dsimp only at h ⊢
    unfold cost
    linarith only [h,k.miss_le,mul_le_mul_of_nonneg_left k.miss_le ha])
  linarith only [h]

end OracleCount.Penalised.Extreme.Fast.ScanPooled
