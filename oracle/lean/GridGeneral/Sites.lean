module

public import GridGeneral.Windows
public import GridGeneral.Psi

/-! # The probability that a site is a knot

Proposition B4 and Lemma B5 of the note. Off the event `LongAt` the site below x is a knot of every
best grid partition on `Through`, and of none on `Around`. The probabilities of these events are at
least those in the model in the limit, and in the model they add up to one. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {l θ : ℝ} {o R L : ℕ}

/-! ### The events for the sample -/

/-- The site below x is a knot of every best grid partition. -/
def KnotAll (f : ℝ → ℝ) (n G : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {X | ∀ B, GridFit f X G B → IsKnot B (down G x)}

/-- The site below x is a knot of some best grid partition. -/
def KnotSome (f : ℝ → ℝ) (n G : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ B, GridFit f X G B ∧ IsKnot B (down G x)}

theorem exists_fit (f : ℝ → ℝ) (X : Fin n → ℝ) {G : ℕ} (hG : 0 < G) : ∃ B, GridFit f X G B := by
  have hne : (gridPartitions G).Nonempty := ⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image (gridPartitions G) (histLoss f X) hne
  exact ⟨C, mem_gridPartitions.mp hC, fun D hD => hmin D (mem_gridPartitions.mpr hD)⟩

theorem all_sub_some (f : ℝ → ℝ) (n : ℕ) {G : ℕ} (hG : 0 < G) (x : ℝ) :
    KnotAll f n G x ⊆ KnotSome f n G x := fun X hX => by
  obtain ⟨B, hB⟩ := exists_fit f X hG
  exact ⟨B, hB, hX B hB⟩

theorem fit_measurable (hf : Continuous f) (n G : ℕ) (B : Bins) :
    MeasurableSet {X : Fin n → ℝ | GridFit f X G B} := by
  have h : {X : Fin n → ℝ | GridFit f X G B} = {X | PartitionOn (OnGrid G) B} ∩
      ⋂ C ∈ gridPartitions G, {X | histLoss f X B ≤ histLoss f X C} := by
    ext X; simp [GridFit, mem_gridPartitions]
  rw [h]
  exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun C _ =>
    measurableSet_le (measurable_histLoss_fixed hf.continuousOn B)
      (measurable_histLoss_fixed hf.continuousOn C))

/-- Events of the form: some best grid partition has the property P. -/
theorem someFit_measurable (hf : Continuous f) (n G : ℕ) (P : Bins → Prop) :
    MeasurableSet {X : Fin n → ℝ | ∃ B, GridFit f X G B ∧ P B} := by
  have h : {X : Fin n → ℝ | ∃ B, GridFit f X G B ∧ P B} =
      ⋃ B ∈ gridPartitions G, ({X | GridFit f X G B} ∩ {X | P B}) := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    exact ⟨fun ⟨B, h1, h2⟩ => ⟨B, mem_gridPartitions.mpr h1.1, h1, h2⟩,
      fun ⟨B, _, h1, h2⟩ => ⟨B, h1, h2⟩⟩
  rw [h]
  exact Finset.measurableSet_biUnion _ fun B _ =>
    (fit_measurable hf n G B).inter (MeasurableSet.const _)

theorem some_measurable (hf : Continuous f) (n G : ℕ) (x : ℝ) :
    MeasurableSet (KnotSome f n G x) := someFit_measurable hf n G _

theorem all_measurable (hf : Continuous f) (n G : ℕ) (x : ℝ) :
    MeasurableSet (KnotAll f n G x) := by
  have h : KnotAll f n G x = {X | ∃ B, GridFit f X G B ∧ ¬ IsKnot B (down G x)}ᶜ := by
    ext X; simp [KnotAll]
  rw [h]
  exact (someFit_measurable hf n G _).compl

/-! ### From the events of the window to knots -/

section window
variable {x : ℝ} {X : Fin n → ℝ} {G : ℕ}

theorem through_knot (hf : Continuous f) (hG : 0 < G) (h1 : winStart G o x + o = ⌊(G:ℝ)*x⌋₊)
    (h2 : winStart G o x + (o+R) ≤ G) (hR : R + R^2 ≤ o)
    (hX : X ∉ LongAt f n G R ⌊(G:ℝ)*x⌋₊)
    (hT : Through (cellCost f X (gp G (winStart G o x)) (1/G)) o R) : X ∈ KnotAll f n G x := by
  intro B hB
  have h := fit_through hf hG hB hT (by omega) hR fun e e1 e2 i j a b c => by
    by_contra hne
    exact hX ⟨B, hB, _, by omega, by omega, i, j, a, b, c, hne⟩
  rwa [h1] at h

theorem around_not_knot (hf : Continuous f) (hG : 0 < G)
    (h1 : winStart G o x + o = ⌊(G:ℝ)*x⌋₊) (h2 : winStart G o x + (o+R) ≤ G) (hR : R + R^2 ≤ o)
    (hX : X ∉ LongAt f n G R ⌊(G:ℝ)*x⌋₊)
    (hT : Around (cellCost f X (gp G (winStart G o x)) (1/G)) o R) : X ∉ KnotSome f n G x := by
  rintro ⟨B, hB, hk⟩
  have h := fit_around hf hG hB hT (by omega) hR fun e e1 e2 i j a b c => by
    by_contra hne
    exact hX ⟨B, hB, _, by omega, by omega, i, j, a, b, c, hne⟩
  rw [h1] at h
  exact h hk

end window

/-! ### The events in the model -/

theorem model_lat {a b : ℝ} (hb : 0 < b) (hl : 0 < l) (ξ : ℕ → ℝ) (i j : ℕ) :
    modelCost a b (1/l) ξ i j = b * latCost (a^2/(l^3*b)) ξ i j := by
  rw [latCost_eq (by positivity), modelCost]
  field_simp

section shift
variable {P : (ℕ → ℕ → ℝ) → Prop}

/-- The copy s of the model has the same law. -/
theorem shift_prob (hP : MeasurableSet {ξ | P (latCost θ ξ)}) (m : ℕ) :
    gaussLaw.real {ξ | P (latCost θ fun l => ξ (m+l))} = gaussLaw.real {ξ | P (latCost θ ξ)} := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (m+l) := by fun_prop
  conv_rhs => rw [measureReal_def, ← gaussLaw_shift m, Measure.map_apply hm hP]
  rfl

theorem shift_onCells (hP : OnCells {ξ | P (latCost θ ξ)} (Finset.range L)) (m : ℕ) :
    OnCells {ξ | P (latCost θ fun l => ξ (m+l))} (Finset.Ico m (m+L)) := fun ξ ξ' h h1 =>
  hP _ _ (fun l hl => h (m+l) (by rw [Finset.mem_Ico]; have := Finset.mem_range.1 hl; omega)) h1

end shift

theorem through_model {a b : ℝ} (hb : 0 < b) (hl : 0 < l) (ξ : ℕ → ℝ) :
    Through (modelCost a b (1/l) ξ) o R ↔ Through (latCost (a^2/(l^3*b)) ξ) o R :=
  ⟨fun h => h.congr (r := b⁻¹) (fun i j _ _ => by
      rw [model_lat hb hl, inv_mul_cancel_left₀ hb.ne']) (inv_pos.2 hb) le_rfl,
    fun h => h.congr (fun i j _ _ => model_lat hb hl ξ i j) hb le_rfl⟩

theorem around_model {a b : ℝ} (hb : 0 < b) (hl : 0 < l) (ξ : ℕ → ℝ) :
    Around (modelCost a b (1/l) ξ) o R ↔ Around (latCost (a^2/(l^3*b)) ξ) o R :=
  ⟨fun h => h.congr (r := b⁻¹) (fun i j _ _ => by
      rw [model_lat hb hl, inv_mul_cancel_left₀ hb.ne']) (inv_pos.2 hb) le_rfl,
    fun h => h.congr (fun i j _ _ => model_lat hb hl ξ i j) hb le_rfl⟩

/-- `Around` has probability at least 1 - psi in the limit. -/
theorem around_lower (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop,
    1 - psi θ - ε < gaussLaw.real {ξ | Around (latCost θ ξ) (R + R^2) R} := by
  have h2 := eventually_lt_of_limsup_lt (show limsup _ _ < psi θ + ε/2 from
    lt_add_of_pos_right _ (half_pos hε)) (through_bdd θ)
  have h3 := (through_add_around hθ).eventually_const_lt (show 1 - ε/2 < 1 by linarith)
  exact (h2.and h3).mono fun R ⟨b, c⟩ => by linarith

theorem open_through_at {N : ℕ} (s : Fin N) (o R : ℕ) :
    IsOpen {c : Fin N → ℕ → ℕ → ℝ | Through (c s) o R} := by
  have h : Continuous fun c : Fin N → ℕ → ℕ → ℝ => c s := continuous_apply s
  exact (isOpen_through o R).preimage h

theorem open_around_at {N : ℕ} (s : Fin N) (o R : ℕ) :
    IsOpen {c : Fin N → ℕ → ℕ → ℝ | Around (c s) o R} := by
  have h : Continuous fun c : Fin N → ℕ → ℕ → ℝ => c s := continuous_apply s
  exact (isOpen_around o R).preimage h

/-! ### One point -/

section one
variable (hD : Dens f g) (hl : 0 < l)
  (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {x a : ℝ}
  (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f a x) (ha : a ≠ 0) (hf : 0 < f x)
include hD hl hG hx hd ha hf

theorem all_lower {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    psi (a^2/(l^3 * f x)) - ε < (iidLaw (densLaw f) n).real (KnotAll f n (G n) x) := by
  have := hD.prob
  have hθ : 0 < a^2/(l^3 * f x) := by positivity
  obtain ⟨C, hC, hlong⟩ := long_prob hD hl hG hx hd ha
  obtain ⟨R, h1, h2, hR⟩ := ((psi_approx hθ (show 0 < ε/3 by positivity)).and_eventually
    (((tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const
      (show 0 < ε/3 by positivity)).and (eventually_ge_atTop 2))).exists
  let U : Set (Fin 1 → ℕ → ℕ → ℝ) := {c | Through (c 0) (R+R^2) R}
  have hU : IsOpen U := open_through_at 0 _ _
  have hw := window_lower (N := 1) (x := fun _ => x) (a := fun _ => a) hD hl hG (fun _ => hx)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hd) (R+R^2) (R+R^2+R+R^2) (U := U)
    hU (fun c c' h h1 => Through.congr (r := 1) (fun i j a b => by rw [h 0 i j a b, one_mul])
      one_pos le_rfl h1) (show 0 < ε/3 by positivity)
  filter_upwards [hw, hlong R hR, win_ok hl hG hx (R+R^2) (R+R^2+R)] with n h3 h4 ⟨h5, h6, h7⟩
  have h8 : {ξ | winModel f (fun _ : Fin 1 => x) (fun _ => a) (1/l) (R+R^2+R+R^2) ξ ∈ U} =
      {ξ | Through (latCost (a^2/(l^3 * f x)) ξ) (R+R^2) R} := by
    ext ξ
    simp only [U, winModel, mem_ofPred_eq, Fin.val_zero, mul_zero, zero_add]
    exact through_model hf hl ξ
  rw [h8] at h3
  have h9 : {X : Fin n → ℝ | winCost f (G n) (R+R^2) (fun _ : Fin 1 => x) X ∈ U} ⊆
      KnotAll f n (G n) x ∪ LongAt f n (G n) R ⌊(G n:ℝ)*x⌋₊ := fun X hX => by
    by_cases h : X ∈ LongAt f n (G n) R ⌊(G n:ℝ)*x⌋₊
    · exact Or.inr h
    · exact Or.inl (through_knot hD.cont h5 h6 h7 le_rfl h hX)
  have h10 := (measureReal_mono (μ := iidLaw (densLaw f) n) h9).trans (measureReal_union_le _ _)
  linarith [h1.1]

theorem some_upper {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (iidLaw (densLaw f) n).real (KnotSome f n (G n) x) < psi (a^2/(l^3 * f x)) + ε := by
  have := hD.prob
  have hθ : 0 < a^2/(l^3 * f x) := by positivity
  obtain ⟨C, hC, hlong⟩ := long_prob hD hl hG hx hd ha
  obtain ⟨R, h1, h2, hR⟩ := ((around_lower hθ (show 0 < ε/3 by positivity)).and
    (((tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const
      (show 0 < ε/3 by positivity)).and (eventually_ge_atTop 2))).exists
  let U : Set (Fin 1 → ℕ → ℕ → ℝ) := {c | Around (c 0) (R+R^2) R}
  have hU : IsOpen U := open_around_at 0 _ _
  have hw := window_lower (N := 1) (x := fun _ => x) (a := fun _ => a) hD hl hG (fun _ => hx)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hd) (R+R^2) (R+R^2+R+R^2) (U := U)
    hU (fun c c' h h1 => Around.congr (r := 1) (fun i j a b => by rw [h 0 i j a b, one_mul])
      one_pos le_rfl h1) (show 0 < ε/3 by positivity)
  filter_upwards [hw, hlong R hR, win_ok hl hG hx (R+R^2) (R+R^2+R)] with n h3 h4 ⟨h5, h6, h7⟩
  have h8 : {ξ | winModel f (fun _ : Fin 1 => x) (fun _ => a) (1/l) (R+R^2+R+R^2) ξ ∈ U} =
      {ξ | Around (latCost (a^2/(l^3 * f x)) ξ) (R+R^2) R} := by
    ext ξ
    simp only [U, winModel, mem_ofPred_eq, Fin.val_zero, mul_zero, zero_add]
    exact around_model hf hl ξ
  rw [h8] at h3
  have h9 : {X : Fin n → ℝ | winCost f (G n) (R+R^2) (fun _ : Fin 1 => x) X ∈ U} ⊆
      (KnotSome f n (G n) x)ᶜ ∪ LongAt f n (G n) R ⌊(G n:ℝ)*x⌋₊ := fun X hX => by
    by_cases h : X ∈ LongAt f n (G n) R ⌊(G n:ℝ)*x⌋₊
    · exact Or.inr h
    · exact Or.inl (around_not_knot hD.cont h5 h6 h7 le_rfl h hX)
  have h10 := (measureReal_mono (μ := iidLaw (densLaw f) n) h9).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (some_measurable hD.cont _ _ _)] at h10
  linarith

end one

/-- Proposition B4. -/
theorem site_limit (hD : Dens f g) {G : ℕ → ℕ} {l x a : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt f a x) (ha : a ≠ 0) (hf : 0 < f x) :
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | ∀ B, GridFit f X (G n) B → IsKnot B (down (G n) x)}) atTop (𝓝 (psi (a^2/(l^3 * f x)))) ∧
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | ∃ B, GridFit f X (G n) B ∧ IsKnot B (down (G n) x)}) atTop
        (𝓝 (psi (a^2/(l^3 * f x)))) := by
  have := hD.prob
  have h0 : ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real (KnotAll f n (G n) x) ≤
      (iidLaw (densLaw f) n).real (KnotSome f n (G n) x) :=
    (crit_pos hl hG).mono fun n h => measureReal_mono (all_sub_some f n h x)
  constructor <;> refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · exact (all_lower hD hl hG hx hd ha hf (sub_pos.2 hu)).mono fun n h => by
      rwa [sub_sub_cancel] at h
  · filter_upwards [h0, some_upper hD hl hG hx hd ha hf (sub_pos.2 hu)] with n h1 h2
    rw [add_sub_cancel] at h2
    exact h1.trans_lt h2
  · filter_upwards [h0, all_lower hD hl hG hx hd ha hf (sub_pos.2 hu)] with n h1 h2
    rw [sub_sub_cancel] at h2
    exact h2.trans_le h1
  · exact (some_upper hD hl hG hx hd ha hf (sub_pos.2 hu)).mono fun n h => by
      rwa [add_sub_cancel] at h

/-! ### Two points -/

/-- Lemma B5: for two points the probabilities multiply. -/
theorem site_two (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {x : Fin 2 → ℝ}
    {a : Fin 2 → ℝ} (hne : x 0 ≠ x 1) (hx : ∀ s, x s ∈ Ioo (0:ℝ) 1)
    (hd : ∀ s, HasDerivAt f (a s) (x s)) (ha : ∀ s, a s ≠ 0) (hf : ∀ s, 0 < f (x s)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      (KnotAll f n (G n) (x 0) ∩ KnotAll f n (G n) (x 1)) <
        psi (a 0 ^ 2/(l^3 * f (x 0))) * psi (a 1 ^ 2/(l^3 * f (x 1))) + ε := by
  have := hD.prob
  let θ (s : Fin 2) : ℝ := a s ^ 2/(l^3 * f (x s))
  have hθ (s : Fin 2) : 0 < θ s := by have := hf s; have := ha s; simp only [θ]; positivity
  have hψ (s : Fin 2) := psi_mem (hθ s)
  -- a tolerance for each error
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧
      (psi (θ 0) + η) * (psi (θ 1) + η) + η + (η + η) < psi (θ 0) * psi (θ 1) + ε := by
    have h1 : Tendsto (fun η : ℝ => (psi (θ 0) + η) * (psi (θ 1) + η) + η + (η + η)) (𝓝 0)
        (𝓝 ((psi (θ 0) + 0) * (psi (θ 1) + 0) + 0 + (0 + 0))) :=
      Continuous.tendsto (by fun_prop) 0
    simp only [add_zero] at h1
    obtain ⟨η, h2, h3⟩ := (((h1.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (lt_add_of_pos_right _ hε)).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    exact ⟨η, h3, h2⟩
  obtain ⟨C₀, -, hlong₀⟩ := long_prob hD hl hG (hx 0) (hd 0) (ha 0)
  obtain ⟨C₁, -, hlong₁⟩ := long_prob hD hl hG (hx 1) (hd 1) (ha 1)
  obtain ⟨R, h1, h2, h3, h4, hR⟩ := ((around_lower (hθ 0) hη).and ((around_lower (hθ 1) hη).and
    (((tendsto_const_div_atTop_nhds_zero_nat C₀).eventually_lt_const hη).and
      (((tendsto_const_div_atTop_nhds_zero_nat C₁).eventually_lt_const hη).and
        (eventually_ge_atTop 2))))).exists
  let U : Set (Fin 2 → ℕ → ℕ → ℝ) := {c | Around (c 0) (R+R^2) R ∨ Around (c 1) (R+R^2) R}
  have hU : IsOpen U := (open_around_at 0 _ _).union (open_around_at 1 _ _)
  have hinj : Function.Injective x := by
    intro s t h
    fin_cases s <;> fin_cases t <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  set L := R+R^2+R+R^2 with hLe
  have hw := window_lower (x := x) (a := a) hD hl hG hx hinj hd (R+R^2) L (U := U)
    hU (fun c c' h h1 => h1.imp
      (Around.congr (r := 1) (fun i j a b => by rw [h 0 i j a b, one_mul]) one_pos le_rfl)
      (Around.congr (r := 1) (fun i j a b => by rw [h 1 i j a b, one_mul]) one_pos le_rfl)) hη
  -- independence of the two copies
  let A (s : Fin 2) (m : ℕ) : Set (ℕ → ℝ) :=
    {ξ | Around (latCost (θ s) fun l => ξ (m+l)) (R+R^2) R}
  have mA (s : Fin 2) (m : ℕ) : MeasurableSet (A s m) :=
    (by fun_prop : Measurable fun (g : ℕ → ℝ) l => g (m+l)) (around_measurable (θ s) (R+R^2) R)
  have hA (s : Fin 2) (m : ℕ) : gaussLaw.real (A s m) =
      gaussLaw.real {ξ | Around (latCost (θ s) ξ) (R+R^2) R} :=
    shift_prob (P := fun c => Around c (R+R^2) R) (around_measurable (θ s) (R+R^2) R) m
  have hcell (s : Fin 2) (m : ℕ) : OnCells (A s m) (Finset.Ico m (m+L)) :=
    shift_onCells (P := fun c => Around c (R+R^2) R) (around_onCells (θ s) (R+R^2) R) m
  have hmod : {ξ | winModel f x a (1/l) L ξ ∈ U} = A 0 0 ∪ A 1 L := by
    ext ξ
    simp only [U, winModel, mem_ofPred_eq, Fin.val_zero, Fin.val_one, mul_zero, mul_one, A,
      mem_union]
    exact or_congr (around_model (hf 0) hl _) (around_model (hf 1) hl _)
  have hprod : gaussLaw.real (A 0 0 ∪ A 1 L)ᶜ =
      (1 - gaussLaw.real (A 0 0)) * (1 - gaussLaw.real (A 1 L)) := by
    rw [compl_union, gauss_indep (hcell 0 0).compl (hcell 1 L).compl ?_ (mA _ _).compl
      (mA _ _).compl, probReal_compl_eq_one_sub (mA _ _), probReal_compl_eq_one_sub (mA _ _)]
    rw [Finset.disjoint_left]
    intro l; simp only [Finset.mem_Ico]; omega
  rw [probReal_compl_eq_one_sub ((mA _ _).union (mA _ _))] at hprod
  rw [hmod] at hw
  have hq0 : (1 - gaussLaw.real (A 0 0)) * (1 - gaussLaw.real (A 1 L)) ≤
      (psi (θ 0) + η) * (psi (θ 1) + η) := by
    rw [hA, hA]
    exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.2 measureReal_le_one)
      (by linarith [(hψ 0).1])
  filter_upwards [hw, hlong₀ R hR, hlong₁ R hR, win_ok hl hG (hx 0) (R+R^2) (R+R^2+R),
    win_ok hl hG (hx 1) (R+R^2) (R+R^2+R)] with n b1 b2 b3 ⟨c1, c2, c3⟩ ⟨_, d2, d3⟩
  set K := KnotAll f n (G n) (x 0) ∩ KnotAll f n (G n) (x 1)
  have hK : MeasurableSet K := (all_measurable hD.cont _ _ _).inter (all_measurable hD.cont _ _ _)
  have hsub : {X : Fin n → ℝ | winCost f (G n) (R+R^2) x X ∈ U} ⊆ Kᶜ ∪
      (LongAt f n (G n) R ⌊(G n:ℝ)*x 0⌋₊ ∪ LongAt f n (G n) R ⌊(G n:ℝ)*x 1⌋₊) := by
    intro X hX
    by_contra hne
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hne
    obtain ⟨⟨k1, k2⟩, l1, l2⟩ := hne
    rcases hX with hX | hX
    · exact around_not_knot hD.cont c1 c2 c3 le_rfl l1 hX (all_sub_some f n c1 _ k1)
    · exact around_not_knot hD.cont c1 d2 d3 le_rfl l2 hX (all_sub_some f n c1 _ k2)
  have h10 := (measureReal_mono (μ := iidLaw (densLaw f) n) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_compl_eq_one_sub hK] at h10
  simp only [θ] at hη1 hq0
  linarith

end OracleCount.GridGeneral
