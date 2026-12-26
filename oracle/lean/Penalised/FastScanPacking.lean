module
public import Penalised.FastScanBlocks
import Mathlib.Tactic

/-! Explicit separated start windows and discarded-region estimates. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanBlocks
open Filter Topology Real MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- An exceedance indexed by its start and duration. -/
def scan (F : ℝ → ℝ → Set Ω) (a H q : ℝ) : Set Ω :=
  {ω | ∃ s d, a ≤ s ∧ q ≤ d ∧ s+d ≤ a+H ∧ ω ∈ F s d}

def tile (F : ℝ → ℝ → Set Ω) (M a : ℝ) : Set Ω :=
  {ω | ∃ s d, a ≤ s ∧ s ≤ a+M^2 ∧ 1 ≤ d ∧ d ≤ M ∧ ω ∈ F s d}

def tiles (F : ℝ → ℝ → Set Ω) (M : ℝ) (K : ℕ) (i : Fin K) :=
  tile F M (i.val * (M^2+M))

variable {F : ℝ → ℝ → Set Ω} {M H D : ℝ} {K : ℕ}

omit [MeasurableSpace Ω] in
theorem tiles_sub (hm : 1 < M) (hk : (K : ℝ)*(M^2+M) ≤ H) :
    (⋃ i, tiles F M K i) ⊆ scan F 0 H 1 := by
  intro ω h
  obtain ⟨i,s,d,ha,hb,hd,he,hf⟩ := mem_iUnion.mp h
  have hp : 0 < M := by linarith
  have hi : (i.val : ℝ)+1 ≤ K := by exact_mod_cast i.isLt
  refine ⟨s,d,le_trans (by positivity) ha,hd,?_,hf⟩
  linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ M^2+M by positivity)]

omit [IsFiniteMeasure μ] in
theorem tiles_indep (hm : 1 < M)
    (hi : ∀ a b, 0 ≤ a → a + (M^2+M) ≤ b → IndepSet (tile F M a) (tile F M b) μ) :
    Pairwise fun i j => IndepSet (tiles F M K i) (tiles F M K j) μ := by
  have hp : 0 < M := by linarith
  have aux (i j : Fin K) (h : i < j) : IndepSet (tiles F M K i) (tiles F M K j) μ := by
    have hv : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    apply hi _ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ M^2+M by positivity)]
  intro i j h
  exact (lt_or_gt_of_ne h).elim (aux i j) (fun h' => (aux j i h').symm)

omit [MeasurableSpace Ω] in
theorem gap_cover (hm : 1 < M) (hk : H < ((K : ℝ)+1)*(M^2+M)) :
    scan F 0 H 1 \ (⋃ i, tiles F M K i) ⊆
      (scan F 0 H M ∪ scan F (K*(M^2+M)) (M^2+M) 1) ∪
      ⋃ i : Fin K, scan F (i.val*(M^2+M)+M^2) (2*M) 1 := by
  rintro ω ⟨⟨s,d,hs,hd,ht,hf⟩,hn⟩
  rcases le_total M d with h | h
  · exact Or.inl (Or.inl ⟨s,d,hs,h,ht,hf⟩)
  rcases le_or_gt ((K : ℝ)*(M^2+M)) s with ha | ha
  · exact Or.inl (Or.inr ⟨s,d,ha,hd,by linarith,hf⟩)
  have hp : 0 < M^2+M := by nlinarith
  let i : Fin K := ⟨⌊s/(M^2+M)⌋₊, Nat.floor_lt (by positivity) |>.mpr
    ((div_lt_iff₀ hp).mpr ha)⟩
  have hb : (i.val : ℝ)*(M^2+M) ≤ s := (le_div_iff₀ hp).mp
    (Nat.floor_le (by positivity))
  have hc : s < ((i.val : ℝ)+1)*(M^2+M) :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  rcases le_total s ((i.val : ℝ)*(M^2+M)+M^2) with he | he
  · exact (hn (mem_iUnion.mpr ⟨i,s,d,hb,he,hd,h,hf⟩)).elim
  exact Or.inr (mem_iUnion.mpr ⟨i,s,d,he,hd,by linarith,hf⟩)

/-- At fixed M the final partial period costs at most one more long-scan
bound as soon as the window contains M complete periods. -/
theorem gap_bound (hm : 1 < M) (hd : 0 ≤ D)
    (hk : (K : ℝ)*(M^2+M) ≤ H) (hk' : H < ((K : ℝ)+1)*(M^2+M))
    (hH : M^2+M ≤ H/M)
    (hc : ∀ a h q : ℝ, 0 ≤ a → 0 < h → 1 ≤ q → μ.real (scan F a h q) ≤ h/q*D) :
    μ.real (scan F 0 H 1 \ (⋃ i, tiles F M K i)) ≤ 4*(H/M)*D := by
  have hp : 0 < M := by linarith
  have h₀ : 0 < H := by nlinarith [(le_div_iff₀ hp).mp hH, pow_pos hp 3]
  have h₁ := hc 0 H M le_rfl h₀ hm.le
  have h₂ := hc (K*(M^2+M)) (M^2+M) 1 (by positivity) (by positivity) le_rfl
  rw [div_one] at h₂
  let S (i : Fin K) := scan F (i.val*(M^2+M)+M^2) (2*M) 1
  have h₃ : μ.real (⋃ i, S i) ≤ (K : ℝ) * (2*M*D) := by
    refine (measureReal_iUnion_fintype_le S).trans ?_
    calc
      _ ≤ ∑ _i : Fin K, 2*M*D := Finset.sum_le_sum fun i _ => by
        simpa only [S, div_one] using hc (i.val*(M^2+M)+M^2) (2*M) 1
          (by positivity) (by positivity) le_rfl
      _ = _ := by simp
  have ht : (K : ℝ)*M ≤ H/M := (le_div_iff₀ hp).mpr
    (by nlinarith [show 0 ≤ (K : ℝ)*M by positivity])
  refine (measureReal_mono (μ := μ) (gap_cover hm hk')).trans
    ((measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_))
  linarith [mul_le_mul_of_nonneg_right hH hd, mul_le_mul_of_nonneg_right ht hd]

def horizon (J L : ℝ) := J / (L * width L)

theorem gap_rate {L x : ℕ → ℝ} {J A y : ℝ}
    (hL : Tendsto L atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hj : 0 < J) (ha : 0 ≤ A) (hm : 1 < M) :
    ∀ᶠ n in atTop, M^2+M ≤ horizon J (L n)/M ∧
      4*(horizon J (L n)/M)*(A*kernel (threshold (L n) (x n) y)) ≤
        (4*J*A*(rare y+1)/M)*rare (x n) := by
  have hp : 0 < M := by linarith
  have hw := (width_limit hL).const_mul ((M^2+M)*M)
  rw [mul_zero] at hw
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hw.eventually (gt_mem_nhds hj),
    (kernel_limit hL hs y).eventually (gt_mem_nhds (lt_add_one (rare y)))] with n hn hw' ht
  have hwpos : 0 < L n * width (L n) := mul_pos hn (exp_pos _)
  constructor
  · exact (le_div_iff₀ hp).mpr ((le_div_iff₀ hwpos).mpr hw'.le)
  have hr : 0 < rare (x n) := exp_pos _
  have he := (div_le_iff₀ (mul_pos hwpos hr)).mp ht.le
  unfold horizon
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he ha)
    (show 0 ≤ 4*(J/(L n * width (L n))/M) by positivity)).trans_eq ?_
  have : 0 < width (L n) := exp_pos _
  field_simp

/-- Transfer a compact two-endpoint asymptotic to growing windows. The
coarse bound only needs to hold eventually and uniformly over windows.
Stationarity and independence concern compact tile events alone. -/
theorem growing_scan {L x : ℕ → ℝ} {J A y : ℝ} (E : ℕ → ℝ → ℝ → Set Ω)
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hj : 0 < J) (ha : 0 ≤ A)
    (coarse : ∀ᶠ n in atTop, ∀ a h q : ℝ, 0 ≤ a → 0 < h → 1 ≤ q →
      μ.real (scan (E n) a h q) ≤ h/q * (A * kernel (threshold (L n) (x n) y)))
    (meas : ∀ M : ℝ, 1 < M → ∀ n a, 0 ≤ a → MeasurableSet (tile (E n) M a))
    (stationary : ∀ M : ℝ, 1 < M → ∀ n a, 0 ≤ a →
      μ.real (tile (E n) M a) = μ.real (tile (E n) M 0))
    (indep : ∀ M : ℝ, 1 < M → ∀ n a b, 0 ≤ a → a + (M^2+M) ≤ b →
      IndepSet (tile (E n) M a) (tile (E n) M b) μ)
    (compact : ∀ M : ℝ, 1 < M →
      Tendsto (fun n => μ.real (tile (E n) M 0) / kernel (threshold (L n) (x n) y))
        atTop (𝓝 (cStar * (1-1/M) * M^2))) :
    Tendsto (fun n => μ.real (scan (E n) 0 (horizon J (L n)) 1) / rare (x n))
      atTop (𝓝 (cStar * J * rare y)) := by
  apply scan_limit (C := 4*J*A*(rare y+1)) hL hx hs
  filter_upwards [eventually_gt_atTop (1:ℝ)] with M hm
  have hp : 0 < M := by linarith
  have hb : 0 < M^2+M := by positivity
  let K := fun n => ⌊J/(M^2+M)/(L n * width (L n))⌋₊
  have bounds (n : ℕ) (hn : 0 < L n) :
      (K n : ℝ)*(M^2+M) ≤ horizon J (L n) ∧
      horizon J (L n) < ((K n : ℝ)+1)*(M^2+M) := by
    have hw : 0 < width (L n) := exp_pos _
    rw [← le_div_iff₀ hb, ← div_lt_iff₀ hb, horizon, div_right_comm]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  refine ⟨{ K := K
            E := fun n => tiles (E n) M (K n)
            measurable := fun n i => meas M hm n _ (by positivity)
            indep := fun n => tiles_indep hm (indep M hm n)
            count := count_limit hL hj.le hb
            prob := fun n => μ.real (tile (E n) M 0)
            equal := fun n i => stationary M hm n _ (by positivity)
            compact := compact M hm
            sub := ?_
            gap := ?_ }⟩
  · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    exact tiles_sub hm (bounds n hn).1
  filter_upwards [hL.eventually (eventually_gt_atTop 0), coarse,
    gap_rate (y := y) hL hs hj ha hm] with n hn hc hr
  exact (gap_bound hm (by unfold kernel; positivity) (bounds n hn).1
    (bounds n hn).2 hr.1 hc).trans hr.2

/-- Peel off durations in [q,2q], then double q. -/
theorem dyadic_scan (hd : 0 ≤ D)
    (localBound : ∀ a q : ℝ, 0 ≤ a → 1 ≤ q → μ.real (scan F a (3*q) q) ≤ D)
    (a h q : ℝ) (ha : 0 ≤ a) (hh : 0 < h) (hq : 1 ≤ q) :
    μ.real (scan F a h q) ≤ h/q * (4*D) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt h (show (1:ℝ) < 2 by norm_num)
  have hv : h < 2^n*q := hn.trans_le (le_mul_of_one_le_right (by positivity) hq)
  clear hn
  induction n generalizing q
  all_goals
    have hp : 0 < q := by linarith
    by_cases hlt : h < q
    · have he : scan F a h q = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro ω ⟨s,d,hs,hq',he,_⟩
        linarith
      rw [he, measureReal_empty]
      positivity
  · simp only [pow_zero,one_mul] at hv
    exact (hlt hv).elim
  rename_i n ih
  let K := ⌊h/q⌋₊ + 1
  let S := fun i : Fin K => scan F (a+i.val*q) (3*q) q
  have hc : scan F a h q ⊆ scan F a h (2*q) ∪ ⋃ i, S i := by
    rintro ω ⟨s,d,hs,hd',he,hf⟩
    rcases le_total (2*q) d with he' | he'
    · exact Or.inl ⟨s,d,hs,he',he,hf⟩
    have h₀ : 0 ≤ (s-a)/q := div_nonneg (sub_nonneg.mpr hs) hp.le
    let i : Fin K := ⟨⌊(s-a)/q⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith : s-a ≤ h) hp.le))⟩
    have hi : (i.val : ℝ)*q ≤ s-a := (le_div_iff₀ hp).mp (Nat.floor_le h₀)
    have hj : s-a < ((i.val : ℝ)+1)*q := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    exact Or.inr (mem_iUnion.mpr ⟨i,s,d,by linarith,hd',by linarith,hf⟩)
  have hb : μ.real (⋃ i, S i) ≤ (2*(h/q))*D := by
    refine (measureReal_iUnion_fintype_le S).trans ?_
    calc
      _ ≤ ∑ _i : Fin K, D := Finset.sum_le_sum fun i _ =>
        localBound (a+i.val*q) q (by positivity) hq
      _ = (K : ℝ)*D := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hd
        simp only [K,Nat.cast_add,Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ h/q by positivity),
          (one_le_div hp).mpr (le_of_not_gt hlt)]
  rw [pow_succ, mul_assoc] at hv
  refine (measureReal_mono (μ := μ) hc).trans ((measureReal_union_le _ _).trans
    ((add_le_add (ih (2*q) (by linarith) hv) hb).trans_eq ?_))
  ring

end OracleCount.Penalised.Extreme.Fast.ScanBlocks
