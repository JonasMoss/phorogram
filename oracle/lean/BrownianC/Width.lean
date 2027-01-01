module

public import BrownianC.Defs
public import Penalised.BrownianPeak
public import Penalised.ClockLaw
import Mathlib.Tactic

/-! # The loss of the penalised rule for any Brownian motion with a slope

Observe Y(x) = W(x) + θx²/2 on [0,m], so that dY = θx dx + dW. Partition [0,m) into bins of width at least
one. Take the partition with the largest sum of (ΔY)²/ℓ - p, and estimate θx by ΔY/ℓ on each bin. The
squared error per unit of length tends to `lossConstant θ p` in mean. `brownian_loss_limit` says so for one Brownian motion,
here it is any. Partitions are finite sets here, and lists there. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure Penalised Penalised.Local

/-- The observed path with slope θ. -/
def slopePath (θ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := w x + θ*x^2/2

/-- The score minus the price p for each bin. -/
def slopeScore (θ p : ℝ) (w : ℝ → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, ((slopePath θ w e.2 - slopePath θ w e.1)^2 / (e.2 - e.1) - p)

/-- The squared error of the fit. -/
def slopeLoss (θ : ℝ) (w : ℝ → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, ∫ x in e.1..e.2, ((slopePath θ w e.2 - slopePath θ w e.1) / (e.2 - e.1) - θ*x)^2

/-- The partitions of [a,b) with bins of width at least one. -/
def WideOn (a b : ℝ) (B : Bins) : Prop := PartOn a b B ∧ ∀ e ∈ B, 1 ≤ e.2 - e.1

/-- B has the largest score minus price on [0,T). -/
def BestWide (θ p T : ℝ) (w : ℝ → ℝ) (B : Bins) : Prop :=
  WideOn 0 T B ∧ ∀ D, WideOn 0 T D → slopeScore θ p w D ≤ slopeScore θ p w B

/-! ### Lists and sets of bins -/

theorem tiles_set {a b : ℝ} {l : List Bin} (h : Tiles a b l) :
    WideOn a b l.toFinset ∧ a ≤ b ∧ ∀ F : Bin → ℝ, ∑ e ∈ l.toFinset, F e = Local.total F l := by
  induction h with
  | nil a => exact ⟨⟨⟨by simp, by simp, by simp⟩, by simp⟩, le_rfl, by simp [Local.total]⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨⟨hp, hw⟩, hbc, hs⟩ := ih
    have hn : (a, b) ∉ l.toFinset := fun h => by
      have := (hp.proper _ h).1
      simp only at this
      linarith
    rw [List.toFinset_cons]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, by linarith, fun F => ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨le_rfl, by simp only; linarith, hbc⟩
      · obtain ⟨h1, h2, h3⟩ := hp.proper e he
        exact ⟨by linarith, h2, h3⟩
    · intro e he d hd
      rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hd with rfl | hd
      · exact .inl rfl
      · exact .inr (.inl (hp.proper d hd).1)
      · exact .inr (.inr (hp.proper e he).1)
      · exact hp.sep e he d hd
    · intro t ht
      rcases lt_or_ge t b with h | h
      · exact ⟨_, Finset.mem_insert_self _ _, ht.1, h⟩
      · obtain ⟨e, he, h1⟩ := hp.covers t ⟨h, ht.2⟩
        exact ⟨e, Finset.mem_insert_of_mem he, h1⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · simp only; linarith
      · exact hw e he
    · rw [Finset.sum_insert hn, hs F]; simp [Local.total]

theorem set_tiles {b : ℝ} {B : Bins} : ∀ {a : ℝ}, a ≤ b → WideOn a b B →
    ∃ l, Tiles a b l ∧ ∀ F : Bin → ℝ, Local.total F l = ∑ e ∈ B, F e := by
  induction B using Finset.strongInduction with
  | _ B ih =>
    intro a hab ⟨hp, hw⟩
    rcases hab.eq_or_lt with rfl | hab
    · have : B = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        have := hp.proper e he
        linarith
      exact ⟨[], .nil _, by simp [this, Local.total]⟩
    obtain ⟨⟨x, y⟩, he, hx, hy⟩ := hp.covers a ⟨le_rfl, hab⟩
    obtain ⟨h1, h2, h3⟩ := hp.proper _ he
    have h4 := hw _ he
    simp only at hx hy h1 h2 h3 h4
    obtain rfl : x = a := le_antisymm hx h1
    have hr : WideOn y b (B.erase (x, y)) := by
      refine ⟨⟨fun d hd => ?_, fun d hd d' hd' =>
        hp.sep d (Finset.mem_of_mem_erase hd) d' (Finset.mem_of_mem_erase hd'), fun t ht => ?_⟩,
        fun d hd => hw d (Finset.mem_of_mem_erase hd)⟩
      · have hd' := Finset.mem_of_mem_erase hd
        obtain ⟨b1, b2, b3⟩ := hp.proper d hd'
        refine ⟨?_, b2, b3⟩
        rcases hp.sep d hd' _ he with h | h | h
        · exact absurd h (Finset.ne_of_mem_erase hd)
        · simp only at h; linarith
        · exact h
      · obtain ⟨d, hd, h⟩ := hp.covers t ⟨h2.le.trans ht.1, ht.2⟩
        refine ⟨d, Finset.mem_erase.mpr ⟨?_, hd⟩, h⟩
        rintro rfl
        exact h.2.not_ge ht.1
    obtain ⟨l, hl, hs⟩ := ih _ (Finset.erase_ssubset he) h3 hr
    refine ⟨(x, y)::l, .cons (by linarith) hl, fun F => ?_⟩
    rw [← Finset.add_sum_erase _ _ he, ← hs F]; simp [Local.total]

/-! ### The same numbers in the library -/

variable {θ p T : ℝ} {w : ℝ → ℝ} {V : Path} {c : ℝ} {B : Bins}

theorem increment_eq (h : ∀ t, 0 ≤ t → V t = w t - c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    observation V θ b - observation V θ a = slopePath θ w b - slopePath θ w a := by
  rw [observation, observation, slopePath, slopePath, h a ha, h b hb]; ring

theorem score_eq (h : ∀ t, 0 ≤ t → V t = w t - c) (hB : PartOn 0 T B) :
    ∑ e ∈ B, score V θ p e = slopeScore θ p w B := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, -⟩ := hB.proper e he
  rw [score, increment_eq h h1 (h1.trans h2.le)]

theorem loss_eq (h : ∀ t, 0 ≤ t → V t = w t - c) (hB : PartOn 0 T B) :
    ∑ e ∈ B, integratedLoss V θ e = slopeLoss θ w B := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, -⟩ := hB.proper e he
  simp only [integratedLoss, fitted, increment_eq h h1 (h1.trans h2.le)]

/-- A best partition is a best list. -/
theorem BestWide.list {m : ℕ} (hB : BestWide θ p m w B) (h : ∀ t, 0 ≤ t → V t = w t - c) :
    ∃ l, Tiles 0 m l ∧ total (cost V θ p 0) l = value θ p 0 m V ∧
      total (integratedLoss V θ) l = slopeLoss θ w B := by
  obtain ⟨l, hl, hs⟩ := set_tiles (Nat.cast_nonneg m) hB.1
  obtain ⟨k, hk, hv⟩ := attained θ p 0 m V
  obtain ⟨hk1, -, hk2⟩ := tiles_set hk
  refine ⟨l, hl, le_antisymm ?_ (value_le θ p 0 V hl), by rw [hs, loss_eq h hB.1.1]⟩
  have h1 := hB.2 _ hk1
  rw [← score_eq h hk1.1, ← score_eq h hB.1.1, hk2, ← hs] at h1
  have h2 := hl.cost_score V θ p
  have h3 := hk.cost_score V θ p
  rw [hv]; linarith

/-- There is a best partition for every path that is continuous on [0,∞). -/
theorem bestWide_exists (θ p : ℝ) (m : ℕ) (h : ∀ t, 0 ≤ t → V t = w t - c) : ∃ B, BestWide θ p m w B := by
  obtain ⟨k, hk, hv⟩ := attained θ p 0 m V
  obtain ⟨hk1, -, hk2⟩ := tiles_set hk
  refine ⟨k.toFinset, hk1, fun D hD => ?_⟩
  obtain ⟨l, hl, hs⟩ := set_tiles (Nat.cast_nonneg m) hD
  have h1 := value_le θ p 0 V hl
  have h2 := hl.cost_score V θ p
  have h3 := hk.cost_score V θ p
  rw [← score_eq h hk1.1, ← score_eq h hD.1, hk2, ← hs]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem path_ae (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → scaledPath W 0 1 ω t = path W ω t - W 0 ω := by
  filter_upwards [scaledPath_ae h le_rfl one_pos] with ω hω t ht
  simpa [path] using hω t ht

/-- Best partitions exist for almost every path. -/
theorem bestWide_ae (h : IsBrownianReal W P) (θ p : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂P, ∃ B, BestWide θ p m (path W ω) B := by
  filter_upwards [path_ae h] with ω hω
  exact bestWide_exists θ p m hω

/-- **The loss per unit of length**, for every Brownian motion and every choice of best partitions. -/
theorem slopeLoss_tendsto (h : IsBrownianReal W P) (θ : ℝ) (hp : 0 ≤ p) {B : ℕ → Ω → Bins}
    (hB : ∀ m : ℕ, ∀ᵐ ω ∂P, BestWide θ p m (path W ω) (B m ω)) :
    Tendsto (fun m : ℕ => (∫ ω, slopeLoss θ (path W ω) (B m ω) ∂P) / m) atTop (𝓝 (lossConstant θ p)) := by
  choose l hl he using fun (n : ℕ) V => attained θ p 0 n V
  have hopt (n : ℕ) : ∀ᵐ V ∂wiener, Tiles 0 n (l n V) ∧ total (cost V θ p 0) (l n V) = value θ p 0 n V :=
    .of_forall fun V => ⟨hl n V, (he n V).symm⟩
  have hmap := scaledPath_map h le_rfl one_pos
  have hmeas := scaledPath_aemeasurable h le_rfl one_pos
  refine (brownian_loss_limit θ hp l hopt).congr fun m => ?_
  congr 1
  have hL := optimal_loss_measurable θ p m (l m) (hopt m)
  have hd := finite_deriv θ p
  rw [← hmap] at hL hd ⊢
  rw [integral_map hmeas hL]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_map hmeas hd, path_ae h, hB m] with ω h1 h2 h3
  obtain ⟨c, -, -, hc⟩ := h1 m
  obtain ⟨k, hk, hv, hs⟩ := h3.list h2
  rw [hc _ (hl m _) (he m _).symm, ← hs, hc k hk hv]

end OracleCount.BrownianC
