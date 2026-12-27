module
public import Penalised.FastSlopeSumTrial
import Mathlib.Tactic

/-! Integrating a short-bin surcharge. See oracle/notes/response-pressure.md,
Integration and the remaining long-only target. The comparison uses only
one side of each count estimate, on a fixed finite set of surcharges and
on the tail. The functions need no measurability in the surcharge. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMesh
open Real Set Filter Topology

variable {P Q m r : ℝ → ℝ} {a b d η ε δ T K C c L D : ℝ} {n : ℕ}

/-- In these hypotheses pressures and counts are multiplied by L/D. -/
structure Bounds (P Q m r : ℝ → ℝ) (T C c δ : ℝ) : Prop where
  left : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → P a - P b ≤ (b-a)*m a + δ
  right : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → (b-a)*r b ≤ Q a - Q b + δ
  upper : ∀ a ∈ Icc 0 T, 0 ≤ m a ∧ m a ≤ C*(exp (-c*a) + δ)
  lower : ∀ a ∈ Icc 0 T, 0 ≤ r a

def drop (P Q : ℝ → ℝ) (a b : ℝ) := (P a - P b) - (Q a - Q b)

theorem compact (h : Bounds P Q m r T C c δ) (hd : 0 < d) (ht : n*d ≤ T)
    (hz : ∀ j ∈ Finset.range n, m ((j+1:ℕ)*d) - r ((j+1:ℕ)*d) ≤ η) :
    drop P Q 0 (n*d) ≤ d*(m 0 - m (n*d)) + n*(d*η+2*δ) := by
  unfold drop
  induction n with
  | zero => simp
  | succ j ih =>
    have he : ((j+1:ℕ):ℝ)*d = j*d + d := by push_cast; ring
    have hj : j*d ≤ ((j+1:ℕ):ℝ)*d := by rw [he]; linarith
    have h₀ : (0:ℝ) ≤ j*d := by positivity
    have hp := h.left _ _ h₀ hj ht
    have hq := h.right _ _ h₀ hj ht
    rw [show ((j+1:ℕ):ℝ)*d - j*d = d by linarith] at hp hq
    have h₁ := ih (hj.trans ht) (fun i hi => hz i (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    have h₂ := mul_le_mul_of_nonneg_left (hz j (Finset.mem_range.mpr (Nat.lt_succ_self j))) hd.le
    push_cast at hp hq h₂ ⊢
    linarith only [hp,hq,h₁,h₂]

def factor (C c : ℝ) := C/(1-exp (-c))

theorem factor_nonneg (hC : 0 ≤ C) (hc : 0 < c) : 0 ≤ factor C c :=
  div_nonneg hC (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)))

theorem tail (h : Bounds P Q m r T C c δ) (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hat : a ≤ T) (hn : T ≤ a+n) :
    drop P Q a T ≤ factor C c*exp (-c*a) + n*((C+2)*δ) := by
  have hf := factor_nonneg hC hc
  have hstep : 0 ≤ (C+2)*δ := by positivity
  induction n generalizing a with
  | zero =>
    have he : a = T := hat.antisymm (by simpa using hn)
    rw [he]
    simp only [drop,sub_self,Nat.cast_zero,zero_mul,add_zero]
    positivity
  | succ n ih =>
    have hb (b : ℝ) (hle : a ≤ b) (hb : b ≤ T) (hs : b ≤ a+1) :
        drop P Q a b ≤ C*exp (-c*a) + (C+2)*δ := by
      obtain ⟨hm,hu⟩ := h.upper a ⟨ha,hat⟩
      have h₁ := mul_le_of_le_one_left hm (show b-a ≤ 1 by linarith)
      have h₂ := mul_nonneg (sub_nonneg.mpr hle) (h.lower b ⟨ha.trans hle,hb⟩)
      unfold drop
      linarith only [h₁,h₂,h.left a b ha hle hb,h.right a b ha hle hb,hu]
    have eq : C*exp (-c*a) + factor C c*exp (-c*(a+1)) = factor C c*exp (-c*a) := by
      have hx := div_mul_cancel₀ C
        (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).ne'
      rw [mul_add (-c),mul_one,exp_add]
      unfold factor
      linarith only [congrArg (fun z => z*exp (-c*a)) hx]
    push_cast at hn ⊢
    rcases le_total T (a+1) with ht|ht
    · linarith only [hb T hat le_rfl ht,eq,mul_nonneg hf (exp_pos (-c*(a+1))).le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hstep]
    have h₁ := ih (by linarith : 0 ≤ a+1) ht (by linarith)
    have h₂ := hb (a+1) (by linarith) ht le_rfl
    unfold drop at *
    linarith only [h₁,h₂,eq]

theorem finite (h : Bounds P Q m r T C c δ) (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hd : 0 < d) (ht : n*d ≤ T)
    (hz : ∀ j ∈ Finset.range n, m ((j+1:ℕ)*d) - r ((j+1:ℕ)*d) ≤ η) :
    drop P Q 0 T ≤ d*C + n*d*η + factor C c*exp (-c*(n*d)) +
      (d*C + 2*n + C+2)*δ + (C+2)*T*δ := by
  have ha : (0:ℝ) ≤ n*d := by positivity
  have h₁ := compact h hd ht hz
  have h₂ := tail h hC hc hδ ha ht
    ((Nat.le_ceil T).trans (le_add_of_nonneg_left ha))
  have h₃ := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (ha.trans ht)).le
    (show 0 ≤ (C+2)*δ by positivity)
  have h₄ := (h.upper 0 ⟨le_rfl,ha.trans ht⟩).2
  rw [mul_zero,exp_zero] at h₄
  have h₅ := (h.upper (n*d) ⟨ha,ht⟩).1
  unfold drop at *
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ hd.le,mul_nonneg hd.le h₅]

/-- Original units per unit tile length. A one-unit fit costs 1/L⁴
since the tile has length h L⁴ and pressure includes a factor h. -/
structure Counts (P Q m r : ℝ → ℝ) (L D K C c : ℝ) : Prop where
  left : ∀ a b, 0 ≤ a → a ≤ b → b ≤ K*L → P a - P b ≤ (b-a)*m a + 1/L^4
  right : ∀ a b, 0 ≤ a → a ≤ b → b ≤ K*L → (b-a)*r b ≤ Q a - Q b + 1/L^4
  upper : ∀ a ∈ Icc 0 (K*L), 0 ≤ m a ∧ m a ≤ C*exp (-c*a)*D/L + C/L^3
  lower : ∀ a ∈ Icc 0 (K*L), 0 ≤ r a

def scale (L D : ℝ) (P : ℝ → ℝ) := fun x => L/D * P x

theorem Counts.scaled (h : Counts P Q m r L D K C c) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hC : 0 ≤ C) :
    Bounds (scale L D P) (scale L D Q) (scale L D m) (scale L D r) (K*L) C c (1/L^2) := by
  have hp := zero_lt_one.trans_le hL
  have hd := zero_lt_one.trans_le hD
  have hs := div_nonneg hp.le hd.le
  have ht : L/D * (1/L^4) ≤ 1/L^2 := by
    field_simp
    simpa using one_le_mul_of_one_le_of_one_le hL hD
  unfold scale
  constructor
  · intro a b ha hb hk
    linarith only [ht,mul_le_mul_of_nonneg_left (h.left a b ha hb hk) hs]
  · intro a b ha hb hk
    linarith only [ht,mul_le_mul_of_nonneg_left (h.right a b ha hb hk) hs]
  · intro a ha
    obtain ⟨hm,hu⟩ := h.upper a ha
    refine ⟨mul_nonneg hs hm,(mul_le_mul_of_nonneg_left hu hs).trans ?_⟩
    rw [mul_add,mul_add]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    have h₁ : L/D ≤ L := div_le_self hp.le hD
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C/L^3)).trans_eq (by field_simp)
  exact fun a ha => mul_nonneg hs (h.lower a ha)

/-- One finite test set suffices simultaneously for all sufficiently large L.
Its spacing, cardinality and tolerance can be chosen before selecting the
tile, the pressure functions or the sequence of prices. -/
theorem tests (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) (he : 0 < ε) :
    ∃ d > (0:ℝ), ∃ n : ℕ, ∃ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {D : ℝ}, 1 ≤ D → ∀ {P Q m r : ℝ → ℝ}, Counts P Q m r L D K C c →
      (∀ j ∈ Finset.range n, L*(m ((j+1:ℕ)*d) - r ((j+1:ℕ)*d)) ≤ η*D) →
      L * drop P Q 0 (K*L) ≤ ε*D := by
  let d := ε/4/C
  have hd : 0 < d := by unfold d; positivity
  have hε : 0 < ε/4 := by positivity
  have hz : Tendsto (fun n : ℕ => factor C c*exp (-c*(n*d))) atTop (𝓝 0) := by
    have hn := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd).const_mul_atTop hc
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hn)).const_mul (factor C c)
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  let η := ε/4/(n*d+1)
  have hη : 0 < η := by unfold η; positivity
  let A := d*C + 2*n + C+2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨d,hd,n,η,hη,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (n*d/K),
    eventually_ge_atTop ((A+(C+2)*K)/(ε/4))] with L hL ht hδ D hD P Q m r h hmatch
  have hp := zero_lt_one.trans_le hL
  have hd' := zero_lt_one.trans_le hD
  have ht' : (n:ℝ)*d ≤ K*L := (div_le_iff₀' hK).mp ht
  have hmatch' (j) (hj : j ∈ Finset.range n) :
      scale L D m ((j+1:ℕ)*d) - scale L D r ((j+1:ℕ)*d) ≤ η := by
    rw [scale,scale,← mul_sub,div_mul_eq_mul_div,div_le_iff₀ hd']
    exact hmatch j hj
  have hf := finite (h.scaled hL hD hC.le) hC.le hc (by positivity) hd ht' hmatch'
  have h₁ : d*C = ε/4 := div_mul_cancel₀ _ hC.ne'
  have h₂ : (n:ℝ)*d*η ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have h₃ : A*(1/L^2) + (C+2)*(K*L)*(1/L^2) ≤ ε/4 := by
    have hu : (A+(C+2)*K)/L ≤ ε/4 := (div_le_iff₀ hp).mpr ((div_le_iff₀' hε).mp hδ)
    refine le_trans ?_ hu
    field_simp
    linarith only [le_mul_of_one_le_right hA.le hL]
  have h₄ : drop (scale L D P) (scale L D Q) 0 (K*L) ≤ ε := by
    unfold A at h₃
    linarith only [hf,h₁,h₂,h₃,hn]
  apply (div_le_iff₀ hd').mp
  rw [← div_mul_eq_mul_div]
  unfold drop scale at *
  linarith only [h₄]

/-- The predicate ok i t can vary arbitrarily with the row, for instance
to select the tiles lying strictly inside a given slope. -/
theorem uniform {ι : Type*} {ok : ℕ → ι → Prop}
    {P Q m r : ℕ → ι → ℝ → ℝ} {L D : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hD : ∀ᶠ i in atTop, 1 ≤ D i)
    (hK : 0 < K) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ᶠ i in atTop, ∀ t, ok i t →
      Counts (P i t) (Q i t) (m i t) (r i t) (L i) (D i) K C c)
    (hm : ∀ q > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ i in atTop, ∀ t, ok i t →
      L i * (m i t q - r i t q) ≤ η * D i)
    (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t, ok i t → L i * ((P i t 0 - P i t (K*L i)) -
      (Q i t 0 - Q i t (K*L i))) ≤ ε*D i := by
  obtain ⟨d,hd,n,η,hη,hg⟩ := tests hK hC hc he
  have hu := (eventually_all_finset (Finset.range n)).mpr fun j _ =>
    hm ((j+1:ℕ)*d) (by positivity) η hη
  filter_upwards [hD,h,hL.eventually hg,hu] with i hi hh h₁ h₂ t ht
  exact h₁ hi (hh t ht) fun j hj => h₂ j hj t ht

end OracleCount.Penalised.Extreme.Fast.SlopeSumMesh
