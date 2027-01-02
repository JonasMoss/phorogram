import MenuOrder.Chance
import MenuOrder.Redraw

/-! # New points on both sides of a flagged point -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {a b c d i j k R₀ : ℕ} {X : Fin n → ℝ}

/-- A point k with regular blocks of levels i and j. -/
structure Spot (f f' : ℝ → ℝ) (n N R₀ k i j : ℕ) : Prop where
  dens : Dens f f'
  n0 : 0 < n
  N0 : 0 < N
  odd : R₀ % 2 = 1
  low : (R₀:ℝ) * (9 * top f') ≤ N/n
  high : (N:ℝ)/n ≤ 27 * top f' * R₀
  left : rad R₀ i ≤ k
  right : k + rad R₀ j ≤ N

def lcell (N R₀ k i : ℕ) : Set ℝ := Ico (gp N (k - rad R₀ i)) (gp N k)
def rcell (N R₀ k j : ℕ) : Set ℝ := Ico (gp N k) (gp N (k + rad R₀ j))

/-- k is flagged, with first calm levels i and j. -/
def Late (f' : ℝ → ℝ) (R₀ k i j N : ℕ) (X : Fin n → ℝ) : Prop :=
  Flag X N k ∧ LL f' R₀ X N k i ∧ RR f' R₀ X N k j

theorem not_calm (hn : 0 < n) (hN : 0 < N) (h : ¬ Calm f' X N a b i) :
    lim f' i * (((b:ℝ) - a) / ((N:ℝ)/n)) ≤ cnt X N a b := by
  have hP : (0:ℝ) < (N:ℝ)/n := by positivity
  rw [Calm, not_le] at h
  rw [mul_div_assoc', div_le_iff₀ hP]; linarith

theorem calm_cnt (hn : 0 < n) (hN : 0 < N) (h : Calm f' X N a b i) :
    cnt X N a b ≤ lim f' i * (((b:ℝ) - a) / ((N:ℝ)/n)) := by
  have hP : (0:ℝ) < (N:ℝ)/n := by positivity
  rw [mul_div_assoc', le_div_iff₀ hP]; unfold Calm at h; linarith

namespace Spot
variable (s : Spot f f' n N R₀ k i j)
include s

theorem P0 : (0:ℝ) < (N:ℝ)/n := by have := s.n0; have := s.N0; positivity

theorem size (m : ℕ) : (9:ℝ)^(m-1) ≤ 27 * top f' * ((rad R₀ (m-1):ℕ) / ((N:ℝ)/n)) := by
  rw [mul_div_assoc', le_div_iff₀ s.P0]
  have := mul_le_mul_of_nonneg_left s.high (show (0:ℝ) ≤ 9^(m-1) by positivity)
  unfold rad; push_cast; linarith

theorem kpos : 0 < k := (rad_pos s.odd i).trans_le s.left

/-- **Without conditions.** -/
theorem late_prob : (iidLaw (densLaw f) n).real {X | Late f' R₀ k i j N X} ≤
    mea f N (k-1) * mea f N k / ((N:ℝ)/n)^2 * dec (max i j) := by
  have hprob := s.dens.prob
  have hP := s.P0
  have hn : (0:ℝ) < n := by exact_mod_cast s.n0
  have hN : (0:ℝ) < N := by exact_mod_cast s.N0
  have hk := s.kpos
  have hkN : k < N := by have := s.right; have := rad_pos s.odd j; omega
  have one (l : ℕ) (hl : l < N) : (Finset.univ : Finset (Fin n)).card *
      (densLaw f).real (Ico (gp N l) (gp N (l+1))) ≤ mea f N l / ((N:ℝ)/n) := by
    have h := mass_eq s.dens s.N0 l.le_succ hl
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h
    rw [Finset.card_univ, Fintype.card_fin, ← h]
    exact le_of_eq (by field_simp)
  have sub {a b m : ℕ} (hab : a ≤ b) (hb : b ≤ N) : (Finset.univ : Finset (Fin n)).card *
      (densLaw f).real (Ico (gp N a) (gp N b)) ≤ (1 + eta m) * lim f' m * (((b:ℝ)-a) / ((N:ℝ)/n)) := by
    have h := mass_le s.dens s.N0 hab hb
    have h0 : (0:ℝ) ≤ (b:ℝ) - a := sub_nonneg.2 (by exact_mod_cast hab)
    have ht := top_ge f'
    have h2 : top f' ≤ (1 + eta m) * lim f' m := by
      have := lim_ge f' m
      have := eta_pos m
      nlinarith
    rw [Finset.card_univ, Fintype.card_fin]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [mul_div_assoc', le_div_iff₀ hP]
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hdis : Disjoint (Ico (gp N (k-1)) (gp N (k-1+1))) (Ico (gp N k) (gp N (k+1))) := by
    rw [Nat.sub_add_cancel hk]
    exact disjoint_left.2 fun x h h' => (h.2.trans_le h'.1).false
  have main (m : ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hr : 0 < m → (b:ℝ) - a = (rad R₀ (m-1):ℕ))
      (hc : ∀ X : Fin n → ℝ, Late f' R₀ k i j N X → 0 < m → ¬ Calm f' X N a b (m-1)) :
      (iidLaw (densLaw f) n).real {X | Late f' R₀ k i j N X} ≤
        mea f N (k-1) * mea f N k / ((N:ℝ)/n)^2 * dec m := by
    have h := pair_dec (f' := f') (ρ := densLaw f) Finset.univ Finset.univ Finset.univ
      (E₁ := Ico (gp N (k-1)) (gp N (k-1+1))) (E₂ := Ico (gp N k) (gp N (k+1)))
      (D := Ico (gp N a) (gp N b)) measurableSet_Ico measurableSet_Ico
      measurableSet_Ico (fun _ _ _ => hdis) (one (k-1) (by omega)) (one k hkN) m
      (y := ((b:ℝ)-a) / ((N:ℝ)/n)) (fun hm => by rw [hr hm]; exact s.size m) (fun _ => sub hab hb)
    refine le_trans (measureReal_mono ?_) (h.trans (le_of_eq ?_))
    · intro X hX
      obtain ⟨p, hp⟩ := hX.1.2.1
      obtain ⟨q, hq⟩ := hX.1.2.2
      exact ⟨⟨p, Finset.mem_univ _, hp⟩, ⟨q, Finset.mem_univ _, hq⟩,
        fun hm => not_calm s.n0 s.N0 (hc X hX hm)⟩
    · rw [div_mul_div_comm, sq]
  rcases le_total i j with h | h
  · rw [max_eq_right h]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact main j k k le_rfl hkN.le (fun h => by omega) fun _ _ h => by omega
    · refine main j k (k + rad R₀ (j-1)) (by omega) ?_ (fun _ => by push_cast; ring)
        fun X hX hj => hX.2.2.2.2 _ (by omega)
      have := rad_mono R₀ (Nat.sub_le j 1); have := s.right; omega
  · rw [max_eq_left h]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact main i k k le_rfl hkN.le (fun h => by omega) fun _ _ h => by omega
    · have h2 := rad_mono R₀ (Nat.sub_le i 1)
      have h3 := s.left
      exact main i (k - rad R₀ (i-1)) k (by omega) hkN.le
        (fun _ => by rw [Nat.cast_sub (by omega)]; ring) fun X hX hj => hX.2.1.2.2 _ (by omega)

end Spot

/-! ### New points -/

variable {U V J : Set ℝ} {Y : Fin n → ℝ × ℝ}

theorem redraw_left (hd : Disjoint U V) (hY : ∀ i, Y i ∈ U ×ˢ V) (hJ : J ⊆ U) (p : Fin n) :
    redraw U V X Y p ∈ J ↔ X p ∈ U ∧ (Y p).1 ∈ J := by
  unfold redraw renew
  split_ifs with h h'
  · simp [h]
  · have : (Y p).2 ∉ J := fun h2 => disjoint_left.1 hd (hJ h2) (hY p).2
    simp [this, h]
  · have : X p ∉ J := fun h2 => h (hJ h2)
    simp [this, h]

theorem redraw_right (hd : Disjoint U V) (hY : ∀ i, Y i ∈ U ×ˢ V) (hJ : J ⊆ V) (p : Fin n) :
    redraw U V X Y p ∈ J ↔ X p ∈ V ∧ (Y p).2 ∈ J := by
  unfold redraw renew
  split_ifs with h h'
  · have h1 : (Y p).1 ∉ J := fun h2 => disjoint_left.1 hd (hY p).1 (hJ h2)
    have h2 : X p ∉ V := fun h2 => disjoint_left.1 hd h h2
    simp [h1, h2]
  · simp [h']
  · have : X p ∉ J := fun h2 => h' (hJ h2)
    simp [this, h']

theorem redraw_mixed (hY : ∀ p, Y p ∈ lcell N R₀ k i ×ˢ rcell N R₀ k j) :
    Mixed X (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y) N (k - rad R₀ i) k (k + rad R₀ j) := by
  intro p
  unfold redraw renew
  split_ifs with h h'
  · exact Or.inr (Or.inl ⟨h, (hY p).1⟩)
  · exact Or.inr (Or.inr ⟨h', (hY p).2⟩)
  · exact Or.inl rfl

theorem cells_disjoint (N R₀ k i j : ℕ) : Disjoint (lcell N R₀ k i) (rcell N R₀ k j) :=
  disjoint_left.2 fun _ h h' => (h.2.trans_le h'.1).false

theorem new_inside {μ : Measure ℝ} [IsProbabilityMeasure μ] (hU : MeasurableSet U)
    (hV : MeasurableSet V) (h1 : μ U ≠ 0) (h2 : μ V ≠ 0) (n : ℕ) :
    ∀ᵐ Y ∂newPi μ U V n, ∀ i, Y i ∈ U ×ˢ V := by
  have p1 := cond_isProbabilityMeasure h1
  have p2 := cond_isProbabilityMeasure h2
  have : IsProbabilityMeasure (newLaw μ U V) := by unfold newLaw; infer_instance
  refine ae_all_iff.2 fun i => ?_
  have h3 : ∀ᵐ y ∂newLaw μ U V, y ∈ U ×ˢ V := by
    unfold newLaw
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (μ := μ) hU),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (μ := μ) hV)] with y ha hb using ⟨ha, hb⟩
  exact (measurePreserving_eval (fun _ : Fin n => newLaw μ U V) i).quasiMeasurePreserving.ae h3

theorem real_mono_ae {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} [IsFiniteMeasure ρ] {s t : Set Θ}
    (h : ∀ᵐ x ∂ρ, x ∈ s → x ∈ t) : ρ.real s ≤ ρ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

end OracleCount.MenuOrder
