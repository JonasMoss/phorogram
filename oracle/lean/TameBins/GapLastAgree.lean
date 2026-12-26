module

public import TameBins.GapLastAgreeList
import Mathlib.Tactic

/-!
# Agreement between two common knots at observations

`sureAgree_of`: `SureAgree` from `ChainLeast` and `ChainDiffer`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Types
open FreeCuts (Knot loss)
open Gap (IsBest)
open Edge (Kind)

variable {n : ℕ} {k : Kind} {f : ℝ → ℝ} {R : ℝ} {Z : Set ℝ} {L : List ℕ → ℝ → ℝ → ℝ}

theorem losses (hC : ChainLeast) (hF : ChainDiffer) (hN : Near k f R) (hn : 0 < n) :
    Losses (zone R k) (least f n) n := by
  refine ⟨hn, isOpen_zone R k, ordConnected_zone R k, fun c hc => (hC k f R n c hN hn hc).1,
    fun c hc a ha => ?_, fun c c' hc hc' h => hF k f R n c c' hN hn hc hc' h⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : Tendsto (fun x => (c.sum : ℝ) ^ 2 / n ^ 2 - (x - a) * (2 * c.sum / n * f a)) (𝓝[>] a)
      (𝓝 ((c.sum : ℝ) ^ 2 / n ^ 2)) := by
    have : Continuous fun x => (c.sum : ℝ) ^ 2 / n ^ 2 - (x - a) * (2 * c.sum / n * f a) := by
      fun_prop
    simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ x in 𝓝[>] a, a < x ∧ x ∈ zone R k :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((isOpen_zone R k).mem_nhds ha))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [h2] with x hx
  all_goals
    have h3 := ((hC k f R n c hN hn hc).2 a ha x hx.2 hx.1).2.2.2
    have h4 : 0 < x - a := sub_pos.2 hx.1
    have e : (x - a) * ((c.sum : ℝ) ^ 2 / (n ^ 2 * (x - a))) = (c.sum : ℝ) ^ 2 / n ^ 2 := by
      field_simp
  · have := mul_le_mul_of_nonneg_left h3.1 h4.le
    rwa [mul_sub, e] at this
  · have := mul_le_mul_of_nonneg_left h3.2 h4.le
    rwa [e] at this

/-- **Almost all samples are good.** -/
theorem ae_good (hL : Losses Z L n) : ∀ᵐ X ∂samples f n, Good Z L X := by
  have ac : samples f n ≪ volume := FreeCuts.sampleLaw_ac f n
  have h1 : ∀ᵐ X : Fin n → ℝ, ∀ i c o d m t c' o' t', Valid Z X i ((c, o) :: (d, m) :: t) →
      Valid Z X i ((c', o') :: t') → X o < X o' →
        val L X i ((c, o) :: (d, m) :: t) ≠ val L X i ((c', o') :: t') := by
    simp only [ae_all_iff (ι := Fin n), ae_all_iff (ι := List ℕ),
      ae_all_iff (ι := List (List ℕ × Fin n))]
    intro i c o d m t c' o' t'
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_jump hL i c o d m t c' o' t')]
      with X hX a b e hv
    exact hX ⟨⟨⟨a, b⟩, e⟩, sub_eq_zero.2 hv⟩
  have h2 : ∀ᵐ X : Fin n → ℝ, ∀ i c o d m t c' d' m' t', c.sum ≠ c'.sum →
      Valid Z X i ((c, o) :: (d, m) :: t) → Valid Z X i ((c', o) :: (d', m') :: t') →
        val L X i ((c, o) :: (d, m) :: t) ≠ val L X i ((c', o) :: (d', m') :: t') := by
    simp only [ae_all_iff (ι := Fin n), ae_all_iff (ι := List ℕ),
      ae_all_iff (ι := List (List ℕ × Fin n))]
    intro i c o d m t c' d' m' t'
    by_cases hc : c.sum = c'.sum
    · exact .of_forall fun X h => absurd hc h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_sum hL i c o d m t c' d' m' t' hc)]
      with X hX _ a b hv
    exact hX ⟨⟨⟨a, b⟩, mem_univ _⟩, sub_eq_zero.2 hv⟩
  have h3 : ∀ᵐ X : Fin n → ℝ, ∀ i o c c', Full c → Full c' → c ≠ c' → X i ∈ Z → X o ∈ Z →
      X i < X o → L c (X i) (X o) ≠ L c' (X i) (X o) := by
    simp only [ae_all_iff (ι := Fin n), ae_all_iff (ι := List ℕ)]
    intro i o c c'
    by_cases h : Full c ∧ Full c' ∧ c ≠ c' ∧ i ≠ o
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_pair hL h.1 h.2.1 h.2.2.1 h.2.2.2)]
        with X hX _ _ _ a b e hv
      exact hX ⟨⟨a, b, e⟩, sub_eq_zero.2 hv⟩
    · refine .of_forall fun X a b d _ _ e => absurd ⟨a, b, d, ?_⟩ h
      rintro rfl
      exact lt_irrefl _ e
  filter_upwards [ae_injective f n, ac.ae_le h1, ac.ae_le h2, ac.ae_le h3] with X a b c d
  exact ⟨a, b, c, d⟩

/-- **Agreement between two common knots at observations.** -/
theorem _root_.TameBins.Last.sureAgree_of (hC : ChainLeast) (hF : ChainDiffer) : SureAgree := by
  intro k f R D n hN hf hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine .of_forall fun X s s' _ _ p q _ _ _ hp => ?_
    obtain ⟨i, -⟩ := hp
    exact i.elim0
  filter_upwards [ae_good (f := f) (losses hC hF hN hn)] with X hX s s' hs hs' p q hp hq hpq op oq
    p1 q1 p2 q2 o1 o2 z hz
  obtain ⟨i, hi⟩ := op
  obtain ⟨a, k₀⟩ := p
  obtain rfl : X i = a := hi
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hs.1.chain p1 q1 hpq
  obtain ⟨u', m', v', rfl⟩ := Gap.exists_split hs'.1.chain p2 q2 hpq
  have ty {u m v : List Knot} (h : IsBest f D X (u ++ (X i, k₀) :: (m ++ q :: v)))
      (ho : FullIn (X i) q.1 (u ++ (X i, k₀) :: (m ++ q :: v))) :
      ∃ t, Valid (zone R k) X i t ∧ HasType f X i k₀ t ((X i, k₀) :: (m ++ [q])) := by
    have hb := Gap.isBest_part h
    refine exists_type hf hD.interval hn (ordConnected_zone R k)
      (fun x hx => (hN.anal x hx).continuousAt)
      (fun c a b m s hc ha hb hab hs hst => ((hC k f R n c hN hn hc).2 a ha b hb hab).2.2.1 m s hs hst)
      _ _ i k₀ le_rfl hp hq oq (fun u₁ y z v₁ e => ?_) hb
    have e' : u ++ (X i, k₀) :: (m ++ q :: v) = (u ++ u₁) ++ y :: z :: (v₁ ++ v) := by
      have : u ++ (X i, k₀) :: (m ++ q :: v) = u ++ ((X i, k₀) :: (m ++ [q])) ++ v := by simp
      rw [this, e]; simp
    have hpl := Rest.seg_places hb.1
    exact ho _ y z _ e' (hpl y (by rw [e]; simp)).1 (hpl z (by rw [e]; simp)).2
  obtain ⟨t, v1, t1⟩ := ty hs o1
  obtain ⟨t', v2, t2⟩ := ty hs' o2
  have key := t1.agree hX (fun c a b m hc ha hb hab =>
    ((hC k f R n c hN hn hc).2 a ha b hb hab).2.1 m) t2 v1 v2 (Gap.isBest_part hs)
    (Gap.isBest_part hs')
  have part {u m v : List Knot} (h : IsBest f D X (u ++ (X i, k₀) :: (m ++ q :: v))) :
      z ∈ u ++ (X i, k₀) :: (m ++ q :: v) ↔ z ∈ (X i, k₀) :: (m ++ [q]) := by
    obtain ⟨-, a, -, b⟩ := Gap.places h.1.chain
    have ha : z ∉ u := fun h => (a z h).not_ge hz.1
    have hb : z ∉ v := fun h => (b z h).not_ge hz.2
    simp [ha, hb]
  rw [part hs, part hs', key]

end TameBins.Last.Types
