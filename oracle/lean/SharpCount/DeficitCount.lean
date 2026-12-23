module

public import SharpCount.DeficitCharge
public import SharpCount.DeficitGain
public import SharpCount.BorelCompleted
import Mathlib.Tactic

/-! # A bound for the number of contacts

The pieces of a near fit are sorted: those that leave the good intervals, those in high bins, long
ones, those with an observation close to the contact, those where the slope of the pilot is bad,
and the others, which allow a gain. The bound holds for one sample and one near fit. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {B P : Bins} {f g : ℝ → ℝ} {τ : ℝ}

theorem weakUps_eq_of_histogram (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (h : ∀ x ∈ Ico (0:ℝ) 1, histogram X P x = histogram X B x) (β : ℝ) (I : Set ℝ) :
    weakUps β X P I = weakUps β X B I := by
  unfold weakUps
  congr 1
  ext i
  simp only [mem_ofPred_eq, gap_congr h (Ioo_subset_Icc_self (hX i))]

/-- The up-crossings that an interval q of K contributes to the bound for the contacts. -/
def badUps (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (β T : ℝ) (D : Finset (ℝ × ℝ)) (S : Finset ℝ)
    (q : ℝ × ℝ) : ℕ :=
  2*weakUps β X B (Icc q.1 q.2) + ups X B ((⋃ p ∈ D, Icc p.1 p.2) ∩ Icc q.1 q.2) +
    ups X B {x ∈ Icc q.1 q.2 | ∃ s ∈ S, T*prim f x ∈ Icc s (s+1)}

theorem card_five {N₁ N₂ N₃ N₄ N₅ : Finset ℝ} {a b : ℕ} (h₁ : N₁.card ≤ a) (h₄ : N₄.card ≤ b) :
    (N₁ ∪ (N₂ ∪ (N₃ ∪ (N₄ ∪ N₅)))).card ≤ a + N₂.card + N₃.card + b + N₅.card := by
  have a1 := Finset.card_union_le N₁ (N₂ ∪ (N₃ ∪ (N₄ ∪ N₅)))
  have a2 := Finset.card_union_le N₂ (N₃ ∪ (N₄ ∪ N₅))
  have a3 := Finset.card_union_le N₃ (N₄ ∪ N₅)
  have a4 := Finset.card_union_le N₄ N₅
  omega

/-- **The contacts of a near fit**, for one sample. The hypothesis `hgain` is the conclusion of
`card_gain`, and `hbad` says that a short piece with a bad slope lies in D or has its times in the
windows S. -/
theorem contacts_card {c c₁ M β T : ℝ} (hB : PilotNear g X B τ) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (hf : Continuous (ext f)) (hfM : ∀ x, ext f x ≤ M/2) (hM : 0 < M)
    (hβ1 : β < 1) (hT : 0 < T) (hc₁ : 0 < c₁) {K G D : Finset (ℝ × ℝ)} {S : Finset ℝ}
    {a : ℝ × ℝ → ℝ} (hG : ∀ p ∈ G, c ≤ |a p| ∧ ∃ q ∈ K, q.1 ≤ p.1 ∧ p.2 ≤ q.2)
    (hgain : ∀ (P : Bins) (N : Finset ℝ) (u v h a : ℝ → ℝ), PilotNear g X P τ →
      (∀ x ∈ N, Piece X P (u x) x (v x) (h x) ∧ c ≤ |a x| ∧ h x ≤ M ∧
        (∫ z in (u x)..(v x), |deriv g z - a x|) ≤ |a x|/4*(v x - u x) ∧
        (0 < a x → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧
        (a x < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x)) → c₁*N.card ≤ 2*(n:ℝ)^3*τ)
    (hbad : ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → u < v → 2/(n*M) ≤ v-u → v-u ≤ 1/T →
      |a p|/4*(v-u) < (∫ z in u..v, |deriv g z - a p|) →
      Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) ∨ ∀ x ∈ Icc u v, ∃ s ∈ S, T*prim f x ∈ Icc s (s+1)) :
    ((contacts X B).ncard : ℝ) ≤ ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card +
      4*(n*histLoss f X B)/M + 2*T + ∑ q ∈ K, (badUps f X B β T D S q : ℝ) +
      2*(n:ℝ)^3*τ/c₁ := by
  classical
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  obtain ⟨P, hP, hh, h0, -⟩ := exists_noContact hB.1 hX0
  have hPN : PilotNear g X P τ := ⟨hP, fun Q hQ => by rw [histLoss_congr hh]; exact hB.2 Q hQ⟩
  have hfin := contacts_finite hB.1 hX0
  set N := hfin.toFinset
  have hcard : (contacts X B).ncard = N.card := ncard_eq_toFinset_card _ hfin
  have hpiece (x) (hx : x ∈ N) := contact_piece hP hB.1 h0 hh (hfin.mem_toFinset.mp hx)
  choose! u v h hN using hpiece
  have hF (Q : ℝ → Prop) [DecidablePred Q] : N.filter Q ⊆ N := Finset.filter_subset _ _
  have sub {N' : Finset ℝ} (h' : N' ⊆ N) : ∀ x ∈ N', Piece X P (u x) x (v x) (h x) :=
    fun x hx => hN x (h' hx)
  let N₁ := N.filter fun x => ∀ p ∈ G, ¬ (p.1 ≤ u x ∧ v x ≤ p.2)
  let N₂ := N.filter fun x => M < h x
  let N₃ := N.filter fun x => 1/T ≤ v x - u x
  let In (q : ℝ × ℝ) (x : ℝ) : Prop := Icc (u x) (v x) ⊆ Icc q.1 q.2
  let N₄ (q : ℝ × ℝ) := N.filter fun x => In q x ∧ ∃ i, X i ∈ Ico x (x + β/(n*h x))
  let N₅ (q : ℝ × ℝ) := N.filter fun x => In q x ∧ ∃ i, X i ∈ Ico (x - β/(n*h x)) x
  let N₆ (q : ℝ × ℝ) := N.filter fun x => In q x ∧ Icc (u x) (v x) ⊆ ⋃ p ∈ D, Icc p.1 p.2
  let N₇ (q : ℝ × ℝ) := N.filter fun x => In q x ∧
    ∀ y ∈ Icc (u x) (v x), ∃ s ∈ S, T*prim f y ∈ Icc s (s+1)
  let N₈ := N.filter fun x => ∃ p ∈ G, h x ≤ M ∧
    (∫ z in (u x)..(v x), |deriv g z - a p|) ≤ |a p|/4*(v x - u x) ∧
    (0 < a p → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧ (a p < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x)
  have hsub : N ⊆ N₁ ∪ (N₂ ∪ (N₃ ∪ ((K.biUnion fun q => N₄ q ∪ (N₅ q ∪ (N₆ q ∪ N₇ q))) ∪ N₈))) := by
    intro x hx
    have p := hN x hx
    obtain ⟨-, l1, l2, -⟩ := p.lt hP
    simp only [N₁, N₂, N₃, N₄, N₅, N₆, N₇, N₈, Finset.mem_union, Finset.mem_filter,
      Finset.mem_biUnion, hx, true_and]
    by_cases c1 : ∀ p ∈ G, ¬ (p.1 ≤ u x ∧ v x ≤ p.2)
    · exact .inl c1
    by_cases c2 : M < h x
    · exact .inr (.inl c2)
    by_cases c3 : 1/T ≤ v x - u x
    · exact .inr (.inr (.inl c3))
    push Not at c1 c2 c3
    obtain ⟨p', hp', p1, p2⟩ := c1
    obtain ⟨-, q, hq, q1, q2⟩ := hG p' hp'
    have hIn : In q x := Icc_subset_Icc (q1.trans p1) (p2.trans q2)
    refine .inr (.inr (.inr ?_))
    by_cases c4 : ∃ i, X i ∈ Ico x (x + β/(n*h x))
    · exact .inl ⟨q, hq, .inl ⟨hIn, c4⟩⟩
    by_cases c5 : ∃ i, X i ∈ Ico (x - β/(n*h x)) x
    · exact .inl ⟨q, hq, .inr (.inl ⟨hIn, c5⟩)⟩
    push Not at c4 c5
    rcases le_or_gt (∫ z in (u x)..(v x), |deriv g z - a p'|) (|a p'|/4*(v x - u x)) with c6 | c6
    · exact .inr ⟨p', hp', c2, c6, fun _ => c4, fun _ => c5⟩
    have hn : (0:ℝ) < n := by exact_mod_cast mass_pos_nat (p.occ_left hP)
    have hw : 2/(n*M) ≤ v x - u x := by
      obtain ⟨w1, w2⟩ := p.width hP
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2
        (sub_pos.mpr (l1.trans l2)).le) hn.le
      linarith
    rcases hbad p' hp' _ _ p1 p2 (l1.trans l2) hw c3.le c6 with c7 | c7
    · exact .inl ⟨q, hq, .inr (.inr (.inl ⟨hIn, c7⟩))⟩
    · exact .inl ⟨q, hq, .inr (.inr (.inr ⟨hIn, c7⟩))⟩
  have ue (I : Set ℝ) := ups_eq_of_histogram hX hh I
  have b1 : N₁.card ≤ ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card := by
    rw [← ue]
    exact card_leaving hP hX0 hi (sub (hF _)) G fun x hx => (Finset.mem_filter.mp hx).2
  have b2 : (N₂.card:ℝ) ≤ 4*(n*histLoss f X B)/M := by
    rw [le_div_iff₀ hM, mul_comm, ← histLoss_congr hh, ← histLoss_ext, hP.histLoss_cont X hf]
    exact card_high hP (sub (hF _)) hf hM hfM fun x hx => (Finset.mem_filter.mp hx).2
  have b3 : (N₃.card:ℝ) ≤ 2*T := by
    have := card_long (w := 1/T) hP (sub (hF _)) fun x hx => (Finset.mem_filter.mp hx).2
    rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ hT] at this
  have b4 (q : ℝ × ℝ) : (N₄ q ∪ (N₅ q ∪ (N₆ q ∪ N₇ q))).card ≤ badUps f X B β T D S q := by
    have d4 : (N₄ q).card ≤ weakUps β X B (Icc q.1 q.2) := by
      rw [← weakUps_eq_of_histogram hX hh]
      exact card_weak_right hP hX0 (sub (hF _)) hβ1 (fun x hx => (Finset.mem_filter.mp hx).2.1)
        fun x hx => (Finset.mem_filter.mp hx).2.2
    have d5 : (N₅ q).card ≤ weakUps β X B (Icc q.1 q.2) := by
      rw [← weakUps_eq_of_histogram hX hh]
      exact card_weak_left hP hX0 hi (sub (hF _)) hβ1 (fun x hx => (Finset.mem_filter.mp hx).2.1)
        fun x hx => (Finset.mem_filter.mp hx).2.2
    have mem {x : ℝ} (hx : x ∈ N) {y : ℝ} (hy : y ∈ Ico x (v x)) : y ∈ Icc (u x) (v x) :=
      ⟨((hN x hx).lt hP).2.1.le.trans hy.1, hy.2.le⟩
    have d6 : (N₆ q).card ≤ ups X B ((⋃ p ∈ D, Icc p.1 p.2) ∩ Icc q.1 q.2) := by
      rw [← ue]
      refine card_inside hP hX0 hi (sub (hF _)) fun x hx y hy => ?_
      obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
      exact ⟨h2 (mem hx hy), h1 (mem hx hy)⟩
    have d7 : (N₇ q).card ≤ ups X B {x ∈ Icc q.1 q.2 | ∃ s ∈ S, T*prim f x ∈ Icc s (s+1)} := by
      rw [← ue]
      refine card_inside hP hX0 hi (sub (hF _)) fun x hx y hy => ?_
      obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
      exact ⟨h1 (mem hx hy), h2 y (mem hx hy)⟩
    have e1 := Finset.card_union_le (N₄ q) (N₅ q ∪ (N₆ q ∪ N₇ q))
    have e2 := Finset.card_union_le (N₅ q) (N₆ q ∪ N₇ q)
    have e3 := Finset.card_union_le (N₆ q) (N₇ q)
    unfold badUps
    omega
  have b8 : (N₈.card:ℝ) ≤ 2*(n:ℝ)^3*τ/c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]
    have hp : ∀ x ∈ N₈, ∃ p ∈ G, h x ≤ M ∧
        (∫ z in (u x)..(v x), |deriv g z - a p|) ≤ |a p|/4*(v x - u x) ∧
        (0 < a p → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧
        (a p < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x) := fun x hx => (Finset.mem_filter.mp hx).2
    choose! p hpG p1 p2 p3 p4 using hp
    exact hgain P N₈ u v h (fun x => a (p x)) hPN fun x hx =>
      ⟨sub (hF _) x hx, (hG _ (hpG x hx)).1, p1 x hx, p2 x hx, p3 x hx, p4 x hx⟩
  have a5 : (K.biUnion fun q => N₄ q ∪ (N₅ q ∪ (N₆ q ∪ N₇ q))).card ≤
      ∑ q ∈ K, badUps f X B β T D S q :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => b4 q)
  have a6 : N.card ≤ (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card) + N₂.card + N₃.card +
      (∑ q ∈ K, badUps f X B β T D S q) + N₈.card :=
    (Finset.card_le_card hsub).trans (card_five b1 a5)
  rw [hcard]
  have a7 : (N.card:ℝ) ≤ (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card) + N₂.card + N₃.card +
      (∑ q ∈ K, (badUps f X B β T D S q : ℝ)) + N₈.card := by exact_mod_cast a6
  linarith

end OracleCount.SharpCount
