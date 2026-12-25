module

public import TameBins.ProfileBlockKnot
public import TameBins.ProfileBlockPack
import Mathlib.Tactic

/-!
# Knots after isolated points: between two blocks

Proposition 8 of `oracle/notes/contents-proof.md`. The bins of a near fit between two isolated
points are a packing of the finite problem with a cost within `q` of the least one
(`Pair.counts_eq`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Blk
open OracleCount (Bins IsKnot insideBins)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame)
open TameBins.Sparse.Det

variable {n : ℕ} {X : Fin n → ℝ} {V S f : ℝ → ℝ} {D Ξ : Set ℝ} {P : Bins} {x : ℕ → ℝ} {N : ℕ}
  {a b l r a' b' l' r' y q z r₀ Y b₀ M σ σ' : ℝ} {r₁ : EReal} {G : ℕ} {i i' : Fin n}
  {cs : List ℕ} {Q : List (ℕ × ℝ × ℝ)}

/-- The bins between two isolated observations. -/
def mid (P : Bins) (r a' : ℝ) : Bins := P.filter fun e => r ≤ e.1 ∧ e.2 ≤ a'

/-- The bins of two isolated observations. -/
structure Pair (V : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (P : Bins) (M r₀ Y b b' : ℝ) (G : ℕ)
    (i i' : Fin n) (a l r a' l' r' : ℝ) : Prop where
  one : Iso V D X P M r₀ b G i a l r
  two : Iso V D X P M r₀ b' G i' a' l' r'
  lt : V (X i) < V (X i')
  far : M + 1 / 2 ≤ V (X i) - V a
  far' : M + 1 / 2 ≤ V (X i') - V a'
  stop : V r' < Y

theorem Iso.first (h : Iso V D X P M r₀ b G i a l r) (hP : ∀ j, ∃ e ∈ P, X j ∈ Ico e.1 e.2) :
    First X P a l r := by
  refine ⟨h.mem, h.le, obs_pos.2 ⟨i, h.inside⟩, fun j hj => ?_⟩
  obtain ⟨e, he, h1⟩ := hP j
  exact ((h.sep e he).resolve_left fun h2 => (h1.2.trans_le h2).not_ge hj).trans h1.1

theorem Iso.obs_eq (h : Iso V D X P M r₀ b G i a l r) (hy : X i < y)
    (hyr : y ≤ r) (hP : ∀ j, ∃ e ∈ P, X j ∈ Ico e.1 e.2) : obs X a y = 1 := by
  refine le_antisymm (Finset.card_le_one.2 fun j hj k hk => ?_)
    (obs_pos.2 ⟨i, h.le.trans h.inside.1, hy⟩)
  have h1 : ∀ j, X j ∈ Ico a y → j = i := fun j hj =>
    h.only j ⟨(h.first hP).empty j hj.1, hj.2.trans_le hyr⟩
  rw [h1 j (Finset.mem_filter.1 hj).2, h1 k (Finset.mem_filter.1 hk).2]

theorem Iso.obs_self (h : Iso V D X P M r₀ b G i a l r) (hP : ∀ j, ∃ e ∈ P, X j ∈ Ico e.1 e.2) :
    obs X l r = 1 := by
  rw [← (h.first hP).obs_eq r]; exact h.obs_eq h.inside.2 le_rfl hP

namespace Pair

variable (p : Pair V D X P M r₀ Y b b' G i i' a l r a' l' r')
  (h : Env V D X P Ξ M z r₀ Y b₀ y q)
include p h

theorem Xlt : X i < X i' := h.chart.lt_of_lt p.lt

omit h in
theorem ne : i ≠ i' := fun h1 => by have := p.lt; rw [h1] at this; exact lt_irrefl _ this

theorem le : r ≤ a' := by
  refine (p.two.sep _ p.one.mem).resolve_right fun h1 => p.ne (p.two.only i ⟨?_, ?_⟩)
  · exact h1.trans p.one.inside.1
  · exact (p.Xlt h).trans p.two.inside.2

/-- All bins of the fit. -/
theorem cases {e : ℝ × ℝ} (he : e ∈ P) :
    e.2 ≤ a ∨ e = (l, r) ∨ e ∈ mid P r a' ∨ e = (l', r') ∨ r' ≤ e.1 := by
  have h0 := h.near.fit.proper e he
  rcases p.one.sep e he with h1 | h1
  · exact .inl h1
  rcases h.near.fit.sep e he _ p.one.mem with h2 | h2 | h2
  · exact .inr (.inl h2)
  · dsimp only at h2; linarith
  rcases p.two.sep e he with h3 | h3
  · exact .inr (.inr (.inl (Finset.mem_filter.2 ⟨he, h2, h3⟩)))
  rcases h.near.fit.sep e he _ p.two.mem with h4 | h4 | h4
  · exact .inr (.inr (.inr (.inl h4)))
  · dsimp only at h4; linarith
  · exact .inr (.inr (.inr (.inr h4)))

omit h in
theorem notMem : (l', r') ∉ mid P r a' := fun h1 => by
  have := (Finset.mem_filter.1 h1).2.2
  linarith [p.two.le, p.two.inside.1, p.two.inside.2]

theorem sum_inside : ∑ e ∈ insideBins P a r', cost V X e.1 e.2 =
    cost V X l r + (cost V X l' r' + ∑ e ∈ mid P r a', cost V X e.1 e.2) := by
  have h1 : insideBins P a r' = insert (l, r) (insert (l', r') (mid P r a')) := by
    have k0 := p.le h
    have k1 := p.one.le
    have k2 := p.two.le
    have k3 := p.one.inside.1.trans_lt p.one.inside.2
    have k4 := p.two.inside.1.trans_lt p.two.inside.2
    ext e
    simp only [Finset.mem_insert]
    constructor
    · intro he
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 he
      have h0 := h.near.fit.proper e h1
      rcases p.cases h h1 with h4 | h4 | h4 | h4 | h4
      · linarith
      · exact .inl h4
      · exact .inr (.inr h4)
      · exact .inr (.inl h4)
      · linarith
    · rintro (rfl | rfl | h1)
      · exact Finset.mem_filter.2 ⟨p.one.mem, k1, by dsimp only; linarith⟩
      · exact Finset.mem_filter.2 ⟨p.two.mem, by dsimp only; linarith, le_rfl⟩
      · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h1
        exact Finset.mem_filter.2 ⟨h1, by linarith, by linarith⟩
  rw [h1, Finset.sum_insert, Finset.sum_insert p.notMem]
  rw [Finset.mem_insert, not_or]
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have := congrArg Prod.fst h2; dsimp only at this
    linarith [p.le h, p.two.le, p.one.inside.1, p.one.inside.2]
  · have := (Finset.mem_filter.1 h2).2.1; dsimp only at this
    linarith [p.one.inside.1, p.one.inside.2]

/-- The observations between the two isolated ones are the points of the finite problem. -/
theorem matching (hV : Continuous V) (h0 : 0 < V (X i)) (hY : V (X i') < Y)
    (hS : ∀ v ∈ Ioo 0 Y, V (S v) = v) (hx : Points Ξ (V (X i)) (V (X i')) N x) :
    Match V X S x N r' ∧ S (x 0) = X i ∧ S (x N) = X i' := by
  have hI : ∀ v ∈ Icc (V (X i)) (V (X i')), v ∈ Ioo 0 Y := fun v hv =>
    ⟨h0.trans_le hv.1, hv.2.trans_lt hY⟩
  have hxI : ∀ j ≤ N, x j ∈ Ξ ∩ Icc (V (X i)) (V (X i')) := fun j hj =>
    hx.image ▸ mem_image_of_mem x (mem_Iic.2 hj)
  have hSx : ∀ j, V (X j) ∈ Icc (V (X i)) (V (X i')) → S (V (X j)) = X j := fun j hj =>
    (h.chart.inj (hI _ hj).1 (hI _ hj).2 (hS _ (hI _ hj)).symm).symm
  have hle := p.lt.le
  have e0 : S (x 0) = X i := by rw [hx.first]; exact hSx i ⟨le_rfl, hle⟩
  have e1 : S (x N) = X i' := by rw [hx.last]; exact hSx i' ⟨hle, le_rfl⟩
  have hmono : StrictMonoOn S (Icc (V (X i)) (V (X i'))) := fun s hs t ht hst =>
    h.chart.lt_of_lt (by rwa [hS _ (hI _ hs), hS _ (hI _ ht)])
  refine ⟨⟨⟨fun j hj k hk hjk => ?_, fun j hj => ?_, fun j hj hjr => ?_, ?_⟩, hx.strict, ?_,
    fun v hv => ?_, fun v hv => ?_, hV, h.chart.mono, h.inj⟩, e0, e1⟩
  · exact hmono (hxI j hj).2 (hxI k hk).2 (hx.strict hj hk hjk)
  · obtain ⟨m, hm, -⟩ := h.mem_iff.1 (hxI j hj).1
    refine ⟨m, ?_⟩
    rw [← hm]; exact (hSx m (hm ▸ (hxI j hj).2)).symm
  · rw [e0] at hj
    have h1 : X j ≤ X i' := by
      rcases lt_or_ge (X j) l' with h2 | h2
      · exact h2.le.trans p.two.inside.1
      · rw [p.two.only j ⟨h2, hjr⟩]
    have h2 : V (X j) ∈ Icc (V (X i)) (V (X i')) := ⟨h.chart.mono hj, h.chart.mono h1⟩
    have h3 : V (X j) ∈ x '' Iic N := hx.image ▸ ⟨h.mem (hI _ h2).1 (hI _ h2).2, h2⟩
    obtain ⟨k, hk, hkj⟩ := h3
    exact ⟨k, hk, by rw [hkj, hSx j h2]⟩
  · rw [e1]; exact p.two.inside.2
  · rwa [hx.first, hx.last]
  · rw [hx.first, hx.last] at hv; exact hS v (hI v hv)
  · rw [e0, e1] at hv
    have h1 : V v ∈ Icc (V (X i)) (V (X i')) := ⟨h.chart.mono hv.1, h.chart.mono hv.2⟩
    exact (h.chart.inj (hI _ h1).1 (hI _ h1).2 (hS _ (hI _ h1)).symm).symm

/-- The near fit against a packing of the finite problem. -/
theorem upper (m : Match V X S x N r') (e0 : S (x 0) = X i) (hP : Pack₀ x N Q) :
    ∑ e ∈ insideBins P a r', cost V X e.1 e.2 ≤
      (1 - 2 * (V (X i) - V a)) / (X i - a) + packCost S Q + q := by
  have hai' : a < X i := h.chart.lt_of_lt (by linarith [p.far, h.chart.pos])
  have hf : Fits x N 0 (x 0) := ⟨Nat.zero_le _, le_rfl, (m.mem (Nat.zero_le _)).2, fun h1 =>
    (m.strict (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 h1) Nat.zero_lt_one).le⟩
  have hbump : ∀ η : ℝ, 0 < η → bump S x η 0 (x 0) = X i + η := fun η hη => by
    rw [bump, e0]; exact max_eq_right (by linarith)
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 (r - X i) :=
    Ioo_mem_nhdsGT (sub_pos.2 p.one.inside.2)
  have hobs : ∀ η ∈ Ioo 0 (r - X i), obs X a (X i + η) = 1 := fun η hη =>
    p.one.obs_eq (by linarith [hη.1]) (by linarith [hη.2]) h.near.fit.covers
  have t1 : Tendsto (fun η : ℝ => X i + η) (𝓝[>] 0) (𝓝 (X i)) := by
    have : Continuous fun η : ℝ => X i + η := by fun_prop
    have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [add_zero] at h1
  have t2 : Tendsto (fun η => cost V X a (X i + η)) (𝓝[>] 0)
      (𝓝 ((1 - 2 * (V (X i) - V a)) / (X i - a))) := by
    have h1 : Tendsto (fun η => (1 - 2 * (V (X i + η) - V a)) / (X i + η - a)) (𝓝[>] 0)
        (𝓝 ((1 - 2 * (V (X i) - V a)) / (X i - a))) :=
      ((((m.cont.tendsto _).comp t1).sub_const _).const_mul 2 |>.const_sub 1).div (t1.sub_const _)
        (sub_pos.2 hai').ne'
    refine h1.congr' ?_
    filter_upwards [hsmall] with η hη
    rw [cost, hobs η hη]; simp
  refine ge_of_tendsto ((t2.add (m.tendsto_bins hf hP)).add_const q) ?_
  filter_upwards [hsmall, m.ev_small] with η hη hη'
  have h1 := m.run_bins hη' hf hP
  rw [hbump η hη.1] at h1
  have h2 : Run X r' a ((a, X i + η) :: bins S x η 0 Q) :=
    ⟨le_rfl, by dsimp only; linarith [hη.1], by simp, h1⟩
  have h3 := best_run h.near p.one.dom (h.near.dom _ p.two.mem).2 p.one.knot
    (h.near.fit.isKnot p.two.mem).2 h2
  simpa using h3

/-- **Proposition 8.** A gap `q` between the best list and all other lists fixes the counts. -/
theorem counts_eq (m : Match V X S x N r') (e0 : S (x 0) = X i) (e1 : S (x N) = X i')
    (hN : 1 ≤ N) (hP : Pack₀ x N Q)
    (hQ : ∀ Q', Pack₀ x N Q' → counts Q' ≠ counts Q → packCost S Q + q < packCost S Q') (k : ℕ) :
    (counts Q).count k = (∑ e ∈ mid P r a', if obs X e.1 e.2 = k then 1 else 0) +
      if 1 = k then 1 else 0 := by
  have hM := h.chart.pos
  have hra := p.le h
  have hal' := p.two.le
  have hir := p.one.inside.2
  have ha' : a' < X i' := h.chart.lt_of_lt (by linarith [p.far'])
  have hsub : ∀ e ∈ mid P r a', e ∈ P ∧ r ≤ e.1 ∧ e.2 ≤ a' := fun e he => Finset.mem_filter.1 he
  have cut : Cut (fun j => S (x j)) N 0 r := by
    refine fun j hj => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h2
      obtain ⟨g, hg⟩ := m.pts.real j hj
      have h3 := m.pts.strict (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hj) (by omega : 0 < j)
      dsimp only at h1 h3 hg
      have h4 := p.one.only g ⟨by linarith [p.one.inside.1], by linarith⟩
      rw [h4] at hg; linarith
    · obtain rfl : j = 0 := by omega
      dsimp only; rw [e0]; exact hir
  have last : ∀ j, a' ≤ X j → ¬X j < S (x N) := fun j hj h1 => by
    rw [e1] at h1
    have h3 := (p.two.first h.near.fit.covers).empty j hj
    rw [p.two.only j ⟨h3, h1.trans p.two.inside.2⟩] at h1
    exact lt_irrefl _ h1
  have cover : ∀ j, r ≤ X j → X j < a' → ∃ e ∈ mid P r a', X j ∈ Ico e.1 e.2 := fun j hj h1 => by
    obtain ⟨e, he, h2⟩ := h.near.fit.covers j
    refine ⟨e, ?_, h2⟩
    have hil := p.one.inside.1
    rcases p.cases h he with h4 | rfl | h4 | rfl | h4
    · linarith [h2.2, p.one.le]
    · exact absurd h2.2 hj.not_gt
    · exact h4
    · exact absurd (h1.trans_le hal') h2.1.not_gt
    · linarith [h2.1, p.two.inside.1, p.two.inside.2]
  -- the bins after the first isolated point are a packing
  obtain ⟨Q', hQ1, hQ2, hQ3⟩ := m.exists_pack hN cut hra (e1.symm ▸ ha') last
    (fun e he => ⟨(hsub e he).2.1, h.near.fit.proper e (hsub e he).1, (hsub e he).2.2⟩)
    (fun e he => h.occ e (hsub e he).1)
    (fun e he d hd => h.near.fit.sep e (hsub e he).1 d (hsub d hd).1) cover
  have hQ0 : Pack₀ x N Q' := by
    refine pack_mono ?_ hQ1
    rw [← m.right _ (m.mem (Nat.zero_le _)), e0]
    exact h.chart.mono hir.le
  have hc : counts Q' = counts Q := by
    by_contra h1
    refine (hQ Q' hQ0 h1).not_ge ?_
    have u1 := p.upper h m e0 hP
    rw [p.sum_inside h] at u1
    have c1 := p.one.obs_self h.near.fit.covers
    have c2 := p.two.obs_self h.near.fit.covers
    have u2 := h.exchange p.one.start p.one.le p.one.inside.1 hir
      ((h.chart.mono (by linarith [p.two.inside.1, p.two.inside.2])).trans_lt p.stop) p.far
    have u3 := h.exchange p.two.start p.two.le p.two.inside.1 p.two.inside.2 p.stop p.far'
    have d1 : cost V X l r = (1 - 2 * (V r - V l)) / (r - l) := by rw [cost, c1]; simp
    have d2 : cost V X l' r' = (1 - 2 * (V r' - V l')) / (r' - l') := by rw [cost, c2]; simp
    rw [hQ3, e1]
    linarith
  rw [← hc]; exact hQ2 k

end Pair
end TameBins.Profile.Blk
