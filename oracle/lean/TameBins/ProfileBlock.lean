module

public import TameBins.ProfileBlockPair
import Mathlib.Tactic

/-!
# Knots after isolated points: the theorem

`block_goal`, that is Lemma 6 and Proposition 8 of `oracle/notes/contents-proof.md` for all fits
close enough to the least loss. One tolerance works for all blocks and all pairs of points, since
a sample has finitely many points and there are finitely many lists with a given sum.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks decay num Frame)
open TameBins.Sparse.Det

namespace Blk

variable {n : ℕ} {X : Fin n → ℝ} {S f : ℝ → ℝ} {D Ξ : Set ℝ} {P : Bins} {x : ℕ → ℝ} {N K m : ℕ}
  {a b l r a' b' l' r' y q z r₀ Y b₀ M σ σ' s t : ℝ} {r₁ : EReal} {G : ℕ} {i i' : Fin n}
  {cs : List ℕ} {Q : List (ℕ × ℝ × ℝ)}

/-! ### The number of bins -/

/-- The bin of the isolated point is the only one that is counted there. -/
theorem lastAt_one (hF : Frame f D n M z r₀ r₁ Y)
    (h : Env (place f n r₀) D X P Ξ M z r₀ Y b₀ y q)
    (hI : Iso (place f n r₀) D X P M r₀ b G i a l r) (hi : place f n r₀ (X i) ∈ Ioo 0 Y) :
    lastAt f r₀ r₁ {place f n r₀ (X i)} X P 1 = 1 := by
  rw [lastAt, ncard_eq_one]
  refine ⟨(l, r), ext fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, -, j, h2, h3, h4, -⟩
    have h5 : X i = X j := h.chart.inj hi.1 hi.2 (mem_singleton_iff.1 h4).symm
    exact same_bin h.near.fit h1 hI.mem h2 (h5 ▸ hI.inside)
  · rintro rfl
    refine ⟨hI.mem, ?_, i, hI.inside, (Sparse.Prob.place_mem hF _).1 hi, rfl, fun j hj => ?_⟩
    · rw [obs_eq hF.one_le, hI.obs_self h.near.fit.covers]
    · rw [hI.only j hj]

/-- The bins that are counted between two isolated points. -/
theorem lastAt_pair (hF : Frame f D n M z r₀ r₁ Y)
    (h : Env (place f n r₀) D X P Ξ M z r₀ Y b₀ y q)
    (p : Pair (place f n r₀) D X P M r₀ Y b b' G i i' a l r a' l' r')
    (h0 : 0 < place f n r₀ (X i)) (hY : place f n r₀ (X i') < Y) (k : ℕ) :
    lastAt f r₀ r₁ (Ioc (place f n r₀ (X i)) (place f n r₀ (X i'))) X P k =
      (∑ e ∈ mid P r a', if obs X e.1 e.2 = k then 1 else 0) + if 1 = k then 1 else 0 := by
  classical
  have hlt := p.lt
  have o1 := p.two.obs_self h.near.fit.covers
  have hs : (lastAt f r₀ r₁ (Ioc (place f n r₀ (X i)) (place f n r₀ (X i'))) X P k) =
      ((insert (l', r') (mid P r a')).filter fun e => obs X e.1 e.2 = k).card := by
    rw [lastAt, ← ncard_coe_finset]; congr 1; ext e
    simp only [Finset.coe_filter, Finset.mem_insert, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, j, h3, h4, h5, h6⟩
      rw [obs_eq hF.one_le] at h2
      refine ⟨?_, by exact_mod_cast h2⟩
      have k1 : X i < X j := h.chart.lt_of_lt h5.1
      have h8 := (Sparse.Prob.place_mem hF _).2 h4
      have k2 : X j ≤ X i' := not_lt.1 fun h7 => (h.chart.lt h8.1 h8.2 h7).not_ge h5.2
      rcases p.cases h h1 with h7 | rfl | h7 | h7 | h7
      · linarith [h3.2, p.one.le, p.one.inside.1]
      · rw [p.one.only j h3] at k1; exact (lt_irrefl _ k1).elim
      · exact .inr h7
      · exact .inl h7
      · linarith [h3.1, p.two.inside.2]
    · rintro ⟨rfl | h1, h2⟩
      · refine ⟨p.two.mem, by rw [obs_eq hF.one_le, h2], i', p.two.inside,
          (Sparse.Prob.place_mem hF _).1 ⟨h0.trans hlt, hY⟩, ⟨hlt, le_rfl⟩, fun j hj => ?_⟩
        rw [p.two.only j hj]
      · obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 h1
        obtain ⟨g, hg⟩ := obs_pos.1 (h.occ e h3)
        obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
          (Finset.univ.filter fun j => X j ∈ Ico e.1 e.2) X ⟨g, by simpa using hg⟩
        have hj' := (Finset.mem_filter.1 hj).2
        have k1 : X i < X j := (p.one.inside.2.trans_le h4).trans_le hj'.1
        have k2 : X j < X i' :=
          ((hj'.2.trans_le h5).trans_le p.two.le).trans_le p.two.inside.1
        have k3 : place f n r₀ (X j) < Y := (h.chart.mono k2.le).trans_lt hY
        have k4 := h.chart.strict _ _ (h.chart.lt_place h0).le k1 (hlt.trans hY)
        exact ⟨h3, by rw [obs_eq hF.one_le, h2], j, hj',
          (Sparse.Prob.place_mem hF _).1 ⟨h0.trans k4, k3⟩, ⟨k4, h.chart.mono k2.le⟩, fun g hg =>
          hmax g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)⟩
  rw [hs, Finset.card_filter, Finset.sum_insert p.notMem, o1, add_comm]

/-! ### The region -/

/-- The start of the region is in the domain. -/
theorem start_mem (hF : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) (hY : 0 < Y) : r₀ ∈ D := by
  have hV := chart hF hM
  obtain ⟨w, hw⟩ := hV.onto (Y / 2) (by linarith) (by linarith)
  have hrw : r₀ < w := hV.lt_place (by linarith)
  have h1 : Ioo r₀ w ⊆ D := fun x hx =>
    hV.dom x hx.1 ((hV.mono hx.2.le).trans_lt (by linarith))
  have h2 := closure_mono h1
  rw [closure_Ioo hrw.ne, hF.domain.closed.closure_eq] at h2
  exact h2 ⟨le_rfl, hrw.le⟩

/-- The scale is concave if the density is nonincreasing. -/
theorem place_conc (hF : Frame f D n M z r₀ r₁ Y) (hf : AntitoneOn f (seg r₀ r₁)) (hra : r₀ ≤ a)
    (hal : a ≤ l) (hlb : l ≤ b) (hY : place f n r₀ b < Y) :
    (place f n r₀ b - place f n r₀ l) * (l - a) ≤
      (place f n r₀ l - place f n r₀ a) * (b - l) := by
  rcases hal.eq_or_lt with rfl | hal
  · simp
  have hi := hF.density.integrable
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb : (b : EReal) < r₁ := not_le.1 fun h1 =>
    hY.not_ge ((Sparse.Prob.place_top hF b).2 h1)
  have hm : ∀ x, r₀ < x → x ≤ b → x ∈ seg r₀ r₁ := fun x h1 h2 =>
    ⟨EReal.coe_lt_coe_iff.2 h1, (EReal.coe_le_coe_iff.2 h2).trans_lt hb⟩
  have hl := hm l (hra.trans_lt hal) hlb
  have e : ∀ u v, place f n r₀ v - place f n r₀ u = n * ∫ s in u..v, f s := fun u v => by
    rw [place, place, ← mul_sub, intervalIntegral.integral_interval_sub_left
      hi.intervalIntegrable hi.intervalIntegrable]
  have h1 : (l - a) * f l ≤ ∫ s in a..l, f s := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hal.le intervalIntegrable_const
      hi.intervalIntegrable fun s hs =>
        hf (hm s (hra.trans_lt hs.1) (hs.2.le.trans hlb)) hl hs.2.le
  have h2 : ∫ s in l..b, f s ≤ (b - l) * f l := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hlb hi.intervalIntegrable
      intervalIntegrable_const fun s hs =>
        hf hl (hm s ((hra.trans_lt hal).trans hs.1) hs.2.le) hs.1.le
  rw [e, e, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hn
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hlb),
    mul_le_mul_of_nonneg_right h2 (sub_pos.2 hal).le]

/-! ### One gap for all pairs -/

/-- All other lists cost more, by more than `q`. -/
def Gap (S : ℝ → ℝ) (Ξ : Set ℝ) (σ σ' : ℝ) (cs : List ℕ) (q : ℝ) : Prop :=
  ∃ N x Q, 1 ≤ N ∧ Points Ξ σ σ' N x ∧ Pack₀ x N Q ∧ counts Q = cs ∧
    ∀ Q', Pack₀ x N Q' → counts Q' ≠ cs → packCost S Q + q < packCost S Q'

theorem ev_gap (h : Between S Ξ σ σ' cs) : ∀ᶠ q in 𝓝[>] (0 : ℝ), Gap S Ξ σ σ' cs q := by
  obtain ⟨N, x, hN, hx, Q, g, hg, h1, h2, h3⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hg] with q hq
  exact ⟨N, x, Q, hN, hx, h1, h2, fun Q' h4 h5 => by linarith [h3 Q' h4 h5, hq.2]⟩

theorem pack_sum (h : Pack x N s K t Q) :
    K + (counts Q).sum = N ∧ ∀ c ∈ counts Q, 1 ≤ c := by
  induction Q generalizing K t with
  | nil => simpa [counts] using h.1
  | cons e Q ih =>
    obtain ⟨c, l, r⟩ := e
    obtain ⟨h1, -, -, -, -, -, -, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih h2
    simp only [counts, List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp] at h3 h4 ⊢
    exact ⟨by omega, h1, h4⟩

theorem finite_lists (m : ℕ) : {cs : List ℕ | cs.sum ≤ m ∧ ∀ c ∈ cs, 1 ≤ c}.Finite := by
  have h1 : (⋃ k ∈ Iic m, range (Composition.blocks (n := k))).Finite :=
    (finite_Iic m).biUnion fun k _ => finite_range _
  refine h1.subset fun cs hcs => ?_
  simp only [mem_iUnion]
  exact ⟨cs.sum, hcs.1, ⟨cs, fun {c} hc => hcs.2 c hc, rfl⟩, rfl⟩

/-- A finite set has finitely many pairs with a best list. -/
theorem finite_between (hΞ : Ξ.Finite) :
    {t : ℝ × ℝ × List ℕ | t.1 ∈ Ξ ∧ t.2.1 ∈ Ξ ∧ Between S Ξ t.1 t.2.1 t.2.2}.Finite := by
  refine (hΞ.prod (hΞ.prod (finite_lists Ξ.ncard))).subset ?_
  rintro ⟨σ, σ', cs⟩ ⟨h1, h2, N, x, hN, hx, Q, g, hg, h3, rfl, -⟩
  obtain ⟨h4, h5⟩ := pack_sum h3
  refine ⟨h1, h2, ?_, h5⟩
  have h6 := ncard_le_ncard (inter_subset_left (s := Ξ) (t := Icc σ σ')) hΞ
  rw [← hx.image, hx.strict.injOn.ncard_image] at h6
  have h7 : (Iic N).ncard = N + 1 := by
    rw [← Finset.coe_Iic, ncard_coe_finset, Nat.card_Iic]
  dsimp only at h4 ⊢; omega

theorem ev_mul (c : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ q in 𝓝[>] (0 : ℝ), q * c < κ := by
  have h1 : Tendsto (fun q : ℝ => q * c) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun q : ℝ => q * c := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact h1.eventually (gt_mem_nhds hκ)

end Blk

open Blk

/-- **Between two blocks** (Lemma 6 and Proposition 8). -/
theorem block_goal : BlockGoal := by
  intro f D n M z r₀ r₁ Y hF hf B u₀ G hS h hh hlate E h₁ hE hEh hY hdeep X hX hc S hSV
  have hM := hS.pos.1
  have hV := chart hF hM
  have hn := hF.one_le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh₁ : 0 < h₁ := by linarith
  have hY0 : 0 < Y := by linarith
  have hG := hS.gap
  have hB := hS.pos.2.1
  have hu₀ := hS.pos.2.2
  have hΞ : (marks f r₀ r₁ X).Finite := ((finite_range X).subset inter_subset_left).image _
  obtain ⟨w₁, hw₁⟩ := hV.onto h₁ hh₁ (by linarith)
  have ev₁ : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ x, r₀ < x → place f n r₀ x < Y - h →
      q * (x - z) < 1 / 16 := by
    rcases le_or_gt (Y - h) 0 with h1 | h1
    · exact .of_forall fun q x hx hx' => by linarith [hV.nonneg hx.le]
    obtain ⟨w, hw⟩ := hV.onto _ h1 (by linarith)
    filter_upwards [ev_mul (w - z) (by norm_num : (0 : ℝ) < 1 / 16), self_mem_nhdsWithin]
      with q h2 h3 x hx hx'
    have h4 : x < w := hV.lt_of_lt (by rw [hw]; exact hx')
    have h5 : (0 : ℝ) < q := h3
    nlinarith
  obtain ⟨q, ⟨hq₁, hq₂, hqT⟩, hq⟩ := ((ev₁.and ((ev_mul (w₁ - z)
    (by positivity : 0 < h₁ ^ 2 / 16)).and ((finite_between (S := S) hΞ).eventually_all.2
      fun t ht => ev_gap ht.2.2))).and self_mem_nhdsWithin).exists
  have hq : 0 < q := hq
  refine ⟨q / n ^ 2, by positivity, fun P₀ hP₀ => ?_⟩
  have hP := near_drop hP₀
  simp only [← lastAt_drop (P := P₀)]
  have hN := near_of (r₀ := r₀) hF.density.integrable hn hF.domain.interval hP
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ^ 2 ≠ 0)] at hN
  have hc' : ∀ a b, a < b → |(obs X a b : ℝ) - (place f n r₀ b - place f n r₀ a)| ≤ E := by
    intro a b hab
    rw [← obs_eq hn]; exact hc a b hab
  have env : Env (place f n r₀) D X (drop X P₀) (marks f r₀ r₁ X) M z r₀ Y (2 * h₁) h q :=
    { chart := hV
      near := hN
      occ := fun e he => (Finset.mem_filter.1 he).2
      inj := hX
      marks := by rw [marks]; congr 2; ext x; exact (Sparse.Prob.place_mem hF x).symm
      cross := fun e he hl => no_cross hV hN hh₁ hY hc' (by linarith) hdeep hw₁ hq₂ he hl
      start := start_mem hF hM hY0
      conc := fun a l x h1 h2 h3 h4 => place_conc hF hf h1 h2 h3 h4
      room := hh
      tol := hq₁
      late := hlate }
  intro b hb hbY hBl σ hσ
  obtain ⟨i, rfl, hi0, hiY⟩ := env.mem_iff.1 hσ.1
  obtain ⟨a, l, r, hI⟩ := env.isolate hS hBl hb (by linarith) hbY hσ.2
  refine ⟨lastAt_one hF env hI ⟨hi0, hiY⟩, fun b' hbb hbY' hBl' σ' hσ' cs hcs k => ?_⟩
  obtain ⟨i', rfl, hi0', hiY'⟩ := env.mem_iff.1 hσ'.1
  obtain ⟨a', l', r', hI'⟩ := env.isolate hS hBl' (by linarith) (by linarith) hbY' hσ'.2
  have p : Pair (place f n r₀) D X (drop X P₀) M r₀ Y b b' G i i' a l r a' l' r' :=
    { one := hI
      two := hI'
      lt := by linarith [hσ.2.2, hσ'.2.1]
      far := by linarith [hσ.2.1, hI.left]
      far' := by linarith [hσ'.2.1, hI'.left]
      stop := by linarith [hI'.right] }
  obtain ⟨N, x, Q, hN1, hx, hQ, rfl, hgap⟩ := hqT ⟨_, _, cs⟩ ⟨hσ.1, hσ'.1, hcs⟩
  obtain ⟨m, e0, e1⟩ := p.matching env (Sparse.Prob.place_cont hF.density) hi0 hiY' hSV hx
  rw [lastAt_pair hF env p hi0 hiY' k, p.counts_eq env m e0 e1 hN1 hQ hgap k]

end TameBins.Profile
