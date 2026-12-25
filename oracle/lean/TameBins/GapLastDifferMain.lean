module

public import TameBins.GapLastDiffer
import Mathlib.Tactic

/-!
# `ChainDiffer`

Lists with different contents have different least losses (Lemma 9 and Theorem 10 of
`oracle/notes/gap-critical-lean.md`). The limit of second order gives the function `ent c`, and this
function gives the contents, one after the other.
-/

open Set Filter Finset
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last
open Edge (Kind)
namespace Chain

variable {k : Kind} {f F : ℝ → ℝ} {R l u : ℝ} {n j : ℕ} {c c' : List ℕ}

/-- `∑ ln²((u + s_i)/(u + s_{i-1}))/c_i` with the partial sums `s_i`. -/
def ent : List ℕ → ℝ → ℝ
  | [], _ => 0
  | j :: c, u => (Real.log (u + j) - Real.log u) ^ 2 / j + ent c (u + j)

theorem ent_anal : ∀ (c : List ℕ) {u : ℝ}, 0 < u → AnalyticAt ℝ (ent c) u
  | [], _, _ => analyticAt_const
  | j :: c, u, hu => by
    have h1 : AnalyticAt ℝ (fun u : ℝ => u + j) u := analyticAt_id.add analyticAt_const
    have h0 : 0 < u + j := by positivity
    have h2 : AnalyticAt ℝ (fun u : ℝ => Real.log (u + j)) u :=
      (analyticAt_log h0).comp (f := fun u : ℝ => u + j) h1
    have h3 : AnalyticAt ℝ (fun u : ℝ => ent c (u + j)) u :=
      (ent_anal c h0).comp (f := fun u : ℝ => u + j) h1
    exact (((h2.sub (analyticAt_log hu)).pow 2).div_const).add h3

theorem ent_nonneg : ∀ (c : List ℕ) (u : ℝ), 0 ≤ ent c u
  | [], _ => le_rfl
  | j :: c, u => add_nonneg (by positivity) (ent_nonneg c _)

/-- The first content is the limit of `ln² u / ent c u` at 0. -/
theorem ent_first (hj : 0 < j) :
    Tendsto (fun u => ent (j :: c) u / Real.log u ^ 2) (𝓝[>] 0) (𝓝 (1 / j)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : Tendsto (fun u => (Real.log u)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun u : ℝ => u + j) (𝓝[>] 0) (𝓝 j) := by
    have : Tendsto (fun u : ℝ => u + j) (𝓝 0) (𝓝 (0 + j)) :=
      (continuous_id.add continuous_const).tendsto 0
    rw [zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h2.log hj'.ne'
  have h4 : Tendsto (fun u : ℝ => ent c (u + j)) (𝓝[>] 0) (𝓝 (ent c j)) :=
    (ent_anal c hj').continuousAt.tendsto.comp h2
  have h5 := ((((h3.mul h1).sub_const 1).pow 2).div_const (j : ℝ)).add (h4.mul (h1.pow 2))
  have e : (Real.log j * 0 - 1) ^ 2 / (j : ℝ) + ent c j * 0 ^ 2 = 1 / j := by ring
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
  have : Real.log u ≠ 0 := (Real.log_neg hu.1 hu.2).ne
  simp only [ent]
  field_simp

theorem ent_nil : ∀ {c : List ℕ}, (∀ j ∈ c, 0 < j) → (∀ u, 0 < u → ent c u = 0) → c = []
  | [], _, _ => rfl
  | j :: c, h2, h => by
    have h4 : (fun u => ent (j :: c) u / Real.log u ^ 2) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [h u hu, zero_div]
    have := tendsto_nhds_unique ((ent_first (h2 j (by simp))).congr' h4) tendsto_const_nhds
    have h5 := h2 j (by simp)
    simp at this
    omega

/-- **Lemma 9.** The function `ent c` gives `c`. -/
theorem ent_inj : ∀ {c c' : List ℕ}, (∀ j ∈ c, 0 < j) → (∀ j ∈ c', 0 < j) →
    (∀ u, 0 < u → ent c u = ent c' u) → c = c'
  | [], [], _, _, _ => rfl
  | [], j :: c', _, h2, h => (ent_nil h2 fun u hu => (h u hu).symm).symm
  | j :: c, [], h1, _, h => ent_nil h1 h
  | j :: c, i :: c', h1, h2, h => by
    have h3 := ent_first (c := c) (h1 j (by simp))
    have h4 := ent_first (c := c') (h2 i (by simp))
    have h5 : (fun u => ent (j :: c) u / Real.log u ^ 2) =ᶠ[𝓝[>] 0]
        fun u => ent (i :: c') u / Real.log u ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [h u hu]
    have h6 := tendsto_nhds_unique (h3.congr' h5) h4
    have h7 : j = i := by
      rw [one_div, one_div, inv_inj] at h6
      exact_mod_cast h6
    subst h7
    have hj : (0 : ℝ) < j := by exact_mod_cast h1 j (by simp)
    have h8 (u : ℝ) (hu : (j : ℝ) < u) : ent c u = ent c' u := by
      have := h (u - j) (sub_pos.2 hu)
      simpa [ent] using this
    have h9 : EqOn (ent c) (ent c') (Set.Ioi 0) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun u hu => ent_anal c hu)
        (fun u hu => ent_anal c' hu) (convex_Ioi (0 : ℝ)).isPreconnected
        (show (j : ℝ) + 1 ∈ Set.Ioi (0 : ℝ) from by simp only [Set.mem_Ioi]; positivity)
        (by filter_upwards [Ioi_mem_nhds (lt_add_one (j : ℝ))] with u hu using h8 u hu)
    rw [ent_inj (c := c) (c' := c') (fun x hx => h1 x (List.mem_cons_of_mem j hx))
      (fun x hx => h2 x (List.mem_cons_of_mem j hx)) fun u hu => h9 hu]

/-! ## The limit in terms of `ent` -/

theorem sum_ent : ∀ (c : List ℕ) (u : ℝ), ∑ i ∈ range c.length,
    (Real.log (u + ∑ m ∈ range (i + 1), (c.getD m 0 : ℝ)) -
      Real.log (u + ∑ m ∈ range i, (c.getD m 0 : ℝ))) ^ 2 / (c.getD i 0 : ℝ) = ent c u
  | [], _ => by simp [ent]
  | j :: c, u => by
    have e (i : ℕ) : u + ∑ m ∈ range (i + 1), ((j :: c).getD m 0 : ℝ) =
        u + j + ∑ m ∈ range i, (c.getD m 0 : ℝ) := by
      rw [sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring
    rw [List.length_cons, sum_range_succ', ent, ← sum_ent c (u + j), add_comm]
    congr 1
    · rw [e]; simp
    · refine sum_congr rfl fun i _ => ?_
      rw [e, e]; simp

/-- The limit in `Prim.second`. -/
theorem limit_eq (hn : 0 < n) (hc : Full c) (hl : 0 < l) (hl1 : l < 1) :
    ∑ i ∈ range c.length, con n c i / lev n c l * dev n c l i ^ 2 =
      n * lev n c l * ent c (l * c.sum / (1 - l)) - (1 - l) * av Real.log l 1 ^ 2 := by
  have hH := lev_pos hn hc hl1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl2 := sub_pos.2 hl1
  set H := lev n c l with hHd
  set A := av Real.log l 1
  set u := l * c.sum / (1 - l)
  have hu : u = n * l * H := by simp only [u, hHd, lev]; field_simp
  have hu0 : 0 < u := by rw [hu]; positivity
  have hnode (i : ℕ) : node n c l i = (u + ∑ m ∈ range i, (c.getD m 0 : ℝ)) / (n * H) := by
    rw [node, hu, ← hHd]
    have : ∑ j ∈ range i, con n c j / H = (∑ m ∈ range i, (c.getD m 0 : ℝ)) / (n * H) := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by simp only [con]; field_simp
    rw [this]
    field_simp
  have hlog (i : ℕ) : Real.log (node n c l i) =
      Real.log (u + ∑ m ∈ range i, (c.getD m 0 : ℝ)) - Real.log (n * H) := by
    have : 0 < u + ∑ m ∈ range i, (c.getD m 0 : ℝ) :=
      add_pos_of_pos_of_nonneg hu0 (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    rw [hnode, Real.log_div this.ne' (by positivity)]
  have hterm (i) (hi : i ∈ range c.length) : con n c i / H * dev n c l i ^ 2 =
      n * H * ((Real.log (u + ∑ m ∈ range (i + 1), (c.getD m 0 : ℝ)) -
        Real.log (u + ∑ m ∈ range i, (c.getD m 0 : ℝ))) ^ 2 / (c.getD i 0 : ℝ)) -
      2 * A * (Real.log (node n c l (i + 1)) - Real.log (node n c l i)) +
      A ^ 2 * (node n c l (i + 1) - node n c l i) := by
    have h1 := con_pos hn hc.2 (Finset.mem_range.1 hi)
    have h2 : node n c l (i + 1) - node n c l i = con n c i / H := by rw [node_succ]; ring
    have h3 : (c.getD i 0 : ℝ) = n * con n c i := by simp only [con]; field_simp
    have h4 : Real.log (u + ∑ m ∈ range (i + 1), (c.getD m 0 : ℝ)) -
        Real.log (u + ∑ m ∈ range i, (c.getD m 0 : ℝ)) =
        Real.log (node n c l (i + 1)) - Real.log (node n c l i) := by rw [hlog, hlog]; ring
    rw [h4, h3, dev, av, h2]
    generalize Real.log (node n c l (i + 1)) - Real.log (node n c l i) = L
    have := h1.ne'
    change con n c i / H * (L / (con n c i / H) - A) ^ 2 = _
    field_simp
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_ent, sum_range_sub (fun i => Real.log (node n c l i)), sum_range_sub, node_last hn hc hl1,
    node_zero]
  have : Real.log 1 - Real.log l = A * (1 - l) := by simp only [A, av]; field_simp
  rw [this]
  ring

/-- Equal least losses give equal sums. -/
theorem sum_le (hN : Near k f R) (hn : 0 < n) (hc : Full c) (hc' : Full c')
    (h : ∀ a ∈ zone R k, ∀ b ∈ zone R k, a < b → least f n c a b = least f n c' a b) :
    c'.sum ≤ c.sum := by
  obtain ⟨F, hp⟩ := exists_prim hN
  obtain ⟨a₀, b, ha₀, hb, hab⟩ : ∃ a₀ b, a₀ ∈ zone R k ∧ b ∈ zone R k ∧ a₀ < b := by
    cases k with
    | pole =>
      have := hN.R_pos
      exact ⟨R / 3, R / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    | tail => exact ⟨R + 1, R + 2, by simp [zone], by simp [zone], by linarith⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set B := 2 * c'.sum / n * f a₀
  have key : ∀ a ∈ Ioo a₀ b, (c'.sum : ℝ) ^ 2 / n ^ 2 - (c.sum : ℝ) ^ 2 / n ^ 2 ≤ B * (b - a) := by
    intro a ha
    have haz := hp.sub ha₀ hb ⟨ha.1.le, ha.2.le⟩
    have h1 := ((chainLeast k f R n c hN hn hc).2 a haz b hb ha.2).2.2.2.2
    have h2 := ((chainLeast k f R n c' hN hn hc').2 a haz b hb ha.2).2.2.2.1
    rw [h a haz b hb ha.2] at h1
    have hba := sub_pos.2 ha.2
    have h3 := h2.trans h1
    have h4 : 2 * (c'.sum : ℝ) / n * f a ≤ B := by
      simp only [B]; gcongr; exact hp.anti ha₀ haz ha.1.le
    have h5 : ((c'.sum : ℝ) ^ 2 / n ^ 2 - (c.sum : ℝ) ^ 2 / n ^ 2) / (b - a) ≤ B := by
      have : ((c'.sum : ℝ) ^ 2 / n ^ 2 - (c.sum : ℝ) ^ 2 / n ^ 2) / (b - a) =
        (c'.sum : ℝ) ^ 2 / (n ^ 2 * (b - a)) - (c.sum : ℝ) ^ 2 / (n ^ 2 * (b - a)) := by field_simp
      rw [this]; linarith
    rwa [div_le_iff₀ hba] at h5
  have hlim : Tendsto (fun a => B * (b - a)) (𝓝[<] b) (𝓝 0) := by
    have : Continuous fun a : ℝ => B * (b - a) := by fun_prop
    simpa using (this.tendsto b).mono_left nhdsWithin_le_nhds
  have h6 := ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsLT hab] with a ha using key a ha)
  have h7 : (c'.sum : ℝ) ^ 2 ≤ (c.sum : ℝ) ^ 2 := by
    rw [sub_nonpos, div_le_div_iff_of_pos_right (by positivity)] at h6
    exact h6
  exact_mod_cast le_of_sq_le_sq h7 (by positivity)

end Chain

/-- **Different contents, different losses.** -/
theorem chainDiffer : ChainDiffer := by
  intro k f R n c c' hN hn hc hc' h
  obtain ⟨F, hp⟩ := Chain.exists_prim hN
  have hS : c.sum = c'.sum := le_antisymm
    (Chain.sum_le hN hn hc' hc fun a ha b hb hab => (h a ha b hb hab).symm)
    (Chain.sum_le hN hn hc hc' h)
  have hS0 : 0 < c.sum := by
    obtain ⟨j, c, rfl⟩ := List.exists_cons_of_ne_nil hc.1
    have := hc.2 j (by simp)
    simp only [List.sum_cons]; omega
  have hS' : (0 : ℝ) < c.sum := by exact_mod_cast hS0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (tipFilter k).NeBot := by
    cases k
    exacts [inferInstanceAs (𝓝[>] (0 : ℝ)).NeBot, inferInstanceAs (atTop : Filter ℝ).NeBot]
  refine Chain.ent_inj hc.2 hc'.2 fun u hu => ?_
  -- `l S / (1 - l) = u`
  set l := u / (u + c.sum)
  have hl : 0 < l := by positivity
  have hl1 : l < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hul : l * c.sum / (1 - l) = u := by
    have : 1 - l = c.sum / (u + c.sum) := by simp only [l]; field_simp; ring
    rw [this]; simp only [l]; field_simp
  have h1 := hp.second hn hc hl hl1
  have h2 := hp.second hn hc' hl hl1
  have h3 : Chain.rest f F n c l =ᶠ[tipFilter k] Chain.rest f F n c' l := by
    filter_upwards [hp.close hl hl1 one_pos] with x ⟨g1, g2, _⟩
    have hx : x ∈ zone R k := by simpa using g2 1 ⟨hl1.le, le_rfl⟩
    rw [Chain.rest, Chain.rest, hS, h _ (g2 l ⟨le_rfl, hl1.le⟩) x hx (by nlinarith)]
  have h4 := neg_injective (tendsto_nhds_unique (h1.congr' h3) h2)
  have hlev : Chain.lev n c' l = Chain.lev n c l := by simp only [Chain.lev, hS]
  rw [Chain.limit_eq hn hc hl hl1, Chain.limit_eq hn hc' hl hl1, hlev, ← hS, hul] at h4
  have h5 : (0 : ℝ) < n * Chain.lev n c l := mul_pos hn' (Chain.lev_pos hn hc hl1)
  exact mul_left_cancel₀ h5.ne' (by linarith)

end TameBins.Last
