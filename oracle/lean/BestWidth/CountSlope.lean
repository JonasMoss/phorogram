module
public import BestWidth.Crossing
public import Penalised.Agreement
import Mathlib.Tactic

/-! On a bounded interval the best cost has a derivative in the price, almost surely: the number of
bins, which is the same for every exact fit. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ p : ℝ} {n : ℕ} {W : Path} {l k : List Bin}

/-- The least of the lines x+s·y, over (x,y) in a compact set, has slope r at s = 0 if all lines
through the least value there have slope r. -/
theorem envelope {K : Set (ℝ × ℝ)} (hK : IsCompact K) {v : ℝ → ℝ} {r : ℝ}
    (hle : ∀ s, ∀ z ∈ K, v s ≤ z.1+s*z.2) (hat : ∀ s, ∃ z ∈ K, v s = z.1+s*z.2)
    (hr : ∀ z ∈ K, z.1 = v 0 → z.2 = r) : HasDerivAt v r 0 := by
  obtain ⟨k,hk,hk'⟩ := hat 0
  rw [zero_mul,add_zero] at hk'
  have hkr := hr k hk hk'.symm
  have near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ K, v s = z.1+s*z.2 → |z.2-r| < ε := by
    let bad := (Icc (-1:ℝ) 1 ×ˢ K) ∩ {z | z.2.1+z.1*z.2.2 ≤ v 0+z.1*r} ∩ {z | ε ≤ |z.2.2-r|}
    have hc : IsCompact bad := ((isCompact_Icc.prod hK).inter_right
      (isClosed_le (by fun_prop) (by fun_prop))).inter_right (isClosed_le continuous_const (by fun_prop))
    have hz : (0:ℝ) ∈ (Prod.fst '' bad)ᶜ := by
      rintro ⟨⟨s,z⟩,⟨⟨⟨_,hz⟩,hb⟩,hy⟩,hs⟩
      change s = 0 at hs; subst s
      change z.1+0*z.2 ≤ v 0+0*r at hb
      change ε ≤ |z.2-r| at hy
      have h1 := hle 0 z hz
      rw [hr z hz (by linarith),sub_self,abs_zero] at hy
      linarith
    filter_upwards [(hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hz,
      Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)] with s hs hi z hz he
    by_contra! hbad
    exact hs ⟨(s,z),⟨⟨⟨hi,hz⟩,by
      change z.1+s*z.2 ≤ v 0+s*r
      rw [← he,hk',← hkr]; exact hle s k hk⟩,hbad⟩,rfl⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,smul_eq_mul,← div_eq_inv_mul]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(near hε).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hne
  obtain ⟨z,hz,he⟩ := hat s
  have h1 := hle s k hk
  rw [← hk',hkr] at h1
  have h2 := hle 0 z hz
  have h3 := abs_lt.mp (hs z hz he)
  rw [Real.dist_eq,abs_lt]
  rcases lt_or_gt_of_ne (show s ≠ 0 from hne) with h|h
  · constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff_of_neg h]; nlinarith
    · rw [sub_lt_iff_lt_add,div_lt_iff_of_neg h]; nlinarith
  · constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ h]; nlinarith
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ h]; nlinarith

theorem total_add_price (W : Path) (θ p s q : ℝ) (l : List Bin) :
    total (cost W θ (p+s) q) l = total (cost W θ p q) l+s*l.length := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih]; unfold cost; ring

/-- The cost and the number of bins of all lists of bins. -/
def countPairs (θ p : ℝ) (n : ℕ) (W : Path) : Set (ℝ × ℝ) :=
  {z | ∃ l, Tiles 0 n l ∧ total (cost W θ p 0) l = z.1 ∧ (l.length:ℝ) = z.2}

theorem compact_countPairs (θ p : ℝ) (n : ℕ) (W : Path) : IsCompact (countPairs θ p n W) := by
  let F : Bin → ℝ × ℝ := fun e => (cost W θ p 0 e,1)
  have hj (l : List Bin) : jointTotal F l = (total (cost W θ p 0) l,(l.length:ℝ)) := by
    induction l with
    | nil => simp [jointTotal,total,Prod.zero_eq_mk]
    | cons e l ih =>
      change F e+jointTotal F l = _
      rw [ih]
      simp only [F,total,List.map_cons,List.sum_cons,List.length_cons,Prod.mk_add_mk]
      push_cast; rw [add_comm (1:ℝ)]
  have hf : ContinuousOn F {e | e.1+1 ≤ e.2} := (cost_continuousOn W θ p 0).prodMk continuousOn_const
  have hs := (compact_jointRecords F hf n (Nat.cast_nonneg n) n).inter_right
    (isClosed_eq continuous_fst (continuous_const (y := (0:ℝ))))
  have he : countPairs θ p n W = Prod.snd '' (jointRecords F n n ∩ {z | z.1 = 0}) := by
    ext z
    constructor
    · rintro ⟨l,hl,ha,hb⟩
      have hlen := count_le hl
      rw [sub_zero] at hlen
      exact ⟨(0,z),⟨⟨le_rfl,l,hl,by exact_mod_cast hlen,by rw [hj,ha,hb]⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨a,x,y⟩,⟨⟨_,l,hl,_,ht⟩,ha⟩,rfl⟩
      change a = 0 at ha
      subst a
      rw [hj] at ht
      exact ⟨l,hl,congrArg Prod.fst ht,congrArg Prod.snd ht⟩
  rw [he]
  exact hs.image continuous_snd

theorem score_response {a b : ℝ} (h : Tiles a b l) (W : Path) (θ p : ℝ) :
    total (score W θ p) l = response W θ l (fun x => observation W θ x-observation W θ 0)-p*l.length := by
  induction h with
  | nil => simp [total,response]
  | cons hab _ ih =>
    simp only [response,total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih]
    simp only [score,fitted]
    ring

/-- **At a price other than zero all exact fits have the same number of bins**, almost surely. -/
theorem count_agree (θ : ℝ) (hp : p ≠ 0) : ∀ᵐ W ∂wiener, ∀ n : ℕ, ∃ r : ℝ, ∀ l, Tiles 0 n l →
    total (cost W θ p 0) l = value θ p 0 n W → (l.length:ℝ) = r := by
  refine ae_all_iff.mpr fun n => ?_
  have hd (q : ℚ) : ∀ᵐ W ∂wiener, 0 < q →
      DifferentiableAt ℝ (fun t : ℝ => Local.best θ p n (W+t•probe q)) 0 := by
    by_cases hq : 0 < q
    · have hr : 0 < (q:ℝ) := by exact_mod_cast hq
      exact (slice_ae _ (probe q) (best_measurable θ p n) (fun W => best_convex θ p n W q)
        _ ((ContinuousMap.measurable_eval (q:ℝ)).div_const _) (coord_ac hr)
        (bridge_independent hr)).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hd] with W hw
  obtain ⟨k,hk,he⟩ := attained θ p 0 n W
  refine ⟨k.length,fun l hl hl' => ?_⟩
  have h1 := response_eq_of_hinges hl hk (fun q hq => probe_eq (hw q hq) hl hk hl' he.symm)
    (fun x => observation W θ x-observation W θ 0) (sub_self _)
  have h2 := score_eq_best hl hl'
  have h3 := score_eq_best hk he.symm
  rw [score_response hl,h1] at h2
  rw [score_response hk] at h3
  exact mul_left_cancel₀ hp (by linarith)

/-- The best cost has the number of bins as its derivative in the price. -/
theorem value_price_deriv {r : ℝ} (h : ∀ l, Tiles 0 n l →
    total (cost W θ p 0) l = value θ p 0 n W → (l.length:ℝ) = r) :
    HasDerivAt (fun s => value θ (p+s) 0 n W) r 0 := by
  refine envelope (compact_countPairs θ p n W) ?_ ?_ ?_
  · rintro s z ⟨l,hl,h1,h2⟩
    rw [← h1,← h2,← total_add_price]
    exact value_le θ (p+s) 0 W hl
  · intro s
    obtain ⟨l,hl,he⟩ := attained θ (p+s) 0 n W
    exact ⟨(total (cost W θ p 0) l,(l.length:ℝ)),⟨l,hl,rfl,rfl⟩,by rw [he,total_add_price]⟩
  · rintro z ⟨l,hl,h1,h2⟩ hz
    rw [← h2]
    exact h l hl (by rw [h1,hz,add_zero])

end OracleCount.BestWidth
