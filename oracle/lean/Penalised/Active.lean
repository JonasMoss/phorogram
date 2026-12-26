module
public import Penalised.Tilt
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compactness of attainable start/(cost,risk) pairs for tilings ending at a
fixed horizon. No grid or countable approximation of a cut is needed. -/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def jointTotal (F : Bin → ℝ × ℝ) (l : List Bin) := (l.map F).sum

private theorem activeBudget {a b : ℝ} {l : List Bin} (h : Tiles a b l) :
    a + l.length ≤ b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Pairs (a, score) from at most k bins tiling [a,b] with a nonnegative. -/
def jointRecords (F : Bin → ℝ × ℝ) (b : ℝ) (k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ ∃ l, Tiles z.1 b l ∧ l.length ≤ k ∧ jointTotal F l = z.2}

theorem compact_jointRecords (F : Bin → ℝ × ℝ)
    (hf : ContinuousOn F {e | e.1 + 1 ≤ e.2}) (b : ℝ) (hb : 0 ≤ b) (k : ℕ) :
    IsCompact (jointRecords F b k) := by
  have hempty (m : ℕ) : (b,(0:ℝ × ℝ)) ∈ jointRecords F b m :=
    ⟨hb, [], Tiles.nil b, Nat.zero_le _, by simp [jointTotal]⟩
  induction k with
  | zero =>
    have he : jointRecords F b 0 = {(b,0)} := by
      apply Set.Subset.antisymm
      · rintro ⟨a,t⟩ ⟨_,l,hl,hk,ht⟩
        obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
        change Tiles a b [] at hl
        cases hl
        simp [jointTotal] at ht
        simp [← ht]
      · exact singleton_subset_iff.mpr (hempty 0)
    rw [he]
    exact isCompact_singleton
  | succ k ih =>
    let S := (Icc 0 b ×ˢ jointRecords F b k) ∩ {z | z.1 + 1 ≤ z.2.1}
    let g := fun z : ℝ × ℝ × ℝ × ℝ => (z.1, F (z.1,z.2.1) + z.2.2)
    have hs : IsCompact S :=
      (isCompact_Icc.prod ih).inter_right (isClosed_le (by fun_prop) (by fun_prop))
    have hg : ContinuousOn g S := by
      have h₁ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => F (z.1,z.2.1)) S :=
        hf.comp (s := S) (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.1,z.2.1)) (by fun_prop) (fun _ h => h.2)
      exact continuous_fst.continuousOn.prodMk (h₁.add (by fun_prop))
    have he : jointRecords F b (k+1) = insert (b,0) (g '' S) := by
      apply Set.Subset.antisymm
      · rintro ⟨a,t⟩ ⟨ha,l,hl,hk,ht⟩
        change Tiles a b l at hl
        change jointTotal F l = t at ht
        subst t
        have hab : a ≤ b := by linarith [activeBudget hl, Nat.cast_nonneg (α := ℝ) l.length]
        cases hl with
        | nil => exact Or.inl (by simp [jointTotal])
        | @cons a c b l hac h =>
          right
          exact ⟨(a,c,jointTotal F l), ⟨⟨⟨ha,hab⟩, by change 0 ≤ c; linarith,
            l,h,Nat.le_of_succ_le_succ hk,rfl⟩, hac⟩, by simp [g,jointTotal]⟩
      · rintro _ (rfl | ⟨⟨a,c,t⟩,⟨⟨ha,hc,l,h,hk,ht⟩,hac⟩,rfl⟩)
        · exact hempty _
        · refine ⟨ha.1,(a,c)::l,Tiles.cons hac h,Nat.succ_le_succ hk,?_⟩
          change jointTotal F l = t at ht
          subst t
          simp [g,jointTotal]
    rw [he]
    exact (hs.image_of_continuousOn hg).insert _

/-- The entire compact set of jointly attainable objective and derivative pairs. -/
def pairs (θ p : ℝ) (n : ℕ) (W : Path) : Set (ℝ × ℝ) :=
  {z | ∃ l, Tiles 0 n l ∧ total (cost W θ p 0) l = z.1 ∧ total (risk W θ) l = z.2}

theorem compact_pairs (θ p : ℝ) (n : ℕ) (W : Path) : IsCompact (pairs θ p n W) := by
  let F : Bin → ℝ × ℝ := fun e => (cost W θ p 0 e, risk W θ e)
  have hj (l : List Bin) : jointTotal F l = (total (cost W θ p 0) l, total (risk W θ) l) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      change F e + jointTotal F l = (_, _)
      rw [ih]
      rfl
  have hr : ContinuousOn (risk W θ) {e | e.1 + 1 ≤ e.2} := by
    have he : risk W θ = cost W θ p 1 - cost W θ p 0 := by
      ext e
      simp only [Pi.sub_apply, risk, cost]
      ring
    rw [he]
    exact (cost_continuousOn W θ p 1).sub (cost_continuousOn W θ p 0)
  have hf : ContinuousOn F {e | e.1 + 1 ≤ e.2} :=
    (cost_continuousOn W θ p 0).prodMk hr
  have hs := (compact_jointRecords F hf n (Nat.cast_nonneg n) n).inter_right
    (isClosed_eq continuous_fst (continuous_const (y := (0:ℝ))))
  have he : pairs θ p n W =
      Prod.snd '' (jointRecords F n n ∩ {z | z.1 = 0}) := by
    ext z
    constructor
    · rintro ⟨l,hl,ha,hb⟩
      have hlen := activeBudget hl
      rw [zero_add] at hlen
      refine ⟨(0,z),⟨⟨le_rfl,l,hl,by exact_mod_cast hlen,?_⟩,rfl⟩,rfl⟩
      rw [hj,ha,hb]
    · rintro ⟨⟨a,x,y⟩,⟨⟨_,l,hl,_,ht⟩,ha⟩,rfl⟩
      change a = 0 at ha
      subst a
      rw [hj] at ht
      exact ⟨l,hl,congrArg Prod.fst ht,congrArg Prod.snd ht⟩
  rw [he]
  exact hs.image continuous_snd

/-- Every optimal risk remains near r at small tilts if the active risks at zero coincide.
Project the closed set of bad competitors onto the tilt axis. -/
theorem active_near (θ p : ℝ) (n : ℕ) (W : Path) (r : ℝ)
    (ha : ∀ l, Tiles 0 n l → total (cost W θ p 0) l = value θ p 0 n W →
      total (risk W θ) l = r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℝ in 𝓝 0, ∀ l, Tiles 0 n l →
      total (cost W θ p q) l = value θ p q n W → |total (risk W θ) l - r| < ε := by
  let bad := (Icc (-1 : ℝ) 1 ×ˢ pairs θ p n W) ∩
    {z | z.2.1 + z.1 * z.2.2 ≤ value θ p 0 n W + z.1 * r} ∩
    {z | ε ≤ |z.2.2 - r|}
  have hc : IsCompact bad :=
    ((isCompact_Icc.prod (compact_pairs θ p n W)).inter_right
      (isClosed_le (by fun_prop) (by fun_prop))).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hz : (0:ℝ) ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨q,x,y⟩,⟨⟨⟨_,l,hl,he,hr⟩,hb⟩,hy⟩,hq⟩
    change q = 0 at hq
    subst q
    change x + 0*y ≤ value θ p 0 n W + 0*r at hb
    simp only [zero_mul, add_zero] at hb
    change total (cost W θ p 0) l = x at he
    have heq := le_antisymm (he.le.trans hb) (value_le θ p 0 W hl)
    change ε ≤ |y-r| at hy
    change total (risk W θ) l = y at hr
    rw [← hr, ha l hl heq, sub_self, abs_zero] at hy
    exact hε.not_ge hy
  have hmem : ∀ᶠ q : ℝ in 𝓝 0, q ∈ Icc (-1:ℝ) 1 :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [(hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hz,hmem] with q hq hi l hl ho
  by_contra! hbad
  apply hq
  refine ⟨(q, total (cost W θ p 0) l, total (risk W θ) l),
    ⟨⟨⟨hi,l,hl,rfl,rfl⟩,?_⟩,hbad⟩,rfl⟩
  change total (cost W θ p 0) l + q*total (risk W θ) l ≤ value θ p 0 n W + q*r
  obtain ⟨k,hk,hv⟩ := attained θ p 0 n W
  rw [← total_tilt, ho]
  refine (value_le θ p q W hk).trans_eq ?_
  rw [total_tilt, ha k hk hv.symm, hv]

/-- The finite-horizon envelope theorem. No uniqueness of the optimal cuts is needed. -/
theorem value_deriv_of_active (θ p : ℝ) (n : ℕ) (W : Path) (r : ℝ)
    (ha : ∀ l, Tiles 0 n l → total (cost W θ p 0) l = value θ p 0 n W →
      total (risk W θ) l = r) :
    HasDerivAt (fun q => value θ p q n W) r 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, smul_eq_mul, ← div_eq_inv_mul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(active_near θ p n W r ha hε).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q hq hne
  obtain ⟨l,hl,ho⟩ := attained θ p q n W
  obtain ⟨k,hk,hv⟩ := attained θ p 0 n W
  have hupper := value_le θ p q W hk
  rw [total_tilt, ha k hk hv.symm, ← hv] at hupper
  have hlower := value_le θ p 0 W hl
  have hr := abs_lt.mp (hq l hl ho.symm)
  rw [total_tilt] at ho
  rw [Real.dist_eq, abs_lt]
  rcases lt_or_gt_of_ne (show q ≠ 0 from hne) with hn|hp
  · constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff_of_neg hn]
      linarith [mul_neg_of_neg_of_pos hn hε]
    · rw [sub_lt_iff_lt_add, div_lt_iff_of_neg hn]
      linarith [mul_lt_mul_of_neg_right hr.2 hn]
  · constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
      linarith [mul_lt_mul_of_pos_right hr.1 hp]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
      linarith [mul_pos hp hε]

end OracleCount.Penalised.Local
