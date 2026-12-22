module

public import GridCounts.ActiveCharged
public import GridCounts.WalkScale
public import GridCounts.UpperBound
public import GridCounts.SmallGrid

/-! The lower bound in probability: for every δ there is c > 0 such that all
minimizers have at least c n^{4/15} G^{1/5} occupied bins with probability
at least 1-δ, when G is at least a large multiple of n^{1/3}. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem root_tail (k₀ K : ℕ) : ∑ k ∈ Finset.Ico k₀ K, 1/√((2:ℝ)^k) ≤ 4*(3/4:ℝ)^k₀ := by
  have hs : (4/3:ℝ) ≤ √2 := by apply le_sqrt_of_sq_le; norm_num
  have h (k : ℕ) : 1/√((2:ℝ)^k) ≤ (3/4:ℝ)^k := by
    rw [sqrt_eq_rpow,← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num),
      ← sqrt_eq_rpow,← one_div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num),mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff_of_neg (by norm_num)]
  have : (0:ℝ) ≤ (3/4)^(K-k₀) := by positivity
  linarith

/-- The pathwise inequality behind the lower bound, for one sample. -/
theorem lower_path {n G Q m K k₀ : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ} {T lam c₁ A₂ D₀ Z : ℝ}
    {Kc V : ℕ → ℝ} {d : WalkData} (w : WalkScale n G Q T lam) (hd : d.Good) (hdn : d.n = n) (hdG : d.G = G)
    (hdQ : d.Q = Q) (hda : d.a = √((n:ℝ)/G)*√(Q:ℝ)) (hA₂ : 0 < A₂)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : PartitionOn (OnGrid G) B) (s : GridSeq B G m g)
    (hstrip : c₁*(√((n:ℝ)/G)*√(Q:ℝ)/4)*T^2 ≤
      ((Finset.univ.filter fun i : Fin n => |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ))
    (hKc : CellBound X G Kc) (hKc0 : ∀ e, 0 ≤ Kc e) (hloss : (n:ℝ)*totalLoss X B ≤ D₀)
    (hch : ∀ dir, (totalCharged d X G m g dir:ℝ) ≤ Z +
      A₂*Q*(m + (∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ)))
    (hV : ∀ k, (visited g m (Q*2^k):ℝ) ≤ V k) :
    c₁/8*√(T*G/Q) ≤ 112*(∑ e ∈ Finset.range G, Kc e)/Q^2 + 64*D₀/Q^2 + 2*Z/Q + 2*D₀ +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, V k + (2*A₂+8+4*A₂*k₀)*(m+1) := by
  have hG : 0 < G := hdG ▸ hd.gpos
  have hn : 0 < n := hdn ▸ hd.npos
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ : (0:ℝ) < Q := by exact_mod_cast w.pos
  have h1 := active_cells hB hG hn w.pos hKc hKc0 hX w.size
  have h2 := s.active_le hB hd hdn hdG (by rw [hda,hdQ]) hX
  rw [hdQ,hda] at h2
  set Ac := ((activeCells X B G (√((n:ℝ)/G)*√(Q:ℝ))).card:ℝ)
  set R := √(T*G/Q)
  set SK := ∑ e ∈ Finset.range G, Kc e
  have hs2 : 0 < (n:ℝ)/G := by positivity
  have h3 : c₁/8*(Q*R) ≤ 112*SK/Q + 64*(n*totalLoss X B)/Q + Ac := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*((n:ℝ)/G))
    calc 2*((n:ℝ)/G)*(c₁/8*(Q*R)) = c₁/4*((n:ℝ)/G*(Q*R)) := by ring
      _ = c₁*(√((n:ℝ)/G)*√(Q:ℝ)/4)*T^2 := by rw [← w.balance]; ring
      _ ≤ _ := hstrip.trans h1
  have hlev : ((∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ):ℝ) ≤
      2*k₀*(m+1) + 2*∑ k ∈ Finset.Ico k₀ K, V k := by
    refine le_trans (Nat.cast_le.mpr (s.level_sum Q K)) ?_
    push_cast
    have hsub : Finset.range K ⊆ Finset.range k₀ ∪ Finset.Ico k₀ K := by
      intro k hk
      have := Finset.mem_range.mp hk
      rcases lt_or_ge k k₀ with h|h
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h,this⟩)
    have hdis : Disjoint (Finset.range k₀) (Finset.Ico k₀ K) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_union hdis]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ _ ∈ Finset.range k₀, 2*((m:ℝ)+1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have : (visited g m (Q*2^k):ℝ) ≤ m+1 := by exact_mod_cast visited_le g m _
            linarith
        _ = _ := by simp; ring
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by linarith [hV k]
  set S := ((∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ):ℝ)
  set SV := ∑ k ∈ Finset.Ico k₀ K, V k
  have h4 : c₁/8*(Q*R) ≤ 112*SK/Q + 64*D₀/Q + 2*Z + 2*Q*D₀ + 2*A₂*Q*(m+S) + 8*Q*m := by
    have h5 : 64*(n*totalLoss X B)/Q ≤ 64*D₀/Q := by gcongr
    have h6 : 2*(Q*(n*totalLoss X B)) ≤ 2*(Q*D₀) := by gcongr
    linarith [hch true,hch false]
  have h5 : 2*A₂*Q*(m+S) ≤ 2*A₂*Q*(m+(2*k₀*(m+1)+2*SV)) := by gcongr
  refine le_of_mul_le_mul_left ?_ hQ
  have e : (Q:ℝ)*(112*SK/Q^2 + 64*D₀/Q^2 + 2*Z/Q + 2*D₀ + 4*A₂*SV + (2*A₂+8+4*A₂*k₀)*(m+1)) =
      112*SK/Q + 64*D₀/Q + 2*Z + 2*Q*D₀ + 4*A₂*Q*SV + Q*((2*A₂+8+4*A₂*k₀)*(m+1)) := by
    field_simp
  rw [e]
  have h6 : 0 ≤ 2*A₂*Q + 8*Q := by positivity
  nlinarith

end OracleCount
