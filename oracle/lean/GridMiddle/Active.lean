module

public import GridFine.FineActive

/-! A pathwise reduction starting at active sites. This skips the per-cell
observation bound in GridFine.fine_path, so no upper bound on G/n is needed. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

theorem active_path {n G Q m K k₀ : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}
    {T κ A₂ D₀ Z : ℝ} {V : ℕ → ℝ} {d : WalkData}
    {ok : ℝ → Prop} (hd : FineGood d ok) (hdn : d.n = n) (hdG : d.G = G)
    (hdQ : d.Q = Q) (hda : d.a = √((n:ℝ)/G)*√(Q:ℝ)) (hA₂ : 0 < A₂)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : PartitionOn (OnGrid G) B) (s : GridSeq B G m g)
    (hsupply : κ * (Q * √(T*G/Q)) ≤
      ((okActive X B G m g ok (√((n:ℝ)/G)*√(Q:ℝ))).card:ℝ))
    (hloss : (n:ℝ)*totalLoss X B ≤ D₀)
    (hch : ∀ dir, (fineCharged d ok X G m g dir:ℝ) ≤ Z +
      A₂*Q*(m + (∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ)))
    (hV : ∀ k, (visited g m (Q*2^k):ℝ) ≤ V k) :
    κ*√(T*G/Q) ≤ 2*Z/Q + 2*D₀ +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, V k + (2*A₂+8+4*A₂*k₀)*(m+1) := by
  have hQ : (0:ℝ) < Q := by exact_mod_cast (hdQ ▸ hd.qpos : 0 < Q)
  have h2 := fine_active_le s hB hd hdn hdG (by rw [hda,hdQ]) hX
  rw [hdQ,hda] at h2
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
  have h4 : κ*(Q*√(T*G/Q)) ≤ 2*Z + 2*Q*D₀ + 2*A₂*Q*(m+S) + 8*Q*m := by
    have h6 : 2*(Q*(n*totalLoss X B)) ≤ 2*(Q*D₀) := by gcongr
    linarith [hch true,hch false]
  have h5 : 2*A₂*Q*(m+S) ≤ 2*A₂*Q*(m+(2*k₀*(m+1)+2*SV)) := by gcongr
  refine le_of_mul_le_mul_left ?_ hQ
  rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ hQ.ne']
  have h6 : 0 ≤ 2*A₂*Q + 8*Q := by positivity
  nlinarith

end OracleCount.GridMiddle
