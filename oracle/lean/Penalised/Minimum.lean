module
public import Penalised.Local
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compactness of attainable start/cost pairs for tilings ending at a
fixed horizon. No grid or countable approximation of a cut is needed. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem cost_continuousOn (W : Path) (θ p q : ℝ) :
    ContinuousOn (cost W θ p q) {e | e.1 + 1 ≤ e.2} := by
  have hw : ∀ a b, IntervalIntegrable W volume a b :=
    fun a b => W.continuous.intervalIntegrable a b
  have hc := intervalIntegral.continuous_primitive hw 0
  have hi : Continuous (fun e : Bin => ∫ x in e.1..e.2, W x) := by
    have h := (hc.comp (continuous_snd (X := ℝ))).sub
      (hc.comp (continuous_fst (Y := ℝ)))
    change Continuous (fun e : Bin => (∫ x in (0:ℝ)..e.2, W x) - ∫ x in (0:ℝ)..e.1, W x) at h
    simpa only [intervalIntegral.integral_interval_sub_left (hw 0 _) (hw 0 _)] using h
  have hn : ContinuousOn (noise W) {e | e.1 + 1 ≤ e.2} := by
    unfold noise
    exact ContinuousOn.div (f := fun e : Bin => (W e.2 - W e.1)^2)
      (g := fun e : Bin => e.2 - e.1) (by fun_prop) (by fun_prop)
      (fun e he => by change e.1 + 1 ≤ e.2 at he; linarith)
  unfold cost bias cross
  fun_prop

private theorem budget {a b : ℝ} {l : List Bin} (h : Tiles a b l) :
    a + l.length ≤ b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Pairs (a, score) from at most k bins tiling [a,b] with a nonnegative. -/
def records (F : Bin → ℝ) (b : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ ∃ l, Tiles z.1 b l ∧ l.length ≤ k ∧ total F l = z.2}

theorem compact_records (F : Bin → ℝ)
    (hf : ContinuousOn F {e | e.1 + 1 ≤ e.2}) (b : ℝ) (hb : 0 ≤ b) (k : ℕ) :
    IsCompact (records F b k) := by
  have hempty (m : ℕ) : (b,(0:ℝ)) ∈ records F b m :=
    ⟨hb, [], Tiles.nil b, Nat.zero_le _, by simp [total]⟩
  induction k with
  | zero =>
    have he : records F b 0 = {(b,0)} := by
      apply Set.Subset.antisymm
      · rintro ⟨a,t⟩ ⟨_,l,hl,hk,ht⟩
        obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
        change Tiles a b [] at hl
        cases hl
        simp [total] at ht
        simp [← ht]
      · exact singleton_subset_iff.mpr (hempty 0)
    rw [he]
    exact isCompact_singleton
  | succ k ih =>
    let S := (Icc 0 b ×ˢ records F b k) ∩ {z | z.1 + 1 ≤ z.2.1}
    let g := fun z : ℝ × ℝ × ℝ => (z.1, F (z.1,z.2.1) + z.2.2)
    have hs : IsCompact S :=
      (isCompact_Icc.prod ih).inter_right (isClosed_le (by fun_prop) (by fun_prop))
    have hg : ContinuousOn g S := by
      have h₁ : ContinuousOn (fun z : ℝ × ℝ × ℝ => F (z.1,z.2.1)) S :=
        hf.comp (s := S) (f := fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)) (by fun_prop) (fun _ h => h.2)
      exact continuous_fst.continuousOn.prodMk (h₁.add (by fun_prop))
    have he : records F b (k+1) = insert (b,0) (g '' S) := by
      apply Set.Subset.antisymm
      · rintro ⟨a,t⟩ ⟨ha,l,hl,hk,ht⟩
        change Tiles a b l at hl
        change total F l = t at ht
        subst t
        have hab : a ≤ b := by linarith [budget hl, Nat.cast_nonneg (α := ℝ) l.length]
        cases hl with
        | nil => exact Or.inl (by simp [total])
        | @cons a c b l hac h =>
          right
          exact ⟨(a,c,total F l), ⟨⟨⟨ha,hab⟩, by change 0 ≤ c; linarith,
            l,h,Nat.le_of_succ_le_succ hk,rfl⟩, hac⟩, by simp [g,total]⟩
      · rintro _ (rfl | ⟨⟨a,c,t⟩,⟨⟨ha,hc,l,h,hk,ht⟩,hac⟩,rfl⟩)
        · exact hempty _
        · refine ⟨ha.1,(a,c)::l,Tiles.cons hac h,Nat.succ_le_succ hk,?_⟩
          change total F l = t at ht
          subst t
          simp [g,total]
    rw [he]
    exact (hs.image_of_continuousOn hg).insert _

theorem exists_min_of_continuousOn (F : Bin → ℝ)
    (hf : ContinuousOn F {e | e.1 + 1 ≤ e.2}) (n : ℕ) :
    ∃ l : List Bin, Tiles 0 n l ∧ ∀ k, Tiles 0 n k → total F l ≤ total F k := by
  let S := records F n n ∩ {z | z.1 = 0}
  have hs : IsCompact S := (compact_records F hf n (Nat.cast_nonneg n) n).inter_right
    (isClosed_eq continuous_fst continuous_const)
  have hm (l : List Bin) (h : Tiles 0 n l) : (0,total F l) ∈ S := by
    refine ⟨⟨le_rfl,l,h,?_,rfl⟩,rfl⟩
    have hl := budget h
    rw [zero_add] at hl
    exact_mod_cast hl
  have ne : S.Nonempty := by
    by_cases hn : n = 0
    · subst n
      exact ⟨_,hm [] (by simpa using Tiles.nil 0)⟩
    · have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact ⟨_,hm [(0,n)] (Tiles.cons (by linarith) (Tiles.nil n))⟩
  obtain ⟨z,⟨⟨_,l,h,_,ht⟩,hz⟩,hmin⟩ := hs.exists_isMinOn ne continuous_snd.continuousOn
  change z.1 = 0 at hz
  rw [hz] at h
  exact ⟨l,h,fun k hk => ht.le.trans (hmin (hm k hk))⟩

theorem exists_min (W : Path) (θ p q : ℝ) (n : ℕ) :
    ∃ l : List Bin, Tiles 0 n l ∧ ∀ k, Tiles 0 n k →
      total (cost W θ p q) l ≤ total (cost W θ p q) k :=
  exists_min_of_continuousOn _ (cost_continuousOn W θ p q) n

end OracleCount.Penalised.Local
