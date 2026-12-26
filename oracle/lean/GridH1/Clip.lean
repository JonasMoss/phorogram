module

public import GridCounts.Strip

/-! Count jumps near zero by the variation of a clipped drift. Only cells
starting near the strip pay the baseline mass. Excess mass is paid once. -/
open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

def clip (R x : ℝ) := max (-R) (min R x)

private theorem clip_step {x y b s k e : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k) (he : 0 ≤ e)
    (h : x+s ≤ y+k+e)
    (hs : 0 < s → s ≤ y+b+k+e ∧ s+x ≤ b+1+k+e ∧ s ≤ 2*b+1+k+e) :
    let R := b+1+k
    s ≤ clip R y - clip R x + (if |x| ≤ R+k then k else 0) + e := by
  intro R
  have hr : 0 ≤ R := by unfold R; positivity
  have hy : -R ≤ clip R y := le_max_left _ _
  have hx : clip R x ≤ R := max_le (by linarith) (min_le_left _ _)
  have h1 : clip R x ≤ max (-R) x := max_le_max le_rfl (min_le_right _ _)
  have h2 : min R y ≤ clip R y := le_max_right _ _
  by_cases a : |x| ≤ R+k
  · rw [ite_eq_left a]
    rcases max_choice (-R) x with u|u <;> rw [u] at h1
    · by_cases p : 0 < s
      · obtain ⟨v,_,w⟩ := hs p
        rcases min_choice R y with t|t <;> rw [t] at h2 <;> unfold R at * <;> linarith
      · linarith
    · rcases min_choice R y with t|t <;> rw [t] at h2
      · by_cases p : 0 < s
        · have := (hs p).2.1
          unfold R at *; linarith
        · linarith
      · linarith
  rw [ite_eq_right a]
  rcases lt_abs.mp (lt_of_not_ge a) with v|v
  · rcases min_choice R y with t|t <;> rw [t] at h2
    · by_cases p : 0 < s
      · have := (hs p).2.1
        unfold R at *; linarith
      · linarith
    · linarith
  · rw [max_eq_left (by linarith : x ≤ -R)] at h1
    by_cases p : 0 < s
    · obtain ⟨v,_,w⟩ := hs p
      rcases min_choice R y with t|t <;> rw [t] at h2 <;> unfold R at * <;> linarith
    · linarith

variable {n : ℕ} {X : Fin n → ℝ}

private theorem rank_bound (hn : 0 < n) {l r : ℝ} (hlr : l ≤ r) (S : Finset (Fin n))
    (hs : ∀ i ∈ S, X i ∈ Ico l r) :
    (S.card:ℝ) ≤ n*leftCDF X r - n*leftCDF X l := by
  rw [← mul_sub, ← sampleMass_eq X hlr, sampleMass_card, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact_mod_cast Finset.card_le_card (show S ⊆ Finset.univ.filter (fun i => X i ∈ Ico l r) from
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs i hi⟩)

theorem clip_cell (hn : 0 < n) (hi : Function.Injective X)
    {l r b k e : ℝ} (hlr : l ≤ r) (hb : 0 ≤ b) (hk : 0 ≤ k) (he : 0 ≤ e)
    (F : ℝ → ℝ) (mass : ∀ u v, l ≤ u → u ≤ v → v ≤ r → F v - F u ≤ k+e)
    (S : Finset (Fin n)) (hs : ∀ i ∈ S, X i ∈ Ico l r ∧ |n*leftCDF X (X i) - F (X i)| ≤ b) :
    let d := fun x => n*leftCDF X x - F x
    let R := b+1+k
    (S.card:ℝ) ≤ clip R (d r) - clip R (d l) + (if |d l| ≤ R+k then k else 0) + e := by
  apply clip_step hb hk he
  · linarith [rank_bound hn hlr S (fun i h => (hs i h).1), mass l r le_rfl hlr le_rfl]
  intro h
  have hp : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast h)
  obtain ⟨i,hii,hm⟩ := Finset.exists_min_image S X hp
  obtain ⟨j,hjj,hM⟩ := Finset.exists_max_image S X hp
  obtain ⟨⟨il,ir⟩,di⟩ := hs i hii
  obtain ⟨⟨jl,jr⟩,dj⟩ := hs j hjj
  have a := rank_bound hn ir.le S (fun t ht => ⟨hm t ht,(hs t ht).1.2⟩)
  have z : ((S.erase j).card:ℝ) + 1 = S.card := by exact_mod_cast Finset.card_erase_add_one hjj
  have lt (t) (ht : t ∈ S.erase j) : X t < X j :=
    lt_of_le_of_ne (hM t (Finset.mem_of_mem_erase ht)) (hi.ne (Finset.ne_of_mem_erase ht))
  have u := rank_bound hn jl (S.erase j) (fun t ht => ⟨(hs t (Finset.mem_of_mem_erase ht)).1.1,lt t ht⟩)
  have v := rank_bound hn (hm j hjj) (S.erase j)
    (fun t ht => ⟨hm t (Finset.mem_of_mem_erase ht),lt t ht⟩)
  refine ⟨?_,?_,?_⟩
  · linarith [(abs_le.mp di).1,mass _ _ il ir.le le_rfl]
  · linarith [(abs_le.mp dj).2,mass _ _ le_rfl jl jr.le]
  · linarith [(abs_le.mp di).1,(abs_le.mp dj).2,mass _ _ il (hm j hjj) jr.le]

/-- No window maximum is needed. This holds for arbitrary fitted primitives F. -/
theorem clip_grid {G L U : ℕ} (hLU : L ≤ U) (hU : U ≤ G) (hn : 0 < n) (hG : 0 < G)
    (hi : Function.Injective X) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    {b k : ℝ} (hb : 1 ≤ b) (hk : 0 ≤ k) (hkb : k ≤ b)
    (F : ℝ → ℝ) (E : ℕ → ℝ) (he : ∀ j, 0 ≤ E j)
    (mass : ∀ j < G, ∀ u v, (j:ℝ)/G ≤ u → u ≤ v → v ≤ ((j+1:ℕ):ℝ)/G →
      F v - F u ≤ k + E j)
    (S : Finset (Fin n)) (loc : ∀ i ∈ S, ⌊X i*G⌋₊ ∈ Finset.Ico L U)
    (hs : ∀ i ∈ S, |n*leftCDF X (X i) - F (X i)| ≤ b) :
    (S.card:ℝ) ≤ 6*b +
      ((Finset.Ico L U).filter fun j : ℕ => |n*leftCDF X ((j:ℝ)/G) - F ((j:ℝ)/G)| ≤ 4*b).card*k +
      ∑ j ∈ Finset.Ico L U, E j := by
  let e (i : Fin n) := ⌊X i*G⌋₊
  let R := b+1+k
  let d (j : ℕ) := n*leftCDF X ((j:ℝ)/G) - F ((j:ℝ)/G)
  let V (j : ℕ) := clip R (d j)
  have hg : (0:ℝ) < G := by positivity
  have hn' (i) := mul_nonneg (hx i).1.le hg.le
  have hm : Set.MapsTo e (S : Set (Fin n)) (Finset.Ico L U : Set ℕ) := fun i h => loc i h
  have h (j : ℕ) (hj : j ∈ Finset.Ico L U) :
      ((S.filter fun i => e i = j).card:ℝ) ≤ V (j+1) - V j +
        (if |d j| ≤ 4*b then k else 0) + E j := by
    have hl : (j:ℝ)/G ≤ ((j+1:ℕ):ℝ)/G := by gcongr; omega
    refine (clip_cell hn hi hl (by linarith : 0 ≤ b) hk (he j) F (mass j ((Finset.mem_Ico.mp hj).2.trans_le hU))
      _ ?_).trans ?_
    · intro i hi'
      obtain ⟨his,rfl⟩ := Finset.mem_filter.mp hi'
      refine ⟨⟨(div_le_iff₀ hg).mpr (Nat.floor_le (hn' i)), (lt_div_iff₀ hg).mpr ?_⟩,hs i his⟩
      push_cast
      exact Nat.lt_floor_add_one _
    · change V (j+1) - V j + (if |d j| ≤ R+k then k else 0) + E j ≤ _
      gcongr
      split
      · rw [ite_eq_left (by unfold R at *; linarith : |d j| ≤ 4*b)]
      · split <;> simp [hk]
  have ht := Finset.sum_le_sum h
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine ht.trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_Ico_sub _ hLU,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  have hr : 0 ≤ R := by unfold R; linarith
  have h1 : V U ≤ R := max_le (by linarith) (min_le_left _ _)
  have h2 : -R ≤ V L := le_max_left _ _
  exact add_le_add_left (add_le_add_left (by unfold R at *; linarith : V U - V L ≤ 6*b) _) _

end OracleCount.GridH1
