module

public import Count.LeafCharge
public import Count.WindowKnot

/-! Charge first observations to a window in probability coordinates.
One occupied bin may extend across the left edge. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {w : Batch} {v l : ℝ → ℝ} {s : Finset ℝ} {a b K : ℝ}

def inWindow (s : Finset ℝ) (a b : ℝ) := s.filter fun x => x ∈ Ioc a (a+b)

theorem Starts.count_le (h : Starts w v s l) (a b : ℝ) :
    (inWindow s a b).card ≤ countIn (Ioc a (a+b)) w := by
  let S := Finset.univ.filter fun i => w.2 i ∈ Ioc a (a+b)
  have hsub : inWindow s a b ⊆ S.image w.2 := by
    intro x hx
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := h.sample x hs
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have he : S.card = ∑ i ∈ S, (1:ℕ) := by simp
  rw [he]
  unfold S countIn
  rw [Finset.sum_filter]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by by_cases h : w.2 i ∈ Ioc a (a+b) <;> simp [h])

private lemma Starts.straddler (h : Starts w v s l) (a b : ℝ) :
    (inWindow s a b).card ≤ ((inWindow s a b).filter fun x => a < l x).card + 1 := by
  let S := inWindow s a b
  have hc : (S.filter fun x => ¬ a < l x).card ≤ 1 := by
    have hle {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hf : ¬ a < l y) : y ≤ x := by
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hx
      exact le_of_not_gt fun hxy =>
        hf (hr.1.trans (h.order _ hs _ (Finset.mem_filter.mp hy).1 hxy))
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    exact le_antisymm (hle hy hx hx') (hle hx hy hy')
  exact (Finset.card_filter_add_card_filter_not (s := S) (fun x => a < l x)).symm.le.trans
    (Nat.add_le_add_left hc _)

/-- For a leaf where the energy test passes, use the simultaneous tube bound. -/
theorem Starts.charge (h : Starts w v s l) (hw : Function.Injective w.2)
    (hb : 0 < b) (hn : 1 ≤ (w.1:ℝ)*b) (hu : HasEnergyOn v a (a+b) 1)
    (hq : ∀ u, HasEnergyOn u 0 1 1 →
      tubeMass (1/√((w.1:ℝ)*b)) (windowJumps a b w) u (1/√((w.1:ℝ)*b)) +
        2*(1/√((w.1:ℝ)*b)) ≤ K * (1/√((w.1:ℝ)*b))) :
    ((inWindow s a b).card:ℝ) ≤ √((w.1:ℝ)*b) * K := by
  let r := √((w.1:ℝ)*b)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hn
  have hr' : 0 < r := zero_lt_one.trans_le hr
  let ε := 1/r
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := one_div_le_one_div_of_le zero_lt_one hr |>.trans (by norm_num)
  obtain ⟨u,hu',hk⟩ := window_knot hw hb hn hu
  let S := (inWindow s a b).filter fun x => a < l x
  let f (x : ℝ) := (x-a)/b
  let g (t : ℝ) := f (l (a + b*t))
  have hf : StrictMono f := fun _ _ hxy => div_lt_div_of_pos_right (sub_lt_sub_right hxy a) hb
  have hg (x) : g (f x) = f (l x) := by
    unfold g f
    rw [show a + b * ((x-a)/b) = x by field_simp; ring]
  have mem {x} (hx : x ∈ S) : x ∈ s ∧ x ∈ Ioc a (a+b) ∧ a < l x := by
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,hl⟩
  have hsub : S.image f ⊆ windowJumps a b w := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨i,rfl⟩ := h.sample _ (mem hx).1
    rw [windowJumps,ite_eq_left hw]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem hx).2.1⟩,rfl⟩
  have hrem : ((S.image f).card:ℝ)*ε ≤ K-2+1 := by
    apply leaf_charge (l := g) he hu' (τ := windowJumps a b w) _ hsub
      (fun _ ht => (windowJumps_mem hb (hsub ht)).2)
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      rw [hg]
      exact ⟨div_nonneg (sub_nonneg.mpr (mem hx).2.2.le) hb.le,
        hf.monotone (h.left _ (mem hx).1)⟩
    · intro t ht t' ht' htt
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht'
      rw [hg]
      exact (hf (h.order _ (mem hx).1 _ (mem hy).1 (hf.lt_iff_lt.mp htt))).le
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      rw [hg]
      exact hk _ ⟨(mem hx).2.2,(h.left _ (mem hx).1).trans (mem hx).2.1.2⟩ (h.knot x (mem hx).1)
    · intro t ht z hz hzt
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      rw [hg]
      rw [windowJumps,ite_eq_left hw] at hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact hf (h.gap _ (mem hx).1 i (hf.lt_iff_lt.mp hzt))
    · rw [sub_mul]
      exact le_sub_iff_add_le.mpr (hq u hu')
  rw [Finset.card_image_of_injective _ hf.injective] at hrem
  have hcard : ((inWindow s a b).card:ℝ) ≤ (S.card:ℝ)+1 := by exact_mod_cast h.straddler a b
  change _ ≤ r*K
  rw [mul_comm, ← div_le_iff₀ hr', div_eq_mul_one_div]
  linarith only [mul_le_mul_of_nonneg_right hcard he.le, hrem, he']

end OracleCount
