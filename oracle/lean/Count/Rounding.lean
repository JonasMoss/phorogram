module

public import Count.Dyadic
public import Mathlib.Algebra.Order.Round

/-! Quantization of a dyadic step approximation with control of variation. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.Dyadic

structure Rounded (u : ℝ → ℝ) (j : ℕ) (v : ℝ → ℝ) : Prop where
  code : ∀ {d k : ℕ}, Leaf u j d k → ∃ z : ℤ, ∀ x ∈ Ico (left d k) (right d k),
    v x = (z:ℝ) * width j / 8
  last : ∀ {d k : ℕ}, Leaf u j d k → right d k = 1 → v 1 = v (left d k)
  approx : ∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ width j
  variation : ∀ {ι : Type} [Fintype ι] {s t : ι → ℝ}, DisjointIntervals 0 1 s t →
    ∑ i, |v (t i) - v (s i)| ≤ 2

variable {u : ℝ → ℝ} {j d k : ℕ}

/-- Variation accumulated up to time t. Subintervals in an increment
family need not be adjacent. -/
def spent (u : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {a | ∃ (ι : Type) (_inst : Fintype ι) (p q : ι → ℝ), DisjointIntervals 0 t p q ∧
    a = ∑ i, |u (q i) - u (p i)|}

def clock (u : ℝ → ℝ) (t : ℝ) : ℝ := sSup (spent u t)

private lemma zero_spent (u : ℝ → ℝ) (t : ℝ) : 0 ∈ spent u t := by
  refine ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, ?_, by simp⟩
  exact ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

private lemma spent_le (hu : HasEnergyOn u 0 1 1) {t a : ℝ} (ht : t ≤ 1)
    (ha : a ∈ spent u t) : a ≤ 1 := by
  obtain ⟨ι, _, p, q, h, rfl⟩ := ha
  simpa using hu.variation (s := p) (t := q)
    ⟨h.left, h.lt, fun i => (h.right i).trans ht, h.sep⟩

theorem clock_bounds (hu : HasEnergyOn u 0 1 1) {t : ℝ} (ht : t ≤ 1) :
    clock u t ∈ Icc (0:ℝ) 1 :=
  ⟨le_csSup ⟨1, fun _ ha => spent_le hu ht ha⟩ (zero_spent u t),
    csSup_le ⟨_,zero_spent u t⟩ (fun _ ha => spent_le hu ht ha)⟩

theorem clock_increment (hu : HasEnergyOn u 0 1 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |u y - u x| ≤ clock u y - clock u x := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rw [le_sub_comm]
  refine csSup_le ⟨_,zero_spent u x⟩ ?_
  rintro _ ⟨ι, _, p, q, h, rfl⟩
  rw [le_sub_iff_add_le, add_comm]
  refine le_csSup ⟨1, fun _ ha => spent_le hu hy ha⟩
    ⟨Option ι, inferInstance, (fun i => i.elim x p), (fun i => i.elim y q), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_|i)
      exact hx
      exact h.left i
    · rintro (_|i)
      exact hxy
      exact h.lt i
    · rintro (_|i)
      exact le_rfl
      exact (h.right i).trans hxy.le
    · rintro (_|i) (_|k) hik
      · exact False.elim (hik rfl)
      · exact Or.inr (h.right k)
      · exact Or.inl (h.right i)
      · exact h.sep (fun h => hik (congrArg Option.some h))
  · rw [Fintype.sum_option]
    rfl

def quantize (j : ℕ) (x : ℝ) : ℝ := (round (x * 8 / width j) : ℝ) * width j / 8

lemma quantize_error (j : ℕ) (x : ℝ) : |x - quantize j x| ≤ width j / 16 := by
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x * 8 / width j)) (width_pos j).le
  unfold quantize
  have he : x - (round (x * 8 / width j) : ℝ) * width j / 8 =
      (x * 8 / width j - (round (x * 8 / width j) : ℝ)) * width j / 8 := by
    have hw := width_pos j
    field_simp
  rw [he, abs_div, abs_mul, abs_of_pos (width_pos j), abs_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith

/-- Greedy updates. The map f remembers the time of the last update,
so every change consumes variation on a disjoint part of the curve. -/
theorem anchors (hu : HasEnergyOn u 0 1 1) (j : ℕ) (S : Finset ℝ)
    (hS : ∀ x ∈ S, x ∈ Icc (0:ℝ) 1) :
    ∃ f : ℝ → ℝ,
      (∀ x ∈ S, f x ∈ Icc (0:ℝ) x ∧ |u x - quantize j (u (f x))| ≤ width j / 2) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≤ y →
        |quantize j (u (f y)) - quantize j (u (f x))| ≤
          2 * (clock u (f y) - clock u (f x))) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert a S hlt ih =>
    have ha := hS a (Finset.mem_insert_self _ _)
    have hw := width_pos j
    have hq := quantize_error j (u a)
    have hq' : |u a - quantize j (u a)| ≤ width j / 2 := by linarith
    by_cases hs : S.Nonempty
    · obtain ⟨f,hf,hg⟩ := ih (fun x h => hS x (Finset.mem_insert_of_mem h))
      let b := S.max' hs
      have hb : b ∈ S := Finset.max'_mem _ _
      have hfb := (hf b hb).1
      have hba := hfb.2.trans (hlt b hb).le
      let c := if |u a - quantize j (u (f b))| ≤ width j / 2 then f b else a
      have hc : c ∈ Icc (0:ℝ) a ∧ |u a - quantize j (u c)| ≤ width j / 2 ∧
          |quantize j (u c) - quantize j (u (f b))| ≤
            2 * (clock u c - clock u (f b)) := by
        unfold c
        split_ifs with h
        · exact ⟨⟨hfb.1,hba⟩,h,by simp⟩
        · refine ⟨⟨ha.1, le_rfl⟩,hq',?_⟩
          have hbe := quantize_error j (u (f b))
          have hcost := clock_increment hu hfb.1 hba ha.2
          have ht := abs_sub_le (u a) (u (f b)) (quantize j (u (f b)))
          have hv := abs_sub_le (quantize j (u a)) (u a) (quantize j (u (f b)))
          rw [abs_sub_comm (quantize j (u a)) (u a)] at hv
          linarith
      let g := fun x => if x = a then c else f x
      have ga : g a = c := ite_eq_left rfl
      have gs (x : ℝ) (hx : x ∈ S) : g x = f x := ite_eq_right (hlt _ hx).ne
      refine ⟨g, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [ga]; exact ⟨hc.1,hc.2.1⟩
        · rw [gs x hx]; exact hf _ hx
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · simp
        · exact ((hlt _ hy).not_ge hxy).elim
        · rw [ga, gs x hx]
          apply (abs_sub_le _ (quantize j (u (f b))) _).trans
          linarith only [hg x hx b hb (Finset.le_max' S x hx), hc.2.2]
        · rw [gs x hx, gs y hy]
          exact hg x hx y hy hxy
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.insert_empty]
      refine ⟨fun _ => a, ?_, by simp⟩
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ⟨⟨ha.1,le_rfl⟩,hq'⟩

private lemma variation_of_clock {v C : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hC : ∀ x ∈ Icc (0:ℝ) 1, C x ∈ Icc (0:ℝ) η)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      |v y - v x| ≤ 2 * (C y - C x))
    {ι : Type} [Fintype ι] {s t : ι → ℝ} (h : DisjointIntervals 0 1 s t) :
    ∑ i, |v (t i) - v (s i)| ≤ 2 * η := by
  have hs (i : ι) : s i ∈ Icc (0:ℝ) 1 := ⟨h.left i, (h.lt i).le.trans (h.right i)⟩
  have ht (i : ι) : t i ∈ Icc (0:ℝ) 1 := ⟨(h.left i).trans (h.lt i).le, h.right i⟩
  have hinc (i : ι) := hv _ (hs i) _ (ht i) (h.lt i).le
  have hmono : MonotoneOn C (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    linarith only [abs_nonneg (v y - v x), hv x hx y hy hxy]
  let I := Finset.univ.filter (fun i => C (s i) < C (t i))
  have hd : DisjointIntervals 0 η (fun i : ↥I => C (s i)) (fun i => C (t i)) := by
    refine ⟨fun i => (hC _ (hs i)).1, fun i => (Finset.mem_filter.mp i.property).2,
      fun i => (hC _ (ht i)).2, ?_⟩
    intro i k hik
    exact (h.sep (show i.val ≠ k.val from fun e => hik (Subtype.ext e))).imp
      (hmono (ht i) (hs k)) (hmono (ht k) (hs i))
  have he : ∑ i : ↥I, |v (t i) - v (s i)| = ∑ i, |v (t i) - v (s i)| := by
    rw [Finset.sum_coe_sort I (fun i => |v (t i) - v (s i)|)]
    apply Finset.sum_filter_of_ne
    intro i _ hi
    linarith only [hinc i, lt_of_le_of_ne (abs_nonneg _) (Ne.symm hi)]
  rw [← he]
  refine (Finset.sum_le_sum fun i _ => hinc i.val).trans ?_
  rw [← Finset.mul_sum]
  linarith only [hd.sum_width_le hη]

/-- The endpoint t=1 uses the same value as the last interval. -/
def owns (d k : ℕ) (x : ℝ) : Prop :=
  x ∈ Ico (left d k) (right d k) ∨ x = 1 ∧ right d k = 1

lemma Leaf.owns_closed (_h : Leaf u j d k) {x : ℝ} (hx : owns d k x) :
    x ∈ Icc (left d k) (right d k) := by
  rcases hx with h' | ⟨rfl,he⟩
  · exact Ico_subset_Icc_self h'
  · exact ⟨(left_lt_right _ _).le.trans he.le, he.ge⟩

lemma Leaf.left_order {e i : ℕ} {x y : ℝ} (h : Leaf u j d k) (h' : Leaf u j e i)
    (hx : owns d k x) (hy : owns e i y) (hxy : x ≤ y) :
    left d k ≤ left e i := by
  by_cases he : (d,k) = (e,i)
  · cases he; exact le_rfl
  rcases h.disjoint h' he with hsep | hsep
  · exact (left_lt_right _ _).le.trans hsep
  have hge := (h.owns_closed hx).1.trans hxy
  rcases hy with hy | ⟨_,hy⟩
  · exact (hy.2.not_ge (hsep.trans hge)).elim
  · exact ((left_lt_right d k).not_ge
      ((right_le h.valid).trans (hy.ge.trans hsep))).elim

private lemma owned (hu : HasEnergyOn u 0 1 1) (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ d k, Leaf u j d k ∧ owns d k x := by
  rcases hx.2.eq_or_lt with rfl | hx'
  · obtain ⟨d,k,h,he⟩ := exists_last hu j
    exact ⟨d,k,h,Or.inr ⟨rfl,he⟩⟩
  · obtain ⟨d,k,h,hx'⟩ := exists_leaf hu j ⟨hx.1,hx'⟩
    exact ⟨d,k,h,Or.inl hx'⟩

/-- Keep the energy-dependent variation bound even on the finest grid. -/
theorem exists_rounded_energy {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hE : HasEnergyOn u 0 1 (η^2)) (j : ℕ) :
    ∃ v, Rounded u j v ∧ (∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ 3 * width j / 4) ∧
      ∀ {ι : Type} [Fintype ι] {s t : ι → ℝ}, DisjointIntervals 0 1 s t →
        ∑ i, |v (t i) - v (s i)| ≤ 2 * η := by
  classical
  have hu := hE.mono le_rfl le_rfl (pow_le_one₀ hη hη' (n := 2))
  let S := (partition u j).image (fun c => left c.1 c.2)
  have hS : ∀ x ∈ S, x ∈ Icc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨⟨d,k⟩,hc,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨left_nonneg _ _, (left_lt_right _ _).le.trans (right_le ((mem_partition hu).mp hc).valid)⟩
  obtain ⟨f,hf,hg⟩ := anchors hu j S hS
  choose D K hv using owned hu j
  let L (x : ℝ) := if hx : x ∈ Icc (0:ℝ) 1 then left (D x hx) (K x hx) else 0
  have hL (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : L x ∈ S := by
    simp only [L, hx, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨_, (mem_partition hu).mpr (hv x hx).1, rfl⟩
  have hm : MonotoneOn L (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    simp only [L, hx, hy, ↓reduceDIte]
    exact (hv x hx).1.left_order (hv y hy).1 (hv x hx).2 (hv y hy).2 hxy
  have he {d k : ℕ} (h : Leaf u j d k) {x : ℝ} (hx : owns d k x) :
      L x = left d k := by
    have hc := h.owns_closed hx
    have hx' := Icc_subset_Icc (left_nonneg _ _) (right_le h.valid) hc
    simp only [L, hx', ↓reduceDIte]
    exact le_antisymm ((hv x hx').1.left_order h (hv x hx').2 hx le_rfl)
      (h.left_order (hv x hx').1 hx (hv x hx').2 le_rfl)
  let v := fun x => quantize j (u (f (L x)))
  have happrox (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |u x - v x| ≤ 3 * width j / 4 := by
    obtain ⟨d,k,h,hx'⟩ := owned hu j x hx
    have hosc := h.osc ⟨le_rfl,(left_lt_right _ _).le⟩ (h.owns_closed hx')
    rw [← he h hx'] at hosc
    unfold v
    exact (abs_sub_le _ (u (L x)) _).trans (by
      linarith only [hosc, (hf _ (hL x hx)).2])
  have hvar {ι : Type} [Fintype ι] {s t : ι → ℝ} (h : DisjointIntervals 0 1 s t) :
      ∑ i, |v (t i) - v (s i)| ≤ 2 * η := by
    refine variation_of_clock (C := fun x => clock u (f (L x))) hη ?_ ?_ h
    · intro x hx
      have ht := ((hf _ (hL x hx)).1.2.trans (hS _ (hL x hx)).2)
      refine ⟨(clock_bounds hu ht).1, csSup_le ⟨_,zero_spent _ _⟩ ?_⟩
      rintro a ⟨ι, _, p, q, hp, rfl⟩
      simpa [Real.sqrt_sq hη] using hE.variation (s := p) (t := q)
        ⟨hp.left, hp.lt, fun i => (hp.right i).trans ht, hp.sep⟩
    · exact fun x hx y hy hxy => hg _ (hL x hx) _ (hL y hy) (hm hx hy hxy)
  refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, happrox, fun h => hvar h⟩
  · intro d k h
    refine ⟨round (u (f (left d k)) * 8 / width j), fun x hx => ?_⟩
    unfold v
    rw [he h (Or.inl hx)]
    rfl
  · intro d k h hr
    unfold v
    rw [he h (x := 1) (Or.inr ⟨rfl,hr⟩), he h (x := left d k) (Or.inl
      ⟨le_rfl,left_lt_right _ _⟩)]
  · intro x hx
    linarith only [happrox x hx, width_pos j]
  · intro ι _ s t h
    exact (hvar h).trans (by linarith)

theorem exists_rounded_strong (hu : HasEnergyOn u 0 1 1) (j : ℕ) :
    ∃ v, Rounded u j v ∧ (∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ 3 * width j / 4) := by
  obtain ⟨v,hv,ha,_⟩ := exists_rounded_energy zero_le_one le_rfl (u := u) (by simpa) j
  exact ⟨v,hv,ha⟩

theorem exists_rounded (hu : HasEnergyOn u 0 1 1) (j : ℕ) :
    ∃ v, Rounded u j v := by
  obtain ⟨v,hv,_⟩ := exists_rounded_strong hu j
  exact ⟨v,hv⟩

/-- When starting the chain at a scale dominating the whole curve, one
may take its starting approximation identically zero. -/
theorem rounded_zero (h : ∀ x ∈ Icc (0:ℝ) 1, |u x| ≤ width j) :
    Rounded u j (fun _ => 0) := by
  refine ⟨fun _ => ⟨0,by simp⟩, fun _ _ => rfl, ?_, ?_⟩
  · simpa using h
  · intro ι _ s t _
    simp

end OracleCount.Dyadic
