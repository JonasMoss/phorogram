module
public import HistogramAIC.LikelihoodReduced
import CountClt.Efron
import Mathlib.Tactic

/-! Isolated spacings for the fixed-count exchange.
See oracle/notes/likelihood-count.md, "Trading cuts for a long gap". -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Blocks

variable {n : ℕ}

structure Block where
  B : Set ℝ
  U : Set ℝ
  V : Set ℝ
  mb : MeasurableSet B
  mu : MeasurableSet U
  mv : MeasurableSet V
  left : U ⊆ B
  right : V ⊆ B
  sep : Disjoint U V

namespace Block
variable (b : Block)

def cell (p : Fin n × Fin n) (i : Fin n) :=
  if i = p.1 then b.U else if i = p.2 then b.V else b.Bᶜ

def rect (p : Fin n × Fin n) : Set (Sample n) := univ.pi (b.cell p)

def hit (n : ℕ) := ⋃ p ∈ (Finset.univ : Finset (Fin n)).offDiag, b.rect p

theorem meas_rect (p : Fin n × Fin n) : MeasurableSet (b.rect p) := by
  apply MeasurableSet.pi (to_countable _)
  intro i _
  unfold cell
  split
  · exact b.mu
  split
  · exact b.mv
  exact b.mb.compl

theorem meas_hit : MeasurableSet (b.hit n) :=
  MeasurableSet.biUnion (to_countable _) fun p _ => b.meas_rect p

theorem mem_rect {p : Fin n × Fin n} (hp : p.1 ≠ p.2) {X : Sample n} :
    X ∈ b.rect p ↔ X p.1 ∈ b.U ∧ X p.2 ∈ b.V ∧
      ∀ i, i ≠ p.1 → i ≠ p.2 → X i ∉ b.B := by
  simp only [rect, Set.mem_pi, mem_univ, forall_const, cell]
  constructor
  · intro h
    exact ⟨by simpa using h p.1, by simpa [hp.symm] using h p.2,
      fun i h1 h2 => by simpa [h1,h2] using h i⟩
  rintro ⟨hu,hv,ho⟩ i
  split
  · next h => exact h.symm ▸ hu
  · next h =>
      split
      · next e => exact e.symm ▸ hv
      · next e => exact ho i h e

theorem disj : (↑(Finset.univ : Finset (Fin n)).offDiag : Set (Fin n × Fin n)).PairwiseDisjoint b.rect := by
  intro p hp q hq hne
  apply Set.disjoint_left.mpr
  intro X h k
  obtain ⟨u,v,_⟩ := (b.mem_rect (Finset.mem_offDiag.mp hp).2.2).mp h
  obtain ⟨u',v',o⟩ := (b.mem_rect (Finset.mem_offDiag.mp hq).2.2).mp k
  apply hne
  apply Prod.ext
  · by_contra e
    exact o _ e (fun f => Set.disjoint_left.mp b.sep u (f.symm ▸ v')) (b.left u)
  · by_contra e
    exact o _ (fun f => Set.disjoint_left.mp b.sep (f.symm ▸ u') v) e (b.right v)

theorem prob_hit (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hb : c ≤ linearLaw.real b.Bᶜ) (hu : 1/(2*n:ℝ) ≤ linearLaw.real b.U)
    (hv : 1/(2*n:ℝ) ≤ linearLaw.real b.V) :
    c^n/8 ≤ (iid n).real (b.hit n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  let a := 1/(2*n:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  rw [hit, measureReal_biUnion_finset (b.disj (n:=n)) (fun p _ => b.meas_rect p)]
  calc
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, c^n*a*a := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_univ,
        Fintype.card_fin, Nat.cast_sub (by nlinarith), Nat.cast_mul]
      unfold a
      have h : 0 < (n:ℝ) := by linarith
      field_simp
      nlinarith [mul_nonneg (pow_nonneg hc n) (show 0 ≤ (n:ℝ)^2-2*n by nlinarith)]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Measure.real_def, rect, iid, Measure.pi_pi, ENNReal.toReal_prod]
      have he : c^n*a*a = ∏ i : Fin n, c * (if i = p.1 then a else 1) *
          (if i = p.2 then a else 1) := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; simp
      rw [he]
      apply Finset.prod_le_prod₀
      · intro i _
        split <;> split <;> positivity
      intro i _
      change _ ≤ linearLaw.real (b.cell p i)
      unfold cell
      have hca := mul_le_of_le_one_left ha hc'
      have ha' : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      split <;> split <;> try simp only [mul_one]
      · exact (mul_le_of_le_one_right (mul_nonneg hc ha) ha').trans (hca.trans hu)
      · exact hca.trans hu
      · exact hca.trans hv
      · exact hb
end Block

theorem Block.stable (b : Block) (X : Sample n) (k : Fin n) (y : ℝ)
    (hx : X k ∉ b.B) (hy : y ∉ b.B) :
    Function.update X k y ∈ b.hit n ↔ X ∈ b.hit n := by
  simp only [Block.hit, mem_iUnion, Block.rect, Set.mem_pi, mem_univ, forall_const]
  refine exists_congr fun p => exists_congr fun _ => forall_congr' fun i => ?_
  by_cases h : i = k
  · subst i
    rw [Function.update_self]
    unfold Block.cell
    split
    · exact iff_of_false (fun he => hy (b.left he)) (fun he => hx (b.left he))
    split
    · exact iff_of_false (fun he => hy (b.right he)) (fun he => hx (b.right he))
    exact iff_of_true hy hx
  rw [Function.update_of_ne h]

variable {m : ℕ} (b : Fin m → Block)

def total (X : Sample n) : ℝ := ∑ i, ((b i).hit n).indicator 1 X

theorem meas_total : Measurable (total (n:=n) b) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (b i).meas_hit

theorem total_lp : MemLp (total b) 2 (iid n) := by
  refine MemLp.of_bound (meas_total b).aestronglyMeasurable m (ae_of_all _ fun X => ?_)
  unfold total
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_card_nsmul Finset.univ
    (fun i => ‖((b i).hit n).indicator (1 : Sample n → ℝ) X‖) 1
    (fun i _ => by simp only [Set.indicator, Pi.one_apply]; split <;> simp))

theorem sensitivity (hd : Pairwise fun i j => Disjoint (b i).B (b j).B)
    (X : Sample n) (k : Fin n) (y : ℝ) :
    |total b X - total b (Function.update X k y)| ≤ 2 := by
  classical
  have h (x : ℝ) : (∑ i, if x ∈ (b i).B then (1:ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    suffices (Finset.univ.filter (fun i => x ∈ (b i).B)).card ≤ 1 by exact_mod_cast this
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  unfold total
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu := add_le_add (h (X k)) (h y)
  rw [← Finset.sum_add_distrib, one_add_one_eq_two] at hu
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hu
  by_cases hx : X k ∈ (b i).B
  · simp only [Set.indicator, Pi.one_apply, ite_eq_left hx]
    split_ifs <;> norm_num
  by_cases hy : y ∈ (b i).B
  · simp only [Set.indicator, Pi.one_apply, ite_eq_right hx, ite_eq_left hy]
    split_ifs <;> norm_num
  simp [Set.indicator, (b i).stable X k y hx hy, hx, hy]

theorem var_bound (hd : Pairwise fun i j => Disjoint (b i).B (b j).B) :
    variance (total b) (iid n) ≤ 2*n := by
  refine (CLT.efron_stein (fun _ : Fin n => linearLaw) (total_lp b)).trans ?_
  have h (i : Fin n) : (∫ p, (total b p.1 - total b (Function.update p.1 i (p.2 i)))^2
      ∂((iid n).prod (iid n))) ≤ 4 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (4:ℝ)) (ae_of_all _ fun p => ?_)).trans (by simp)
    have := sensitivity b hd p.1 i (p.2 i)
    rw [abs_le] at this
    change _ ^ 2 ≤ (4:ℝ)
    nlinarith [this.1,this.2]
  apply le_trans (b := ∑ _i : Fin n, (1/2:ℝ)*4)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by norm_num)
  norm_num [mul_comm]

theorem rare (hd : Pairwise fun i j => Disjoint (b i).B (b j).B)
    {p r : ℝ} (hr : 0 < r) (hn : 0 < (n:ℝ))
    (h : ∀ i, p ≤ (iid n).real ((b i).hit n)) (hm : 2*(r*n) ≤ m*p) :
    (iid n).real {X | total b X < r*n} ≤ (2/r^2)/n := by
  have he : 2*(r*n) ≤ ∫ X, total b X ∂iid n := by
    unfold total
    rw [integral_finsetSum (f := fun i => ((b i).hit n).indicator (1 : Sample n → ℝ)) _ (fun i _ => (integrable_const (1:ℝ)).indicator (b i).meas_hit)]
    refine hm.trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        (h i).trans_eq (integral_indicator_one (μ:=iid n) (b i).meas_hit).symm))
  have hp := meas_ge_le_variance_div_sq (total_lp b (n:=n)) (mul_pos hr hn)
  refine le_trans (measureReal_mono (μ := iid n) (s₂ := {X | r*n ≤ |total b X - ∫ Y, total b Y ∂iid n|}) ?_) ?_
  · intro X hx
    change total b X < r*n at hx
    change r*n ≤ |total b X - ∫ Y, total b Y ∂iid n|
    apply le_trans _ (neg_le_abs _)
    linarith
  refine (ENNReal.toReal_mono (by finiteness) hp).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine (div_le_div_of_nonneg_right (var_bound b hd) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem mass {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (y-x)/2 ≤ linearLaw.real (Ioc x y) ∧ linearLaw.real (Ioc x y) ≤ 2*(y-x) := by
  have he : linearLaw.real (Ioc x y) = ∫ t in Ioc x y, density t := by
    rw [← integral_indicator_one measurableSet_Ioc, integrate_linear]
    have e : (fun t => density t * (Ioc x y).indicator (1 : ℝ → ℝ) t) = (Ioc x y).indicator density := by
      ext t; simp [Set.indicator]
    rw [e]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc hx hy)]
  have hi : IntegrableOn density (Ioc x y) volume :=
    (Continuous.integrableOn_Icc (by unfold density; fun_prop)).mono_set Ioc_subset_Icc_self
  have lo := setIntegral_mono_on (integrableOn_const (C := (1/2:ℝ))) hi measurableSet_Ioc
    (fun t ht => by unfold density; linarith [ht.1])
  have up := setIntegral_mono_on hi (integrableOn_const (C := (2:ℝ))) measurableSet_Ioc
    (fun t ht => by unfold density; linarith [ht.2])
  rw [he]
  simp only [setIntegral_const, Real.volume_real_Ioc_of_le h, smul_eq_mul] at lo up
  constructor <;> linarith

variable {L : ℕ}

def grid (hL : 7 ≤ L) (hn : 0 < n) (i : Fin (n/L)) : Block :=
  let x := (i.val:ℝ)*L
  have h : (7:ℝ) ≤ L := by exact_mod_cast hL
  { B := Ioc (x/n) ((x+L)/n)
    U := Ioc ((x+2)/n) ((x+3)/n)
    V := Ioc ((x+L-3)/n) ((x+L-2)/n)
    mb := measurableSet_Ioc
    mu := measurableSet_Ioc
    mv := measurableSet_Ioc
    left := Ioc_subset_Ioc (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
    right := Ioc_subset_Ioc (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
    sep := Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) (by positivity)) }

theorem ordered {i j : Fin (n/L)} (h : i < j) :
    ((i.val:ℝ)*L+L)/n ≤ ((j.val:ℝ)*L)/n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ j.val from h)) (by positivity)

theorem grid_disjoint (hL : 7 ≤ L) (hn : 0 < n) :
    Pairwise fun i j => Disjoint (grid hL hn i).B (grid hL hn j).B := by
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · exact Ioc_disjoint_Ioc_of_le (ordered h)
  · exact (Ioc_disjoint_Ioc_of_le (ordered h)).symm

theorem grid_prob (hL : 7 ≤ L) (hn : 0 < n) (hl : 4*L ≤ n) (i : Fin (n/L)) :
    Real.exp (-(4*L:ℝ))/8 ≤ (iid n).real ((grid hL hn i).hit n) := by
  let x := (i.val:ℝ)*L
  have hx : 0 ≤ x := by unfold x; positivity
  have hp : (0:ℝ) < n := by positivity
  have h : (7:ℝ) ≤ L := by exact_mod_cast hL
  have he : x+L ≤ n := by
    unfold x
    rw [← add_one_mul]
    exact_mod_cast (Nat.mul_le_mul_right L i.isLt).trans (Nat.div_mul_le_self n L)
  have H : (4:ℝ)*L ≤ n := by exact_mod_cast hl
  have hh (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ n) :=
    mass (div_nonneg hu hp.le) (div_le_div_of_nonneg_right huv hp.le)
      (div_le_one_of_le₀ hv hp.le)
  let z := 4*(L:ℝ)/n
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := div_le_one_of_le₀ H hp.le
  have hz0 : Real.exp (-z) ≤ 1-z/2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (show 0 ≤ 1-z/2 by linarith)]
  rw [show -(4*L:ℝ) = (n:ℝ)*(-z) by unfold z; field_simp, Real.exp_natCast_mul]
  apply Block.prob_hit _ (by omega) (Real.exp_pos _).le (by linarith)
  · rw [measureReal_compl (grid hL hn i).mb, probReal_univ]
    change _ ≤ 1-linearLaw.real (Ioc (x/n) ((x+L)/n))
    have hm := (hh x (x+L) hx (by linarith) he).2
    rw [show 2*((x+L)/n-x/n) = z/2 by unfold z; ring] at hm
    linarith
  · refine le_trans ?_ (hh (x+2) (x+3) (by linarith) (by linarith) (by linarith)).1
    exact le_of_eq (by ring)
  · refine le_trans ?_ (hh (x+L-3) (x+L-2) (by linarith) (by linarith) (by linarith)).1
    exact le_of_eq (by ring)

/-- Endpoints are distinct observations. All other observations are
outside the gap and its two margins. There are points on both sides. -/
def Isolated (X : Sample n) (A a b : ℝ) : Prop :=
  a < b ∧ A/n ≤ b-a ∧ (∃ k, X k = a) ∧ (∃ k, X k = b) ∧
  (∃ k, X k < a) ∧ (∃ k, b < X k) ∧
  ∀ k, X k = a ∨ X k = b ∨ X k ≤ a-1/n ∨ b+1/n ≤ X k

/-- Disjoint containers allow the lower bounds on the gap integrals
to be summed without choosing an ordering of the successful blocks. -/
def Many (X : Sample n) (A ρ : ℝ) : Prop :=
  ∃ (m : ℕ) (s : Finset (Fin m)) (I : Fin m → Set ℝ),
    ρ*n ≤ s.card ∧ Pairwise (fun i j => Disjoint (I i) (I j)) ∧
    ∀ i ∈ s, ∃ a b, Isolated X A a b ∧ Ioc a b ⊆ I i

theorem inside {X : Sample n} {hL : 7 ≤ L} {hn : 0 < n} {i : Fin (n/L)}
    (h : X ∈ (grid hL hn i).hit n) : ∃ k, X k ∈ (grid hL hn i).B := by
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp h
  exact ⟨p.1, (grid hL hn i).left (((grid hL hn i).mem_rect
    (Finset.mem_offDiag.mp hp).2.2).mp hx).1⟩

theorem isolate {X : Sample n} {A : ℝ} (hA : 0 < A) (ha : A+6 ≤ L)
    {hL : 7 ≤ L} {hn : 0 < n} {i j k : Fin (n/L)}
    (hji : j < i) (hik : i < k)
    (hj : X ∈ (grid hL hn j).hit n) (hi : X ∈ (grid hL hn i).hit n)
    (hk : X ∈ (grid hL hn k).hit n) :
    ∃ a b, Isolated X A a b ∧ Ioc a b ⊆ (grid hL hn i).B := by
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hi
  obtain ⟨hu,hv,ho⟩ := ((grid hL hn i).mem_rect (Finset.mem_offDiag.mp hp).2.2).mp hx
  have u := (grid hL hn i).left hu
  have v := (grid hL hn i).right hv
  let x := (i.val:ℝ)*L
  change X p.1 ∈ Ioc ((x+2)/n) ((x+3)/n) at hu
  change X p.2 ∈ Ioc ((x+L-3)/n) ((x+L-2)/n) at hv
  have hd : A/n ≤ X p.2-X p.1 := by
    have h := div_le_div_of_nonneg_right (show A+(x+3) ≤ x+L-3 by linarith)
      (Nat.cast_nonneg (α:=ℝ) n)
    rw [add_div] at h
    linarith [hu.2,hv.1]
  refine ⟨X p.1,X p.2,⟨sub_pos.mp (lt_of_lt_of_le (by positivity) hd),hd,
    ⟨_,rfl⟩,⟨_,rfl⟩,?_,?_,?_⟩,Ioc_subset_Ioc u.1.le v.2⟩
  · obtain ⟨t,ht⟩ := inside hj
    exact ⟨t,lt_of_le_of_lt (ht.2.trans (ordered hji)) u.1⟩
  · obtain ⟨t,ht⟩ := inside hk
    exact ⟨t,lt_of_le_of_lt (v.2.trans (ordered hik)) ht.1⟩
  intro t
  by_cases h1 : t = p.1
  · exact Or.inl (congrArg X h1)
  by_cases h2 : t = p.2
  · exact Or.inr (Or.inl (congrArg X h2))
  have ht : X t ∉ Ioc (x/n) ((x+L)/n) := ho t h1 h2
  right; right
  by_cases h : X t ≤ x/n
  · left
    have hr : (x+2)/n = x/n+2*(1/(n:ℝ)) := by ring
    linarith [hu.1, (show 0 ≤ 1/(n:ℝ) by positivity)]
  right
  have hr : (x+L-2)/n = (x+L)/n-2*(1/(n:ℝ)) := by ring
  have ht' : (x+L)/n < X t := lt_of_not_ge (fun he => ht ⟨lt_of_not_ge h,he⟩)
  linarith [hv.2, (show 0 ≤ 1/(n:ℝ) by positivity)]

theorem many_of_total {X : Sample n} {A ρ : ℝ} (hA : 0 < A) (ha : A+6 ≤ L)
    {hL : 7 ≤ L} {hn : 0 < n} (hr : 2 ≤ ρ*n)
    (ht : 2*ρ*n ≤ total (grid hL hn) X) : Many X A ρ := by
  classical
  let s := Finset.univ.filter (fun i => X ∈ (grid hL hn i).hit n)
  have he : total (grid hL hn) X = s.card := by
    unfold total s
    simp only [Set.indicator, Pi.one_apply, Finset.sum_boole]
  have hs : 0 < s.card := by
    exact_mod_cast (show (0:ℝ) < s.card by linarith)
  let a := s.min' (Finset.card_pos.mp hs)
  let z := s.max' (Finset.card_pos.mp hs)
  have hmin : a ∈ s := Finset.min'_mem _ _
  have hmax : z ∈ s := Finset.max'_mem _ _
  refine ⟨n/L,(s.erase a).erase z, fun i => (grid hL hn i).B, ?_,grid_disjoint hL hn,?_⟩
  · have hc : s.card ≤ ((s.erase a).erase z).card+2 := by
      have hm := Finset.card_erase_of_mem hmin
      by_cases hz : z ∈ s.erase a
      · rw [Finset.card_erase_of_mem hz]; omega
      rw [Finset.erase_eq_of_notMem hz]; omega
    have hc' : (s.card:ℝ) ≤ ((s.erase a).erase z).card+2 := by exact_mod_cast hc
    linarith
  intro i hi
  obtain ⟨hz,hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨hm,hi⟩ := Finset.mem_erase.mp hi
  exact isolate hA ha (lt_of_le_of_ne (Finset.min'_le _ _ hi) hm.symm)
    (lt_of_le_of_ne (Finset.le_max' _ _ hi) hz)
    (Finset.mem_filter.mp hmin).2 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hmax).2

/-- For each fixed spacing threshold A, all sufficiently large iid
samples except a measurable event of probability at most C/n have
at least ρ n disjoint isolated spacings of length at least A/n. -/
theorem block_count {A : ℝ} (hA : 0 < A) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ B : Set (Sample n), MeasurableSet B ∧ (iid n).real B ≤ C/n ∧
        ∀ X ∉ B, Many X A ρ := by
  obtain ⟨L,hL'⟩ := exists_nat_gt (A+7)
  have hL : 7 ≤ L := by exact_mod_cast (show (7:ℝ) ≤ L by linarith)
  have hp : (0:ℝ) < L := by linarith
  let p := Real.exp (-(4*L:ℝ))/8
  let ρ := p/(8*L)
  have hpos : 0 < p := by unfold p; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,2/(2*ρ)^2,hr,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*L),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/ρ)] with n hl hn'
  have hn : 0 < n := by omega
  have hd := grid_disjoint hL hn
  refine ⟨{X | total (grid hL hn) X < 2*ρ*n},
    measurableSet_lt (meas_total _) measurable_const,?_,?_⟩
  · apply rare _ hd (by positivity) (by positivity) (grid_prob hL hn hl)
    have hmod := Nat.mod_lt n (show 0 < L by omega)
    have hm := Nat.div_add_mod n L
    have he : (n:ℝ) ≤ 2*(L*(↑(n/L):ℝ)) := by exact_mod_cast (show n ≤ 2*(L*(n/L)) by omega)
    unfold ρ p
    field_simp
    linarith
  intro X hx
  rw [div_le_iff₀ hr] at hn'
  exact many_of_total hA (by linarith) (by linarith) (not_lt.mp hx)

open GeneralPilot

/-- Remaining deterministic step. A sufficiently long isolated spacing
can be exploited unless the fit already incurs one of the two losses. -/
def Exchange : Prop :=
  ∀ M : ℝ, 0 < M → ∃ A : ℝ, 0 < A ∧ ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ X : Sample n, (∀ t, X t ∈ Ioo (0:ℝ) 1) → Function.Injective X → Many X A ρ →
      M * ((benchmark n X).k - (8:ℝ)) ≤ n * loss (benchmark n) X ∨
      δ ≤ loss (benchmark n) X

theorem countGap_of_exchange (h : Exchange) : CountGap := by
  intro M hM
  obtain ⟨A,hA,ha⟩ := h M hM
  obtain ⟨ρ,C,hr,hC,hb⟩ := block_count hA
  obtain ⟨δ,hδ,hd⟩ := ha ρ hr
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [hd,(tendsto_add_atTop_nat 1).eventually hb] with m he hh
  obtain ⟨B,hm,hp,hx⟩ := hh
  refine ⟨B,hm,hp,?_⟩
  filter_upwards [linearLaw_pi_interior (m+1), pi_ae_injective (μ:=linearLaw) (m+1)]
    with X hi hj
  exact fun hX => he X hi hj (hx X hX)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Blocks
