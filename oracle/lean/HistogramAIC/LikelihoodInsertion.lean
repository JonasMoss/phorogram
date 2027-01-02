module
public import HistogramAIC.LikelihoodUniform
public import HistogramAIC.LikelihoodLocalScore
import Mathlib.Tactic

/-! A fixed-sample likelihood scan with selected observation labels held fixed.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Insert

variable {n : ℕ} {l r M s : ℝ} {S : Finset (Fin n)}

def mix (S : Finset (Fin n)) (w : Sample n × Sample n) : Sample n :=
  fun i => if i ∈ S then w.1 i else w.2 i

theorem law (S : Finset (Fin n)) :
    MeasurePreserving (mix S) ((iid n).prod (iid n)) (iid n) := by
  let f := fun i : Fin n => fun z : ℝ × ℝ => if i ∈ S then z.1 else z.2
  have hf (i) : MeasurePreserving (f i) (linearLaw.prod linearLaw) linearLaw := by
    by_cases hi : i ∈ S
    · simpa [f,hi] using (measurePreserving_fst (μ:=linearLaw) (ν:=linearLaw))
    simpa [f,hi] using (measurePreserving_snd (μ:=linearLaw) (ν:=linearLaw))
  exact (measurePreserving_pi (fun _ => linearLaw.prod linearLaw)
    (fun _ => linearLaw) hf).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => linearLaw) (fun _ => linearLaw)).symm

theorem count_change (S : Finset (Fin n)) (X Y : Sample n) (l r : ℝ) :
    |(binCount (mix S (X,Y)) l r:ℝ)-binCount Y l r| ≤ S.card := by
  unfold binCount
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : Fin n, if i ∈ S then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i ∈ S
      · simp only [ite_eq_left h]
        split_ifs <;> norm_num
      simp [mix,h]
    _ = _ := by simp

theorem slice {A G : Set (Sample n)} {C : ℝ} (hA : MeasurableSet A)
    (hG : MeasurableSet G) (hc : 0 ≤ C)
    (inside : ∀ X Y, mix S (X,Y) ∈ A → X ∈ G)
    (bound : ∀ X ∈ G, (iid n).real {Y | mix S (X,Y) ∈ A} ≤ C) :
    (iid n).real A ≤ (iid n).real G * C := by
  rw [← (law S).measureReal_preimage hA.nullMeasurableSet,measureReal_def,
    Measure.prod_apply (hA.preimage (law S).measurable)]
  have he : (∫⁻ X, iid n (Prod.mk X ⁻¹' (mix S ⁻¹' A)) ∂iid n) ≤
      ∫⁻ X, G.indicator (fun _ => ENNReal.ofReal C) X ∂iid n := by
    apply lintegral_mono
    intro X
    by_cases hx : X ∈ G
    · rw [indicator_of_mem hx]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr (bound X hx)
    rw [indicator_of_notMem hx]
    have hz : Prod.mk X ⁻¹' (mix S ⁻¹' A) = ∅ :=
      eq_empty_of_forall_notMem fun Y hy => hx (inside X Y hy)
    simp [hz]
  rw [lintegral_indicator hG,lintegral_const,Measure.restrict_apply_univ] at he
  apply (ENNReal.toReal_mono (by finiteness) he).trans_eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,mul_comm,measureReal_def]


variable {K d : ℕ}

def High (X : Sample n) (l r : ℝ) (K : ℕ) (M s : ℝ) :=
  0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ 1/2 ≤ mass n l r ∧ mass n l r ≤ M ∧
  1 ≤ binCount X l r ∧ binCount X l r ≤ K ∧ s ≤ excess X l r

private theorem tilt_le {k y u : ℝ} (hM : 1 ≤ M)
    (hk : 1 ≤ k) (hK : k ≤ M) (hy : 1/2 ≤ y) (hm : y ≤ M)
    (hu : |k-u| ≤ d) :
    dev k y ≤ tilt (k/y) u y + d*log (2*M) := by
  have hp : 0 < y := by linarith
  have hk' : 0 < k := by linarith
  have h₁ : k/y ≤ 2*M := (div_le_iff₀ hp).mpr (by nlinarith)
  have h₂ : y/k ≤ 2*M := (div_le_iff₀ hk').mpr (by nlinarith)
  have hl : |log (k/y)| ≤ log (2*M) := by
    apply abs_le.mpr
    have hh := log_le_log (div_pos hp hk') h₂
    rw [log_div hp.ne' hk'.ne'] at hh
    refine ⟨?_,log_le_log (div_pos hk' hp) h₁⟩
    rw [log_div hk'.ne' hp.ne']
    linarith
  have he := mul_le_mul hu hl (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← abs_mul] at he
  unfold dev tilt
  have h : k/y*y = k := div_mul_cancel₀ _ hp.ne'
  linarith [(abs_le.mp he).2]

def cost (K d : ℕ) (M s : ℝ) := (K:ℝ)*(2*M)^d*exp (-s)

def HighAt (m : ℕ) (X : Sample n) (l r : ℝ) (K : ℕ) (M s : ℝ) :=
  0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ 1/2 ≤ mass m l r ∧ mass m l r ≤ M ∧
  1 ≤ binCount X l r ∧ binCount X l r ≤ K ∧
  s ≤ dev (binCount X l r) (mass m l r)

/-- Score with nominal intensity m while sampling n points. -/
theorem fixed_shift {m : ℕ} (hm0 : 0 < m) {e : ℝ}
    (hshift : M*|(m:ℝ)-n| ≤ e*m)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (hd : S.card ≤ d)
    (X : Sample n) (l r s : ℝ) :
    (iid n).real {Y | HighAt m (mix S (X,Y)) l r K M s} ≤ cost K d M (s-e) := by
  let A : Set (Sample n) := {Y | HighAt m (mix S (X,Y)) l r K M s}
  have hp : 0 < 2*M := by linarith
  rcases A.eq_empty_or_nonempty with ha|⟨Y,hY⟩
  · change (iid n).real A ≤ _
    rw [ha,measureReal_empty]
    unfold cost
    positivity
  obtain ⟨hl,hlr,hr,hy,hm,_⟩ := hY
  have hy' : 0 < mass m l r := by linarith
  have eq : (m:ℝ)*linearLaw.real (Ioc l r) = mass m l r := by
    rw [affine_mass hl hlr hr]
    unfold mass cdf density
    ring
  let B := fun k : ℕ => hit n l r (k/mass m l r) ((s-e)-d*log (2*M))
  have sub : A ⊆ ⋃ k ∈ Finset.Icc 1 K, B k := by
    intro Z hZ
    obtain ⟨_,_,_,_,_,hk,hk',hs⟩ := hZ
    let k := binCount (mix S (X,Z)) l r
    refine mem_iUnion₂.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,hk'⟩,?_⟩
    change (s-e)-d*log (2*M) ≤ tilt (k/mass m l r) (binCount Z l r) (n*linearLaw.real (Ioc l r))
    have hkM := (Nat.cast_le (α:=ℝ)).mpr hk' |>.trans hK
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have ht := hs.trans (tilt_le hM hk1 hkM hy hm
      ((count_change S X Z l r).trans (Nat.cast_le.mpr hd)))
    have he : |mass m l r - k| ≤ M := abs_le.mpr ⟨by linarith,by linarith⟩
    have hb := (mul_le_mul he (le_refl |(m:ℝ)-n|) (abs_nonneg _) (by linarith)).trans hshift
    rw [← abs_mul] at hb
    have hid : (1-k/mass m l r)*(mass m l r - n*linearLaw.real (Ioc l r)) =
        (mass m l r-k)*((m:ℝ)-n)/m := by
      have hm0 : (m:ℝ) ≠ 0 := by positivity
      rw [← eq]
      have hp' : 0 < (m:ℝ)*linearLaw.real (Ioc l r) := eq.symm ▸ hy'
      have hp0 := right_ne_zero_of_mul hp'.ne'
      field_simp
    have hdif := hid.le.trans ((div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
      ((le_abs_self _).trans hb))
    unfold tilt at ht ⊢
    linarith
  refine (measureReal_mono (μ:=iid n) sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ B).trans ?_)
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 K, exp (-((s-e)-d*log (2*M))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact hit_prob n l r _ (div_pos hk' hy')
    _ = cost K d M (s-e) := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,
        show -((s-e)-d*log (2*M)) = d*log (2*M) + -(s-e) by ring,exp_add,exp_natCast_mul,exp_log hp]
      simp [cost,mul_assoc]


theorem fixed (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (hd : S.card ≤ d)
    (X : Sample n) (l r s : ℝ) :
    (iid n).real {Y | High (mix S (X,Y)) l r K M s} ≤ cost K d M s := by
  by_cases hn : 0 < n
  · simpa only [High,HighAt,excess,sub_zero] using
      fixed_shift hn (e:=0) (by simp) hM hK hd X l r s
  have he : {Y | High (mix S (X,Y)) l r K M s} = ∅ := by
    ext Y
    simp [High,mass,show (n:ℝ) = 0 by exact_mod_cast Nat.eq_zero_of_not_pos hn]
  rw [he,measureReal_empty]
  have hp : 0 < M := by linarith
  unfold cost
  positivity

theorem anchored {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (hd : S.card ≤ d)
    {A G : Set (Sample n)} (hA : MeasurableSet A) (hG : MeasurableSet G)
    (geom : ∀ X Y, mix S (X,Y) ∈ A → X ∈ G)
    (high : ∀ X ∈ A, High X (X i) (X j) K M s) :
    (iid n).real A ≤ (iid n).real G * cost K d M s := by
  have hm : 0 < M := by linarith
  apply slice hA hG (by unfold cost; positivity) geom
  intro X _
  refine le_trans ?_ (fixed hM hK hd X (X i) (X j) s)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro Y hY
  have he := high _ hY
  rw [show mix S (X,Y) i = X i by simp [mix,hi],
    show mix S (X,Y) j = X j by simp [mix,hj]] at he
  exact he


def window (i j : Fin n) (T : Set ℝ) (u : ℝ) := {X : Sample n |
  X i ∈ T ∧ X i ∈ Icc (0:ℝ) 1 ∧ X j ∈ Ioc (X i) (min 1 (X i+u))}

theorem window_meas (i j : Fin n) {T : Set ℝ} (hT : MeasurableSet T) (u : ℝ) :
    MeasurableSet (window i j T u) := by
  have hi : Measurable (fun X : Sample n => X i) := measurable_pi_apply _
  have hj : Measurable (fun X : Sample n => X j) := measurable_pi_apply _
  exact (hT.preimage hi).inter ((measurableSet_Icc.preimage hi).inter
    ((measurableSet_lt hi hj).inter
      (measurableSet_le hj (measurable_const.min (hi.add_const u)))))

theorem window_bound {i j : Fin n} (hne : i ≠ j) {T : Set ℝ}
    (hT : MeasurableSet T) {u : ℝ} (hu : 0 ≤ u) :
    (iid n).real (window i j T u) ≤ linearLaw.real T * (2*u) := by
  have eval (k : Fin n) : MeasurePreserving (Function.eval k) (iid n) linearLaw :=
    measurePreserving_eval _ _
  rw [← (eval i).measureReal_preimage hT.nullMeasurableSet]
  apply slice (S:={i}) (window_meas i j hT u) (hT.preimage (eval i).measurable) (by positivity)
  · intro X Y h
    change X i ∈ T
    simpa [mix] using h.1
  intro X _
  by_cases hx : X i ∈ Icc (0:ℝ) 1
  · let r := min 1 (X i+u)
    have hl : X i ≤ r := le_min hx.2 (by linarith)
    have hr : r ≤ 1 := min_le_left _ _
    have h : linearLaw.real (Ioc (X i) r) ≤ 2*u := by
      rw [affine_mass hx.1 hl hr]
      unfold density
      have hh : r ≤ X i+u := min_le_right _ _
      nlinarith [hx.2]
    rw [← (eval j).measureReal_preimage measurableSet_Ioc.nullMeasurableSet] at h
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
    intro Y hY
    change Y j ∈ Ioc (X i) r
    simpa [mix,hne.symm,r] using hY.2.2
  have he : {Y | mix {i} (X,Y) ∈ window i j T u} = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun Y h => hx (by simpa [mix] using h.2.1)
  rw [he,measureReal_empty]
  positivity


def witness (i j : Fin n) (T : Set ℝ) (K : ℕ) (M s : ℝ) :=
  window i j T (2*M/n) ∩ {X | High X (X i) (X j) K M s}

variable {T : Set ℝ}

theorem witness_meas (i j : Fin n) (hT : MeasurableSet T) :
    MeasurableSet (witness i j T K M s) := by
  apply (window_meas i j hT _).inter
  have hi : Measurable (fun X : Sample n => X i) := measurable_pi_apply _
  have hj : Measurable (fun X : Sample n => X j) := measurable_pi_apply _
  have hc := PoissonGrid.count_meas hi hj
  have hm : Measurable (fun X : Sample n => mass n (X i) (X j)) := by
    unfold mass cdf
    fun_prop
  have he : Measurable (fun X : Sample n => excess X (X i) (X j)) := by
    unfold excess dev
    fun_prop
  simp only [High,ofPred_and]
  exact (measurableSet_le measurable_const hi).inter ((measurableSet_le hi hj).inter
    ((measurableSet_le hj measurable_const).inter ((measurableSet_le measurable_const hm).inter
    ((measurableSet_le hm measurable_const).inter ((measurableSet_le measurable_const hc).inter
    ((measurableSet_le hc measurable_const).inter (measurableSet_le measurable_const he)))))))

theorem witness_bound (i j : Fin n) (hT : MeasurableSet T)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) :
    (iid n).real (witness i j T K M s) ≤
      linearLaw.real T * (2*(2*M/n)) * cost K 2 M s := by
  have hm : 0 < M := by linarith
  by_cases h : i = j
  · subst j
    have he : witness i i T K M s = ∅ :=
      eq_empty_of_forall_notMem fun X hx => (lt_irrefl _) hx.1.2.2.1
    rw [he,measureReal_empty]
    unfold cost
    positivity
  refine le_trans (anchored (S:={i,j}) (i:=i) (j:=j) (d:=2) (G:=window i j T (2*M/n))
    (by simp) (by simp) hM hK (by simp [h]) (witness_meas i j hT)
    (window_meas _ _ hT _) ?_ (fun _ hx => hx.2)) ?_
  · intro X Y hxy
    simpa [window,mix] using hxy.1
  exact mul_le_mul_of_nonneg_right (window_bound h hT (by positivity)) (by unfold cost; positivity)



def total {ι : Type} [Fintype ι] (A : ι → Set (Sample n)) (X : Sample n) :=
  ∑ i, (A i).indicator (fun _ => (1:ℝ)) X

theorem total_bound {ι : Type} [Fintype ι] {A : ι → Set (Sample n)} {C : ℝ}
    (hm : ∀ i, MeasurableSet (A i)) (hp : ∀ i, (iid n).real (A i) ≤ C) (t : ℝ) :
    t * (iid n).real {X | t ≤ total A X} ≤ ∫ X, total A X ∂iid n ∧
    (∫ X, total A X ∂iid n) ≤ Fintype.card ι * C := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable ((A i).indicator (fun _ => (1:ℝ))) (iid n) :=
    (integrable_const _).indicator (hm i)
  constructor
  · apply mul_meas_ge_le_integral_of_nonneg _ (integrable_finsetSum _ hi)
    exact Filter.Eventually.of_forall fun X =>
      Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  unfold total
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ _i : ι, C := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_indicator_const _ (hm i),smul_eq_mul,mul_one]
      exact hp i
    _ = _ := by simp

def pairs (n : ℕ) (T : Set ℝ) (K : ℕ) (M s : ℝ) :=
  total (fun p : Fin n × Fin n => witness p.1 p.2 T K M s)

theorem pairs_bound (n : ℕ) (hT : MeasurableSet T)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (s t : ℝ) :
    t * (iid n).real {X | t ≤ pairs n T K M s X} ≤ ∫ X, pairs n T K M s X ∂iid n ∧
    (∫ X, pairs n T K M s X ∂iid n) ≤ (n:ℝ)^2 *
      (linearLaw.real T * (2*(2*M/n)) * cost K 2 M s) := by
  simpa only [pairs,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using
    total_bound (A:=fun p : Fin n × Fin n => witness p.1 p.2 T K M s)
      (fun p => witness_meas _ _ hT) (fun p => witness_bound _ _ hT hM hK) t


theorem mem_witness {X : Sample n} {i j : Fin n} (hx : Regular X)
    (ht : X i ∈ T) (e : Bin X (X i) (X j))
    (hm : mass n (X i) (X j) ≤ M) (hk : binCount X (X i) (X j) ≤ K)
    (hs : s ≤ excess X (X i) (X j)) : X ∈ witness i j T K M s := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have hl := (hx.inside i).1.le
  have hr := (hx.inside j).2.le
  have he : (X j-X i)/2 ≤ cdf (X j)-cdf (X i) := by unfold cdf; nlinarith [e.lt]
  have hy : (n:ℝ)*(X j-X i)/2 ≤ mass n (X i) (X j) := by
    unfold mass
    linarith [mul_le_mul_of_nonneg_left he hn.le]
  have hw : X j-X i ≤ 2*M/n := (le_div_iff₀ hn).mpr (by linarith)
  have hb := (div_le_iff₀ hn).mp e.width
  exact ⟨⟨ht,⟨hl,(hx.inside i).2.le⟩,e.lt,le_min hr (by linarith)⟩,
    hl,e.lt.le,hr,by linarith,hm,e.count,hk,hs⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Insert
