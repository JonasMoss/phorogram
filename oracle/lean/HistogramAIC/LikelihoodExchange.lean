module
public import HistogramAIC.LikelihoodPath
import Mathlib.Tactic

/-! Discharging the deterministic exchange for the linear law.
See oracle/notes/likelihood-count.md, "Trading cuts for a long gap". -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Trade

variable {n k : ℕ} {X : Sample n} {l r u T A B : ℝ}

def cap (T : ℝ) := 16*(2*T+6)*T

def weight (X : Sample n) (T l r : ℝ) : ℝ :=
  if val X l r - trial X l r (density l) ≤ cap T ∧
     val X l r - trial X l r (density r) ≤ cap T then 0 else 1

theorem budget (X : Sample n) (T : ℝ) : Budget X (weight X T) (2*cap T) := by
  constructor
  · intro x y; unfold weight; split <;> norm_num
  · intro x y; unfold weight; split <;> norm_num
  intro l u r e f h g
  simp only [weight] at h g
  split at h <;> [skip; linarith]
  split at g <;> [skip; linarith]
  have hopt := (e.join f).opt (show 0 < density u by unfold density; linarith [f.lo])
  rw [add_trial e.lt.le f.lt.le] at hopt
  grind

theorem endpoint (g : ℝ) (h : l ≤ r) (hu : u = l ∨ u = r) :
    (r-l)*(g-density u)^2 ≤ 4*(∫ x in Ioc l r, (g-density x)^2) := by
  let F := fun x => -(g-density x)^3/3
  have hd (x : ℝ) : HasDerivAt F ((g-density x)^2) x := by
    have he : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add _
    convert (((he.const_sub g).pow 3).neg.div_const 3) using 1
    ring
  rw [← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by unfold density; fun_prop) _ _)]
  unfold F density
  rcases hu with rfl|rfl
  · linarith [mul_le_mul_of_nonneg_left (endpoint_residual (g-(1/2+u)) (r-u)) (sub_nonneg.mpr h)]
  · linarith [mul_le_mul_of_nonneg_left (endpoint_residual (g-(1/2+u)) (l-u)) (sub_nonneg.mpr h)]

def D (a : Occupied n k) (l r : ℝ) := (n:ℝ)*(∫ x in Ioc l r, a.dev x)

theorem sum_D {ι : Type} (a : Occupied n k) (s : Finset ι) (L R : ι → ℝ)
    (sub : ∀ i ∈ s, Ioc (L i) (R i) ⊆ Ioc (0:ℝ) 1)
    (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ x, x ∈ Ioc (L i) (R i) → x ∈ Ioc (L j) (R j) → i = j)
    (z : ℝ) : ∑ i ∈ s, D a (L i) (R i) ≤ n*(a.fit z).kl := by
  classical
  let F := fun i => (Ioc (L i) (R i)).indicator a.dev
  have hi (i) : Integrable (F i) unitMeasure := a.dev_int.indicator measurableSet_Ioc
  have hh : (fun x => ∑ i ∈ s, F i x) ≤ᵐ[unitMeasure] a.dev := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    simp only [F]
    by_cases h : ∃ i ∈ s, x ∈ Ioc (L i) (R i)
    · obtain ⟨i,hi,hx'⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx']
      exact fun j hj hji => indicator_of_notMem (fun h => hji (dis j hj i hi x h hx')) _
    · push Not at h
      rw [Finset.sum_eq_zero (fun i hi => indicator_of_notMem (h i hi) _)]
      exact (a.local_bounds hx).1
  have h := integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) a.dev_int hh
  rw [integral_finsetSum _ (fun i _ => hi i),a.dev_eq z] at h
  unfold D
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro i hi
  unfold F unitMeasure
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (sub i hi)]

theorem cheap (a : Occupied n k) (e : Edge X l r)
    (he : ∀ x ∈ Ioc l r, a.hist x = ht X l r)
    (hT : 0 < T) (hd : D a l r ≤ T) (hu : u = l ∨ u = r) :
    val X l r - trial X l r (density u) ≤ cap T := by
  let g := ht X l r
  have sub : Ioc l r ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc e.lo e.hi
  have hi : IntegrableOn a.dev (Ioc l r) volume := IntegrableOn.mono_set a.dev_int sub
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  have hw := (div_le_iff₀ hn).mp e.width
  have hg : g ≤ 2*T+4 := by
    have h := setIntegral_mono_on (integrableOn_const (C:=g-4)) (hi.const_mul 2)
      measurableSet_Ioc (fun x hx => by
        have hp := (a.local_bounds (sub hx)).2.1
        rw [he x hx] at hp
        unfold g; linarith)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le e.lt.le,smul_eq_mul,integral_const_mul] at h
    unfold D at hd
    by_cases h' : 4 ≤ g
    · linarith [mul_le_mul_of_nonneg_left h hn.le,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h')]
    linarith
  have hf : IntegrableOn (fun x => (g-density x)^2) (Ioc l r) volume :=
    (Continuous.integrableOn_Icc (by unfold density; fun_prop)).mono_set Ioc_subset_Icc_self
  have h := setIntegral_mono_on hf (hi.const_mul (2*(2*T+6))) measurableSet_Ioc
    (fun x hx => by
      obtain ⟨hp,_,hs⟩ := a.local_bounds (sub hx)
      rw [he x hx] at hs
      have hb : density x ≤ 2 := by unfold density; linarith [(sub hx).2]
      exact hs.trans (mul_le_mul_of_nonneg_right (by unfold g at hg; linarith) hp))
  rw [integral_const_mul] at h
  have hp : 1/2 ≤ density u := by unfold density; rcases hu with rfl|rfl <;> linarith [e.lo,e.lt]
  rw [e.diff (by linarith : 0 < density u)]
  refine le_trans (mul_le_mul_of_nonneg_left (pooling_cost e.pos hp)
    (mul_nonneg hn.le (sub_nonneg.mpr e.lt.le))) ?_
  have h1 := (endpoint g e.lt.le hu).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  unfold cap
  unfold D at hd
  unfold g at h1
  linarith [mul_le_mul_of_nonneg_left h1 hn.le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*T+6 by linarith)]


theorem weight_bound [NeZero n] {c : Cuts n k} (hv : Valid c X) (hT : 0 < T) (z : ℝ) :
    T*(∑ i, weight X T (left c X i) (right c X i)) ≤ n*((bins hv).fit z).kl := by
  let a := bins hv
  have sub (i) : Ioc (left c X i) (right c X i) ⊆ Ioc (0:ℝ) 1 :=
    Ioc_subset_Ioc (a.lo i) (a.hi i)
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    (sum_D a Finset.univ (left c X) (right c X) (fun i _ => sub i)
      (fun i _ j _ x hx hy => (cover hv x (sub i hx)).unique hx hy) z)
  by_cases h : D a (left c X i) (right c X i) ≤ T
  · have he : ∀ x ∈ Ioc (left c X i) (right c X i), a.hist x = ht X (left c X i) (right c X i) :=
      fun x hx => a.hist_eq (sub i hx) (i:=i) hx
    have hu {u : ℝ} := cheap (u:=u) a (edges hv i) he hT h
    rw [weight,ite_eq_left ⟨hu (Or.inl rfl),hu (Or.inr rfl)⟩,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioc
      fun x hx => (a.local_bounds (sub i hx)).1)
  exact (mul_le_of_le_one_right hT.le ((budget X T).high _ _)).trans (le_of_not_ge h)

variable {w : ℝ → ℝ → ℝ} {a b : ℝ}

theorem piece (h : Budget X w B) (g : ℝ) (hg : 0 < g) (e : l = r ∨ Edge X l r) :
    ∃ m s d, Path X w l r m s d ∧ m ≤ 1 ∧ d ≤ m ∧ trial X l r g ≤ s := by
  rcases e with rfl|e
  · exact ⟨_,_,_,.nil _,by decide,by simp,by simp [trial,binCount]⟩
  exact ⟨_,_,_,single w e,le_rfl,by simpa using h.high l r,e.opt hg⟩

theorem split_edges (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hA : 1 ≤ A) (h : Blocks.Isolated X A a b) (e : Edge X l r) (hb : b ∈ Ioc l r) :
    l ≤ a ∧ (l = a ∨ Edge X l a) ∧ Edge X a b ∧ (b = r ∨ Edge X b r) := by
  obtain ⟨hab,hw,⟨i,rfl⟩,⟨j,rfl⟩,⟨p,hp⟩,⟨q,hq⟩,hh⟩ := h
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have hz : 0 < 1/(n:ℝ) := by positivity
  have hl : l = X i ∨ l ≤ X i-1/n := by
    rcases e.start with rfl|⟨t,rfl⟩
    · right; rcases hh p with h|h|h|h <;> linarith [(hx p).1]
    rcases hh t with h|h|h|h <;> first | exact Or.inl h | exact Or.inr h | exfalso; linarith [hb.1]
  have hr : X j = r ∨ X j+1/n ≤ r := by
    rcases e.stop with rfl|⟨t,rfl⟩
    · right; rcases hh q with h|h|h|h <;> linarith [(hx q).2]
    rcases hh t with h|h|h|h <;> first | exact Or.inl h.symm | exact Or.inr h | exfalso; linarith [hb.2]
  refine ⟨by rcases hl with h|h <;> linarith,?_,?_,?_⟩
  · rcases hl with h|h
    · exact Or.inl h
    exact Or.inr ⟨e.lo,(hx i).2.le,e.start,Or.inr ⟨i,rfl⟩,by linarith,i,by linarith,le_rfl⟩
  · exact ⟨(hx i).1.le,(hx j).2.le,Or.inr ⟨i,rfl⟩,Or.inr ⟨j,rfl⟩,
      (div_le_div_of_nonneg_right hA hn.le).trans hw,j,hab,le_rfl⟩
  rcases hr with h|h
  · exact Or.inl h
  right
  refine ⟨(hx j).1.le,e.hi,Or.inr ⟨j,rfl⟩,e.stop,by linarith,?_⟩
  rcases e.stop with rfl|⟨t,rfl⟩
  · exact ⟨q,hq,(hx q).2.le⟩
  exact ⟨t,by linarith,le_rfl⟩

theorem gap_score (hi : Function.Injective X) (h : Blocks.Isolated X A a b)
    (e : Edge X a b) (g : ℝ) (hg : 1/4 ≤ g) :
    A/8-1 ≤ val X a b - trial X a b g := by
  obtain ⟨hab,hw,_,⟨j,rfl⟩,_,_,hh⟩ := h
  have hn : 0 < (n:ℝ) := by exact_mod_cast j.pos
  have hpos : 0 < 1/(n:ℝ) := by positivity
  have hc : binCount X a (X j) = 1 := by
    unfold binCount
    rw [Finset.sum_eq_single j,ite_eq_left (show X j ∈ Ioc a (X j) from ⟨hab,le_rfl⟩)]
    · intro i _ hij
      apply ite_eq_right
      intro he
      rcases hh i with h|h|h|h <;> first | exact hij (hi h) | linarith [he.1,he.2]
    · simp
  let t := (n:ℝ)*(X j-a)
  have ht : 0 < t := mul_pos hn (sub_pos.mpr hab)
  have hm : t*Trade.ht X a (X j) = 1 := by simpa [hc] using e.mass
  have hp : 0 < g := by linarith
  have he : Trade.ht X a (X j) / g = (t*g)⁻¹ := by field_simp; linarith
  rw [e.diff hp,he,Real.log_inv]
  change _ ≤ t * _
  rw [mul_add,mul_sub,← mul_assoc,hm]
  rw [div_le_iff₀ hn] at hw
  have htg := mul_le_mul_of_nonneg_left hg ht.le
  unfold t at *
  linarith [gap_gain (mul_pos ht hp)]


theorem gap_low [NeZero n] (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (h : Blocks.Isolated X A a b) (hA : 1 ≤ A) (hB : 2*B < A/8-1)
    (hb : 0 ≤ B) (hw : Budget X w B) (hv : Valid (mle n k X) X)
    (hd : 2*(∑ j, w (left (mle n k X) X j) (right (mle n k X) X j)) < (k:ℝ)-7) :
    ∀ x ∈ Ioc a b, (bins hv).hist x < 1/4 := by
  obtain ⟨j,hj⟩ := h.2.2.2.1
  have hu : b ∈ Ioc (0:ℝ) 1 := hj ▸ hv.1 j
  obtain ⟨i,hi',_⟩ := cover hv b hu
  let l := left (mle n k X) X i
  let r := right (mle n k X) X i
  have e : Edge X l r := edges hv i
  obtain ⟨hl,el,eg,er⟩ := split_edges hx hA h e hi'
  have hr : b ≤ r := hi'.2
  intro x hx'
  rw [(bins hv).hist_eq (i:=i) (Ioc_subset_Ioc (e.lo.trans hl) (hr.trans e.hi) hx')
    (Ioc_subset_Ioc hl hr hx')]
  change ht X l r < 1/4
  by_contra! hhigh
  obtain ⟨m,s,d,p,hm,hd',hs⟩ := piece hw _ e.pos el
  obtain ⟨m',t,f,q,hm',hf,ht'⟩ := piece hw _ e.pos er
  have pp := (p.append (single w eg)).append q
  have hcost : d+w a b+f ≤ ((m+1+m':ℕ):ℝ) := by push_cast; linarith [hw.high a b]
  have hmax := no_gain hw hb hv hd i (m:=m+1+m') (by omega) (by omega) pp hcost
  change s+val X a b+t ≤ val X l r+2*B at hmax
  have hscore : val X l r = trial X l a (ht X l r) + trial X a b (ht X l r) +
      trial X b r (ht X l r) := by
    unfold val
    rw [add_trial (hl.trans eg.lt.le) hr,add_trial hl eg.lt.le]
  linarith [gap_score hi h eg _ hhigh]

theorem dev_low (g : Occupied n k) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (h : g.hist x < 1/4) : 1/100 ≤ g.dev x := by
  obtain ⟨hp,_,hd⟩ := g.local_bounds hx
  have h1 : 1/2 ≤ density x := by unfold density; linarith [hx.1]
  have h2 : density x ≤ 2 := by unfold density; linarith [hx.2]
  have hs : (1/4:ℝ)^2 ≤ (g.hist x-density x)^2 := by
    rw [← neg_sq (g.hist x-density x)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  linarith [mul_le_mul_of_nonneg_right (show 2*(g.hist x+density x) ≤ 5 by linarith) hp]

theorem many_loss (g : Occupied n k) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    {ρ : ℝ} (hm : Blocks.Many X A ρ) (hA : 1 ≤ A)
    (h : ∀ a b, Blocks.Isolated X A a b → ∀ x ∈ Ioc a b, g.hist x < 1/4)
    (z : ℝ) : ρ/100 ≤ (g.fit z).kl := by
  classical
  obtain ⟨m,s,I,hs,hd,hi⟩ := hm
  choose! L R he hsub using hi
  have sub (i) (his : i ∈ s) : Ioc (L i) (R i) ⊆ Ioc (0:ℝ) 1 := by
    obtain ⟨_,_,⟨p,hp⟩,⟨q,hq⟩,_⟩ := he i his
    rw [← hp,← hq]
    exact Ioc_subset_Ioc (hx p).1.le (hx q).2.le
  have dis (i) (his : i ∈ s) (j) (hjs : j ∈ s) (x) (hi : x ∈ Ioc (L i) (R i))
      (hj : x ∈ Ioc (L j) (R j)) : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (hsub i his hi) (hsub j hjs hj)
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.pos
  have one (i) (his : i ∈ s) : 1/100 ≤ D g (L i) (R i) := by
    have hgap := he i his
    have hdev : IntegrableOn g.dev (Ioc (L i) (R i)) volume :=
      IntegrableOn.mono_set g.dev_int (sub i his)
    have hb := setIntegral_mono_on (integrableOn_const (C:=(1/100:ℝ))) hdev
      measurableSet_Ioc (fun x hxi => dev_low g (sub i his hxi) (h _ _ hgap _ hxi))
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hgap.1.le,smul_eq_mul] at hb
    unfold D
    linarith [(div_le_iff₀ hn).mp hgap.2.1,mul_le_mul_of_nonneg_left hb hn.le]
  have hh := (Finset.sum_le_sum one).trans (sum_D g s L R sub dis z)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hn
  linarith

theorem valid_exchange [NeZero n] (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    {ρ M : ℝ} (hM : 0 < M) (hm : Blocks.Many X A ρ)
    (hA : 1 ≤ A) (hB : 2*(2*cap (2*M)) < A/8-1) (hv : Valid (mle n k X) X) (z : ℝ) :
    M * (((k+1:ℕ):ℝ)-8) ≤ n*((bins hv).fit z).kl ∨ ρ/100 ≤ ((bins hv).fit z).kl := by
  by_cases hh : M * (((k+1:ℕ):ℝ)-8) ≤ n*((bins hv).fit z).kl
  · exact Or.inl hh
  right
  have hd := weight_bound hv (show 0 < 2*M by positivity) z
  push_cast at hh
  have hu : 2*(∑ j, weight X (2*M) (left (mle n k X) X j) (right (mle n k X) X j)) <
      (k:ℝ)-7 := by
    apply lt_of_mul_lt_mul_left _ hM.le
    linarith
  exact many_loss _ hx hm hA (fun _ _ h =>
    gap_low hx hi h hA hB (by unfold cap; positivity) (budget X (2*M)) hv hu) z

open GeneralPilot

theorem exchange : Blocks.Exchange := by
  intro M hM
  let A := 8*(2*(2*cap (2*M))+2)
  have hc : 0 ≤ cap (2*M) := by unfold cap; positivity
  have hA : 1 ≤ A := by unfold A; linarith
  have hB : 2*(2*cap (2*M)) < A/8-1 := by unfold A; linarith
  refine ⟨A,by linarith,fun ρ hr => ⟨ρ/100,by positivity,?_⟩⟩
  filter_upwards with m
  intro n X hx hi hm
  let j := (best (reduced n) n X).val
  change M * ((entry (reduced n) j X).k - (8:ℝ)) ≤ n * loss (entry (reduced n) j) X ∨
    ρ/100 ≤ loss (entry (reduced n) j) X
  unfold loss entry
  by_cases hv : Valid (mle n j X) X
  · rw [dite_eq_left hv]
    exact valid_exchange hx hi hM hm hA hB hv _
  rw [dite_eq_right hv]
  left
  exact le_trans (by norm_num; linarith : M * ((1:ℕ) - (8:ℝ)) ≤ 0)
    (mul_nonneg (Nat.cast_nonneg n) ((oneBin n).kl_pos _))

end Trade

/-- With iid observations from the linear law at width 1/n, the clipped
pilot with RMG divided by log n attains the same-sample KL count oracle. -/
theorem reduced_pilot_attains :
    Tendsto (fun m : ℕ => risk (reduced (m+1)) (m+1) /
      hindsight (fun _ => 0) (m+1)) atTop (𝓝 1) :=
  reduced_attains (Blocks.countGap_of_exchange Trade.exchange)

end OracleCount.HistogramAIC.LikelihoodPilot.Search
