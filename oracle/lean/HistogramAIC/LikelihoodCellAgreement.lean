module
public import HistogramAIC.LikelihoodCellExtension
import Mathlib.Tactic

/-! Agreement of the fixed-label motion with the short selector.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule

variable {n m : ℕ} {X : Sample n} {g : Rule} {L R l r : ℝ} {f : ℝ → ℝ} {z : Index n}

theorem tent_eq {a b x : ℝ} (hab : a < b) (hw : 1/(n:ℝ) ≤ b-a) :
    tent n a b x = taper a b x := by
  rw [tent,taper,max_eq_right hw]
  split
  · rename_i h
    rw [min_eq_left (by linarith),smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)),mul_one]
  rename_i h
  rw [min_eq_right (by linarith)]
  rcases le_total 0 (2*b-a-x) with hp|hp
  · rw [max_eq_right hp]
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith : 2*(2*b-a-x) ≤ 0) (sub_nonneg.mpr hab.le)),mul_zero,mul_zero]

theorem eligible_map (g : Rule) (hm : StrictMono f) (hs : Stable X l r f)
    (hl : l ≤ L) (hr : R ≤ r) (ha : f L = L) (hb : f R = R) (u : Index n) :
    g.eligible (f ∘ X) L R u ↔ g.eligible X L R u := by
  have a : L < f (X u.1) ↔ L < X u.1 := by simpa only [ha] using hm.lt_iff_lt (a:=L) (b:=X u.1)
  have b : f (X u.2) < R ↔ X u.2 < R := by simpa only [hb] using hm.lt_iff_lt (a:=X u.2) (b:=R)
  simp only [eligible,Function.comp_apply,a,b,hm.lt_iff_lt,count_eq hm]
  refine and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun hxy => ?_
  exact and_congr_left' (hs _ _ (hl.trans hx.le) hxy (hy.le.trans hr)
    (.inr (.inr ⟨_,rfl⟩)) (.inr (.inr ⟨_,rfl⟩)))

theorem rank_map (hm : StrictMono f) (X : Sample n) (u : Index n) :
    rankAt (f ∘ X) u = rankAt X u := by
  simp only [rankAt,Function.comp_apply,count_eq hm]

theorem pulse_map (hm : StrictMono f) (hs : Stable X l r f)
    (hl : l ≤ L) (hr : R ≤ r) (ha : f L = L) (hb : f R = R)
    (g : Rule) (u : Index n) (s : State n) :
    g.pulse (f ∘ X) L R u s = g.pulse X L R u s := by
  have mem (i : Fin n) : (f ∘ X) i ∈ Icc L R ↔ X i ∈ Icc L R := by
    simpa only [Function.comp_apply,ha,hb] using
      (show f (X i) ∈ Icc (f L) (f R) ↔ X i ∈ Icc L R by
        simp only [mem_Icc,hm.le_iff_le])
  simp only [pulse,strength,value,rank_map hm,mem]
  iterate 9 congr 1
  apply Finset.prod_congr rfl
  intro v _
  by_cases h : v ≠ u ∧ g.eligible X L R v
  · rw [ite_eq_left ⟨h.1,(g.eligible_map hm hs hl hr ha hb v).mpr h.2⟩,ite_eq_left h]
  rw [ite_eq_right (fun a => h ⟨a.1,(g.eligible_map hm hs hl hr ha hb v).mp a.2⟩),ite_eq_right h]

variable [NeZero n]

theorem logs (hl : 0 ≤ L) (h : g.eligible X L R z) :
    value X z X = score X z ∧
    logMass z X-log (rankAt X z) = rate X (X z.1) (X z.2) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have e : Bin X (X z.1) (X z.2) := ⟨h.2.2.2.1,z.2,h.2.2.1,le_rfl⟩
  have hf := mass_floor hn (hl.trans h.1.le) e.1
  have hm : 0 < Rate.mass n (X z.1) (X z.2) := by linarith
  have hc : 0 < (binCount X (X z.1) (X z.2):ℝ) := by exact_mod_cast e.count
  simp only [value,score,Rate.excess,Rate.dev,rankAt,logMass,max_eq_right hf,rate,
    Real.log_div hc.ne' hm.ne',Real.log_div hm.ne' hc.ne',and_self]


open scoped Classical in
theorem strength_eq (hl : 0 ≤ L) (h : g.eligible X L R z) :
    g.strength X L R z X = g.amplitude X L R z := by
  unfold strength amplitude
  rw [(logs hl h).1]
  suffices he : (∏ u, if u ≠ z ∧ g.eligible X L R u then
      smoothTransition ((score X z-value X u X-n*g.δ)/(n*g.δ)) else 1) =
      ∏ u, g.separation X L R z u by rw [he]; rfl
  apply Finset.prod_congr rfl
  intro u _
  unfold separation
  split
  next hu => rw [(logs hl hu.2).1]
  rfl

theorem pulse_self (hl : 0 ≤ L) (h : g.eligible X L R z) (x : ℝ) :
    g.pulse X L R z (X,x) = profileAt X g.δ L R
      ⟨X z.1,X z.2,g.amplitude X L R z⟩ x := by
  simp only [pulse,profileAt,strength_eq hl h,(logs hl h).2,tent_eq h.2.2.1 h.2.2.2.1]

omit [NeZero n] in
theorem loser (hc : binCount X L R ≤ g.limit) (h : g.eligible X L R z)
    (hw : ¬g.wins X L R z) : g.amplitude X L R z = 0 := by
  have hn : ¬∀ u, u ≠ z → g.eligible X L R u → score X u < score X z :=
    fun hh => hw ⟨hc,h,hh⟩
  push Not at hn
  obtain ⟨u,hu,he,hs⟩ := hn
  have hd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) g.pos.le
  have hz : (∏ v, g.separation X L R z v) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    rw [separation,ite_eq_left ⟨hu,he⟩]
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd)
  simp [amplitude,hz]

open scoped Classical in
theorem sum_pick (g : Rule) (X : Sample n) (hl : 0 ≤ L) (R x : ℝ) :
    (∑ z : Index n, if binCount X L R ≤ g.limit ∧ g.eligible X L R z
      then g.pulse X L R z (X,x) else 0) =
      profileAt X g.δ L R (g.pick X L R) x := by
  have off (z : Index n) (hw : ¬g.wins X L R z) :
      (if binCount X L R ≤ g.limit ∧ g.eligible X L R z
      then g.pulse X L R z (X,x) else 0) = 0 := by
    split
    next h => rw [pulse_self hl h.2]; simp [profileAt,loser h.1 h.2 hw]
    rfl
  by_cases hw : ∃ z, g.wins X L R z
  · obtain ⟨z,hz⟩ := hw
    rw [Finset.sum_eq_single z,ite_eq_left ⟨hz.1,hz.2.1⟩,hz.pick_eq,pulse_self hl hz.2.1]
    · exact fun u _ hu => off u fun h => hu (h.unique hz)
    simp
  rw [Finset.sum_eq_zero (fun z _ => off z fun h => hw ⟨z,h⟩),pick,dite_eq_right hw]
  simp [profileAt]


variable {A B : Fin m → ℝ}

theorem Layout.sep (h : Layout A B l r) (i j : Fin m) (hne : i ≠ j) :
    Disjoint (Ioo (A i) (B i)) (Ioo (A j) (B j)) := by
  rw [Set.disjoint_left]
  rintro x ⟨ha,hb⟩ ⟨hc,hd⟩
  rcases h.ordered i j hne with e|e <;> linarith

abbrev path (g : Rule) (X : Sample n) (A B : Fin m → ℝ) (l r : ℝ) :=
  (g.transport X A B l r).motion X

theorem total_eq (g : Rule) (X : Sample n) (h : Layout A B l r) (hl : 0 ≤ l) (t x : ℝ) :
    let φ := g.path X A B l r
    g.total X A B l r (φ t ∘ X,φ t x) = g.field X l r A B φ t x := by
  let φ := g.path X A B l r
  have hm : StrictMono (φ t) := (g.transport X A B l r).mono X t
  have hs := g.motion_stable X A B l r h t
  obtain ⟨he,hf,ends⟩ := Layout.ends g X A B l r h t
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨ha,hb⟩ := ends i
  apply congrArg₂ (· * ·) (g.guard_eq X _ _ l r he hf ha hb hm)
  refine Eq.trans ?_ (g.sum_pick (φ t ∘ X) (hl.trans (h.inside i).1) (B i) (φ t x))
  apply Finset.sum_congr rfl
  intro u _
  obtain ⟨a,b⟩ := h.inside i
  have hc := count_eq hm X (A i) (B i)
  change φ t (A i) = A i at ha
  change φ t (B i) = B i at hb
  rw [ha,hb] at hc
  have eq := g.eligible_map hm hs a b ha hb u
  split
  next hu =>
    rw [ite_eq_left ⟨hc.trans_le hu.1,eq.mpr hu.2⟩,pulse_map hm hs a b ha hb]
  next hu => rw [ite_eq_right fun k => hu ⟨hc.symm.trans_le k.1,eq.mp k.2⟩]

theorem path_deriv (g : Rule) (X : Sample n) (h : Layout A B l r)
    (hl : 0 ≤ l) (hr : r ≤ 1) (t x : ℝ) :
    let φ := g.path X A B l r
    HasDerivAt (fun s => φ s x) (g.field X l r A B φ t x) t := by
  let D := g.transport X A B l r
  let φ := g.path X A B l r
  have hd := D.deriv X x t
  rw [← D.sample_eq X t] at hd
  have bound : |g.field X l r A B φ t x| ≤ radius g.cap / n :=
    cells_le (c:=g.candidates X A B φ) (φ:=φ) (t:=t) g.pos g.large h.sep
      (fun i => g.valid _ (hl.trans (h.inside i).1) ((h.inside i).2.trans hr)) x
  change HasDerivAt _ (max (-(radius g.cap/n)) (min (radius g.cap/n)
    (g.total X A B l r (φ t ∘ X,φ t x)))) t at hd
  rw [g.total_eq X h hl t x,min_eq_right (abs_le.mp bound).2,
    max_eq_right (abs_le.mp bound).1] at hd
  exact hd


variable {τ J t : ℝ} {i : Fin m}

theorem path_speed (g : Rule) (K : ℕ) (h : Layout A B l r)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hj : 0 ≤ J) (ht : 0 < τ) (hu : τ ≤ 1)
    (count : ∀ x y, l ≤ x → y ≤ r → Bin X x y → (binCount X x y:ℝ) ≤ 3*n*(y-x)+6*J) :
    let φ := g.path X A B l r
    Speed X K l r τ (charge J (radius g.cap)) 0 φ (g.field X l r A B φ) := by
  let D := g.transport X A B l r
  exact (g.speed (φ:=D.motion X) K hl hr hlr hj ht hu h.inside h.sep count (D.zero X)
    (fun u _ => D.mono X u) (fun u _ x _ => g.path_deriv X h hl hr u x)).1

theorem Initial.path_error (hi : g.Initial X (A i) (B i) z)
    (h : Layout A B l r) (hd : n*g.δ ≤ 1) (small : 4*(2*g.cap+1)*(τ*radius g.cap) ≤ n*g.δ)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : t ∈ Icc (-τ) τ) :
    let φ := g.path X A B l r
    |Variation.slope X φ (g.field X l r A B φ) (X z.1) (X z.2) t - binGap X (X z.1) (X z.2)| ≤
      3*g.cap^2*(1+log (2*g.cap))/n + 6*g.cap^2/n + 16*g.cap^2*log (2*g.cap)*τ := by
  let D := g.transport X A B l r
  exact hi.error (φ:=D.motion X) hd small hl hr h.inside h.sep ht (D.zero X)
    (fun u _ => D.mono X u) (fun u _ x _ => g.path_deriv X h hl hr u x)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule
