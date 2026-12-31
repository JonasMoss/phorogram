module
public import HistogramAIC.LikelihoodActivation
import Mathlib.Tactic

/-! Uniform spatial increments of the short cell motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Pulse
variable {n m : ℕ} {X : Sample n} {x y a b J H P δ l r t : ℝ}

def shape (x : ℝ) := max 0 (min x (2-x)) * smoothTransition (2*(2-x))

theorem shape_lip : ∃ C : ℝ, 1 ≤ C ∧ ∀ x y, |shape x - shape y| ≤ C*|x-y| := by
  have hi : LocallyLipschitz (fun x : ℝ => x) := (contDiff_id (𝕜:=ℝ) (n:=1)).locallyLipschitz
  have hr := (Rule.Lip.const 2).sub hi
  have h : LocallyLipschitz shape := Rule.Lip.mul ((Rule.Lip.const 0).max (hi.min hr))
    (Rule.Lip.switch (Rule.Lip.mul (Rule.Lip.const 2) hr))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=2)) h.locallyLipschitzOn
  let c := fun x : ℝ => max 0 (min x 2)
  have mem (x) : c x ∈ Icc (0:ℝ) 2 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  have eq (x) : shape (c x) = shape x := by
    by_cases hx : x ≤ 0
    · have e : c x = 0 := max_eq_left ((min_le_left _ _).trans hx)
      rw [e,shape,shape,max_eq_left ((min_le_left x _).trans hx)]
      norm_num
    by_cases hu : 2 ≤ x
    · have e : c x = 2 := by simp [c,hu]
      rw [e,shape,shape,max_eq_left ((min_le_right x _).trans (by linarith : 2-x ≤ 0))]
      norm_num
    simp [c,min_eq_left (le_of_not_ge hu),max_eq_right (le_of_not_ge hx)]
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro x y
  have u := hK.dist_le_mul _ (mem x) _ (mem y)
  rw [Real.dist_eq,Real.dist_eq,eq,eq] at u
  refine u.trans (mul_le_mul (le_max_right _ _) ?_ (abs_nonneg _) (by positivity))
  unfold c
  exact abs_le.mpr (by constructor <;> grind [abs_le])

theorem rescale (hab : a < b) (hw : 1/(n:ℝ) ≤ b-a) (x : ℝ) :
    taper a b x = (b-a)*shape ((x-a)/(b-a)) := by
  have hd := sub_pos.mpr hab
  rw [← Rule.tent_eq hab hw,Rule.tent,max_eq_right hw,shape]
  rw [show 2-(x-a)/(b-a) = (2*b-a-x)/(b-a) by field_simp; ring,
    min_div_div_right (show 0 ≤ b-a from hd.le)]
  rw [show max 0 (min (x-a) (2*b-a-x)/(b-a)) = max 0 (min (x-a) (2*b-a-x))/(b-a) by
    rw [← max_div_div_right hd.le,zero_div]]
  rw [mul_div_assoc]
  field_simp


def RegularTaper (C : ℝ) := 1 ≤ C ∧
  ∀ {n : ℕ} {a b : ℝ}, a < b → 1/(n:ℝ) ≤ b-a → ∀ x y,
    |taper a b x - taper a b y| ≤ C*|x-y|

theorem regular : ∃ C, RegularTaper C := by
  obtain ⟨C,hc,h⟩ := shape_lip
  refine ⟨C,hc,?_⟩
  intro n a b hab hw x y
  have hd := sub_pos.mpr hab
  rw [rescale hab hw,rescale hab hw,← mul_sub,abs_mul,abs_of_pos hd]
  apply (mul_le_mul_of_nonneg_left (h _ _) hd.le).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hd]
  exact le_of_eq (by field_simp)

theorem energy {k y B : ℝ} (hk : 0 < k) (hy : 0 < y) (hb : 2 ≤ B)
    (hl : |log (y/k)| ≤ B) (hj : 0 ≤ J) (hd : Rate.dev k y ≤ J) :
    log (y/k)^2*y ≤ 32*B^2*J := by
  have hp : 0 < y/k := by positivity
  rw [Rate.dev,show k/y = (y/k)⁻¹ by rw [inv_div],log_inv] at hd
  by_cases he : y ≤ 4*k
  · have h := mul_le_mul_of_nonneg_right (log_sq_le hp hb (abs_le.mp hl).1) hk.le
    have hu : log (y/k)^2*k ≤ 8*B*J := by
      apply h.trans
      rw [mul_assoc,show (y/k-1-log (y/k))*k = y-k-log (y/k)*k by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (log (y/k))),
      mul_le_mul_of_nonneg_right (by nlinarith : B ≤ B^2) hj]
  have hlog : log (y/k) ≤ y/k/2 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < y/k/2)
    rw [log_div hp.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu := mul_le_mul_of_nonneg_right hlog hk.le
  rw [show y/k/2*k = y/2 by field_simp] at hu
  have hy' : y ≤ 32*J := by linarith
  have hx := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hx
  exact (mul_le_mul hx hy' hy.le (sq_nonneg _)).trans_eq (by ring)


variable {B C : ℝ}

theorem rate_energy (e : Bin X a b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hk : (binCount X a b:ℝ) ≤ P) (hw : (n:ℝ)*(b-a) ≤ P)
    (hB : 2 ≤ B) (hP : log (2*P) ≤ B) (hj : 0 ≤ J) (he : excess X a b ≤ J) :
    |rate X a b|^2*n*(b-a) ≤ 64*B^2*J := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hp : 0 < Rate.mass n a b := by linarith [Rule.mass_floor hn ha e.width]
  have hc : 0 < (binCount X a b:ℝ) := by exact_mod_cast e.count
  have h := energy hc hp hB ((rate_bound e ha hb hk hw).trans hP) hj he
  have hl : n*(b-a) ≤ 2*Rate.mass n a b := by
    have hd : b-a ≤ 2*(OracleCount.cdf b-OracleCount.cdf a) := by
      unfold OracleCount.cdf
      nlinarith [e.lt]
    unfold Rate.mass
    linarith [mul_le_mul_of_nonneg_left hd hn.le]
  rw [sq_abs,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans (by unfold rate; linarith)

private theorem switch_le (x : ℝ) : |smoothTransition x| ≤ 1 := by
  rw [abs_of_nonneg (smoothTransition.nonneg x)]
  exact smoothTransition.le_one x

theorem profile {c : Candidate} (hc : RegularTaper C)
    (hB : 2 ≤ B) (hP : log (2*P) ≤ B) (hj : 0 ≤ J)
    (hv : ValidCandidate X P c) (he : c.amp ≠ 0 → excess X c.left c.right ≤ J)
    (δ l r x y : ℝ) :
    let D := |profileAt X δ l r c x - profileAt X δ l r c y|
    D ≤ C*B*|x-y| ∧ D^2*n ≤ 128*C*B^2*J*|x-y| := by
  have h0 : 0 < C := by linarith [hc.1]
  have h1 : 0 < B := by linarith
  by_cases h : c.amp = 0
  · simp only [profileAt,h,zero_mul,sub_zero,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow]
    constructor <;> positivity
  obtain ⟨hu,hl,hr,e,hk,hw⟩ := hv h
  let U := |rate X c.left c.right|
  let V := |taper c.left c.right x - taper c.left c.right y|
  have hu' : 0 ≤ U := abs_nonneg _
  have hv' : 0 ≤ V := abs_nonneg _
  have hv₁ : V ≤ C*|x-y| := hc.2 e.lt e.width x y
  have hv₂ : V ≤ 2*(c.right-c.left) := (abs_sub _ _).trans
    (by linarith [taper_le e.lt x,taper_le e.lt y])
  have hu₁ : U ≤ B := (rate_bound e hl hr hk hw).trans hP
  have hu₂ : U^2*n*(c.right-c.left) ≤ 64*B^2*J :=
    rate_energy e hl hr hk hw hB hP hj (he h)
  have hd : |profileAt X δ l r c x - profileAt X δ l r c y| ≤ U*V := by
    simp only [profileAt,← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_right _ hv'
    apply mul_le_of_le_one_left hu'
    exact (mul_le_of_le_one_right (by positivity) (switch_le _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (switch_le _)).trans hu)
  refine ⟨hd.trans ((mul_le_mul hu₁ hv₁ hv' h1.le).trans_eq (by ring)),?_⟩
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 2)
    (Nat.cast_nonneg (α:=ℝ) n)).trans
  calc
    _ = U^2*n*(V*V) := by ring
    _ ≤ U^2*n*(2*(c.right-c.left)*(C*|x-y|)) := by gcongr; linarith [e.lt]
    _ = U^2*n*(c.right-c.left)*(2*C*|x-y|) := by ring
    _ ≤ 64*B^2*J*(2*C*|x-y|) := by gcongr
    _ = _ := by ring


variable {L R : Fin m → ℝ} {c : Fin m → ℝ → Candidate} {φ : Map}

theorem aggregate (hd : 0 < δ)
    (sep : ∀ i j, i ≠ j → Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    {U : ℝ} (hu : 0 ≤ U)
    (bound : ∀ i, |profileAt (φ t ∘ X) δ (L i) (R i) (c i t) (φ t x) -
      profileAt (φ t ∘ X) δ (L i) (R i) (c i t) (φ t y)| ≤ U) :
    |cells X l r δ L R c φ t x - cells X l r δ L R c φ t y| ≤ 2*U := by
  let hit := fun (z : ℝ) (i : Fin m) => if φ t z ∈ Ioo (L i) (R i) then U else 0
  have total (z : ℝ) : ∑ i, hit z i ≤ U := by
    by_cases h : ∃ i, φ t z ∈ Ioo (L i) (R i)
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i]
      · exact le_of_eq (ite_eq_left hi)
      · intro j _ hj
        exact ite_eq_right (Set.disjoint_left.mp (sep i j hj.symm) hi)
      simp
    push Not at h
    simpa only [hit,ite_eq_right (h _),Finset.sum_const_zero] using hu
  have off (z : ℝ) (i) (h : φ t z ∉ Ioo (L i) (R i)) :
      profileAt (φ t ∘ X) δ (L i) (R i) (c i t) (φ t z) = 0 := by
    by_contra hn
    obtain ⟨a,b⟩ := interior hd hn
    have : 0 ≤ 1/(n:ℝ) := by positivity
    exact h ⟨by linarith,by linarith⟩
  unfold cells short
  rw [← Finset.sum_sub_distrib,two_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (add_le_add (total x) (total y))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (gate_le ..)).trans
  unfold hit
  by_cases hx : φ t x ∈ Ioo (L i) (R i)
  · rw [ite_eq_left hx]
    split <;> linarith [bound i]
  rw [ite_eq_right hx]
  split
  · simpa using bound i
  rename_i hy
  simp [off x i hx,off y i hy]

theorem increment [NeZero n] (hd : 0 < δ) (hc : RegularTaper C)
    (hB : 2 ≤ B) (hP : log (2*P) ≤ B) (hj : 0 ≤ J)
    (sep : ∀ i j, i ≠ j → Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    (hv : ∀ i, ValidCandidate (φ t ∘ X) P (c i t))
    (he : ∀ i, (c i t).amp ≠ 0 → excess (φ t ∘ X) (c i t).left (c i t).right ≤ J)
    (l r x y : ℝ) :
    let D := |cells X l r δ L R c φ t x - cells X l r δ L R c φ t y|
    D ≤ 2*(C*B*|φ t x-φ t y|) ∧ D^2*n ≤ 512*C*B^2*J*|φ t x-φ t y| := by
  have h0 : 0 < C := by linarith [hc.1]
  have h1 : 0 < B := by linarith
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h (i) := profile hc hB hP hj (hv i) (he i) δ (L i) (R i) (φ t x) (φ t y)
  refine ⟨aggregate hd sep (by positivity) (fun i => (h i).1),?_⟩
  let A := 128*C*B^2*J*|φ t x-φ t y|
  have ha : 0 ≤ A := by unfold A; positivity
  have hz := aggregate (l:=l) (r:=r) (x:=x) (y:=y) (c:=c) (X:=X) (φ:=φ) (t:=t)
    hd sep (sqrt_nonneg (A/n)) (fun i =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ hn).mpr (h i).2))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [mul_pow,sq_sqrt (div_nonneg ha hn.le)] at hh
  apply (mul_le_mul_of_nonneg_right hh hn.le).trans
  unfold A
  exact le_of_eq (by field_simp; ring)


variable [NeZero n] {g : Rule}

theorem move (w : Window X l r J) (lay : Rule.Layout L R l r)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (x : ℝ) :
    |g.path X L R l r t x - x| ≤ duration n*radius g.cap/n := by
  let φ := g.path X L R l r
  let I := Icc (-(duration n)) (duration n)
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [ht.1,ht.2]
  have df (s) (_ : s ∈ I) :=
    (g.path_deriv X lay w.left w.right s x).hasDerivWithinAt (s:=I)
  have bd (s) (_ : s ∈ I) : ‖g.field X l r L R φ s x‖ ≤ radius g.cap/n := by
    rw [Real.norm_eq_abs]
    exact cells_le (c:=g.candidates X L R φ) g.pos g.large lay.sep
      (fun i => g.valid _ (w.left.trans (lay.inside i).1) ((lay.inside i).2.trans w.right)) x
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df bd (convex_Icc _ _) h0 ht
  have hz : φ 0 x = x := (g.transport X L R l r).zero X x
  change ‖φ t x - φ 0 x‖ ≤ _ at hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,hz] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht)
    (div_nonneg (radius_nonneg g.large) (Nat.cast_nonneg _)))).trans_eq (by ring)

theorem score (w : Window X l r J) (lay : Rule.Layout L R l r) (bud : Budget g n)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (i : Fin m) :
    let φ := g.path X L R l r
    let a := g.candidates X L R φ i t
    a.amp ≠ 0 → excess (φ t ∘ X) a.left a.right ≤ J+1 := by
  let φ := g.path X L R l r
  have hm : StrictMono (φ t) := (g.transport X L R l r).mono X t
  have hs := g.motion_stable X L R l r lay t
  obtain ⟨ha,hb⟩ := (Rule.Layout.ends g X L R l r lay t).2.2 i
  obtain ⟨hl,hr⟩ := lay.inside i
  have test (z : Fin n × Fin n) (hz : g.eligible (φ t ∘ X) (L i) (R i) z) :
      Rule.score (φ t ∘ X) z ≤ J+1 := by
    have h := (g.eligible_map hm hs hl hr ha hb z).mp hz
    have hv := Rule.score_change h (w.left.trans hl) (hr.trans w.right) hm ha hb
      hz.2.2.2.1 (fun x _ => move (g:=g) w lay ht x)
    have hu : Rule.score X z ≤ J := w.scan _ _ (hl.trans h.1.le) (h.2.1.le.trans hr) h.2.2.2.1
    linarith [bud.2,bud.1,(abs_le.mp hv).2]
  change (g.pick (φ t ∘ X) (L i) (R i)).amp ≠ 0 → _
  simp only [Rule.candidates,Rule.pick]
  split
  · rename_i h
    intro _
    exact test h.choose h.choose_spec.2.1
  simp

theorem field (w : Window X l r J) (lay : Rule.Layout L R l r) (bud : Budget g n)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (hc : RegularTaper C)
    (hB : 2 ≤ B) (hP : log (2*g.cap) ≤ B) (x y : ℝ) :
    let φ := g.path X L R l r
    let v := g.field X l r L R φ
    let D := |v t x-v t y|
    D ≤ 2*(C*B*|φ t x-φ t y|) ∧ D^2*n ≤ 512*C*B^2*(J+1)*|φ t x-φ t y| :=
  increment (X:=X) (φ:=g.path X L R l r) (t:=t) (J:=J+1)
    (c:=g.candidates X L R (g.path X L R l r)) g.pos hc hB hP (by linarith [w.level]) lay.sep
    (fun i => g.valid _ (w.left.trans (lay.inside i).1) ((lay.inside i).2.trans w.right))
    (score w lay bud ht) l r x y


omit [NeZero n] in
theorem product {D V u w : ℝ} (hn : 0 < (n:ℝ)) (hw : 0 < w) (hu : u ≤ 2*w)
    (hc : 1 ≤ C) (hb : 2 ≤ B) (hj : 1 ≤ J) (hv : 0 ≤ V)
    (scan : D ≤ 19*J ∨ D^2 ≤ 49*J*n*u)
    (speed : V ≤ 2*(C*B*w)) (sq : V^2*n ≤ 512*C*B^2*(J+1)*w) :
    D*(V/w) ≤ 400*C*B*J := by
  have hC : 0 < C := by linarith
  have hB : 0 < B := by linarith
  have hJ : 0 < J := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hw]
  rcases scan with h|h
  · have h₁ := mul_le_mul h speed hv (by positivity)
    linarith [show 0 < C*B*J*w by positivity]
  have h₁ : D^2 ≤ 49*J*n*(2*w) := h.trans (by gcongr)
  have h₂ : V^2*n ≤ 512*C^2*B^2*(2*J)*w := by
    apply sq.trans
    gcongr
    · nlinarith
    · linarith
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ hn
  have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  linarith only [hh,show 0 < C^2*B^2*J^2*w^2*n by positivity]

theorem shift (w : Window X l r J) (lay : Rule.Layout L R l r) (bud : Budget g n)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (x : ℝ) :
    |g.path X L R l r t x - x| ≤ 1/(n:ℝ)/12 := by
  have h : 0 ≤ duration n*radius g.cap :=
    mul_nonneg (by linarith [ht.1,ht.2]) (radius_nonneg g.large)
  apply (move w lay ht x).trans
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [bud.1,bud.2,mul_le_mul_of_nonneg_right g.large h]

theorem leading (w : Window X l r J) (lay : Rule.Layout L R l r) (bud : Budget g n)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (hc : RegularTaper C)
    (hB : 2 ≤ B) (hP : log (2*g.cap) ≤ B) (hj : 1 ≤ J)
    (hx : l ≤ x) (hy : y ≤ r) (e : Bin X x y) :
    let φ := g.path X L R l r
    let v := g.field X l r L R φ
    |discrepancy X x y| *(|v t y-v t x|/(φ t y-φ t x)) ≤ 400*C*B*J := by
  let φ := g.path X L R l r
  have hm : StrictMono (φ t) := (g.transport X L R l r).mono X t
  have hw := sub_pos.mpr (hm e.lt)
  have hu : y-x ≤ 2*(φ t y-φ t x) := by
    have a : |φ t x-x| ≤ 1/(n:ℝ)/12 := shift w lay bud ht x
    have b : |φ t y-y| ≤ 1/(n:ℝ)/12 := shift w lay bud ht y
    linarith [e.width,(abs_le.mp a).2,(abs_le.mp b).1,show 0 ≤ 1/(n:ℝ) by positivity]
  obtain ⟨h₁,h₂⟩ := field w lay bud ht hc hB hP y x
  rw [abs_of_pos hw] at h₁ h₂
  exact product (n:=n) (by exact_mod_cast NeZero.pos n) hw hu hc.1 hB hj
    (abs_nonneg _) (w.discrepancy_cases hx hy e) h₁ h₂

end Pulse
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
