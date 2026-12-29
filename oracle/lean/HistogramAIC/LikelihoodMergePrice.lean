module
public import HistogramAIC.LikelihoodBisection
import Mathlib.Tactic

/-! Upper price by merging adjacent bins.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid Broad

namespace MergePrice
open Bisect

variable {n K H j m : ℕ} {X : Sample n} {l r u v s p C d : ℝ}

theorem tail (e : Bin X l u) (c : cap X K l u) (cut : obs X u)
    (opt : Priced X K p l r (m+1) (gain X l u+s)) : Priced X K p u r m s := by
  intro k t q
  have := opt _ _ (.cons e c cut q)
  push_cast at this
  linarith

theorem two (hk : H ≤ K) (hp : 3*C < p)
    (bound : ∀ {a b}, Bin X a b → cap X H a b → |gain X a b| ≤ C)
    (e : Bin X l u) (f : Bin X u r)
    (opt : ∀ _ : Bin X l r, cap X K l r → gain X l r + p ≤ gain X l u + gain X u r) :
    H ≤ binCount X l r := by
  by_contra! h
  have g : Bin X l r := by
    obtain ⟨i,hi⟩ := e.occ
    exact ⟨by linarith [e.width,f.lt],i,hi.1,hi.2.trans f.lt.le⟩
  have h₁ := (abs_le.mp (bound g h.le)).1
  rw [count_add X e.lt.le f.lt.le] at h
  have h₂ := (abs_le.mp (bound e (by unfold cap; omega))).2
  have h₃ := (abs_le.mp (bound f (by unfold cap; omega))).2
  have hc : cap X K l r := by unfold cap; rw [count_add X e.lt.le f.lt.le]; omega
  linarith [opt g hc]

theorem count (hk : H ≤ K) (hp : 3*C < p)
    (bound : ∀ {a b}, Bin X a b → cap X H a b → |gain X a b| ≤ C)
    (path : Seg X (cap X K) (gain X) l r m s) (opt : Priced X K p l r m s) :
    m*H ≤ 2*binCount X l r + H := by
  induction m using Nat.strong_induction_on generalizing l r s with
  | ind m ih =>
    cases path with
    | single e c => simp
    | @cons l u r k t e c cut q =>
      have ho := tail e c cut opt
      cases q with
      | single f b =>
        have hu := two hk hp bound e f (by
          intro g hc
          have := opt _ _ (.single g hc)
          norm_num at this
          linarith)
        omega
      | @cons _ v _ k t f b cut' q' =>
        have hh := two hk hp bound e f (by
          intro g hc
          have := opt _ _ (.cons g hc cut' q')
          push_cast at this
          linarith)
        have he := ih k (by omega) q' (tail f b cut' ho)
        rw [count_add X (e.lt.trans f.lt).le q'.lt.le]
        rw [Nat.add_mul,Nat.add_mul]
        omega



theorem upper {L R : Fin (j+1) → ℝ} (hg : Grid.Ok L R)
    (hk : H ≤ K) (hp : 3*C < p)
    (bound : ∀ {a b}, Bin X a b → cap X H a b → |gain X a b| ≤ C) :
    Menu.total ((menu X K L R).best p) * H ≤ 2*(n:ℝ) + ((j:ℝ)+1)*H := by
  let M := menu X K L R
  have one (i : Fin (j+1)) :
      (M.best p i).1 * H ≤ 2*(binCount X (L i) (R i):ℝ)+H := by
    have hu := (M.wins p i).1
    by_cases h : (choices X K (gain X) (L i) (R i)).Nonempty
    · have hm : M.best p i ∈ choices X K (gain X) (L i) (R i) := by
        simpa only [M,menu,ite_eq_left h] using hu
      obtain ⟨k,he,path⟩ := mem_choices.mp hm
      have opt : Priced X K p (L i) (R i) k (M.best p i).2 :=
        priced_menu (show M.best p i = ((k:ℝ),(M.best p i).2) by rw [← he])
      rw [he]
      exact_mod_cast count hk hp bound path opt
    have hz : M.best p i = (0,0) := by
      simpa only [M,menu,ite_eq_right h,Finset.mem_singleton] using hu
    rw [hz]
    simp
    positivity
  have mass : (∑ i, (binCount X (L i) (R i):ℝ)) ≤ n := by
    have he (i) : (binCount X (L i) (R i):ℝ) = (rank X (R i):ℝ)-rank X (L i) := by
      rw [show rank X (R i) = rank X (L i)+binCount X (L i) (R i)
        from count_add X (hg.lo i) (hg.ord i),Nat.cast_add,add_sub_cancel_left]
    simp_rw [he]
    rw [hg.tel (fun x => (rank X x:ℝ))]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (rank_le X 1))
  rw [Menu.total,Finset.sum_mul]
  apply (Finset.sum_le_sum (fun i _ => one i)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  linarith



theorem trim {b : ℕ} {A : Menu b} {S : Finset ℝ} {T B δ Q : ℝ}
    (br : A.Bracket S T B δ) (low : p ∈ S) (least : ∀ t ∈ S, p ≤ t)
    (hQ : p ≤ Q) (high : ∀ t, Q-δ ≤ t → Menu.total (A.best t) ≤ T) :
    A.Bracket (S.filter (· ≤ Q)) T B δ := by
  let U := S.filter (· ≤ Q)
  have h : p ∈ U := Finset.mem_filter.mpr ⟨low,hQ⟩
  refine ⟨⟨p,h,?_⟩,?_,?_,fun _ ht => br.cap _ (Finset.mem_filter.mp ht).1,br.nonneg,br.step⟩
  · obtain ⟨t,ht,ht'⟩ := br.left
    rcases (least t ht).eq_or_lt with e|e
    · rwa [e]
    exact ht'.trans (Finset.sum_le_sum fun i _ => A.monotone_count e i)
  · obtain ⟨r,hr,hr'⟩ := br.right
    by_cases he : r ≤ Q
    · exact ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩,hr'⟩
    have hu : U.Nonempty := ⟨p,h⟩
    let t := U.max' hu
    have ht : t ∈ U := U.max'_mem hu
    obtain ⟨htS,htQ⟩ := Finset.mem_filter.mp ht
    let V := S.filter (t < ·)
    have hv : V.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,htQ.trans_lt (lt_of_not_ge he)⟩⟩
    let z := V.min' hv
    have hz : z ∈ S ∧ t < z := Finset.mem_filter.mp (V.min'_mem hv)
    have hzQ : Q < z := lt_of_not_ge fun hz' =>
      hz.2.not_ge (U.le_max' z (Finset.mem_filter.mpr ⟨hz.1,hz'⟩))
    have hgap := br.spacing t htS z hz.1 hz.2
      (fun a ha ha' => V.min'_le a (Finset.mem_filter.mpr ⟨ha,ha'⟩))
    exact ⟨t,ht,high t (by linarith)⟩
  intro t ht r hr htr next
  obtain ⟨hs,hq⟩ := Finset.mem_filter.mp hr
  apply br.spacing t (Finset.mem_filter.mp ht).1 r hs htr
  intro a ha hta
  rcases le_total a Q with hu|hu
  · exact next a (Finset.mem_filter.mpr ⟨ha,hu⟩) hta
  exact hq.trans hu

theorem small_count (g : Pair.Geometry n j d)
    (hk : 2*Pair.trialCap n d ≤ K)
    (reg : Regular X) (scan : Scan X (2*Pair.trialCap n d) (scanLevel n))
    (hp : 3*Pair.cost n (2*Pair.trialCap n d) < p) :
    Menu.total ((menu X K (start (m:=j)) stop).best p) ≤ 1/d := by
  let H := 2*Pair.trialCap n d
  have hn : 0 < n := by linarith [g.sample]
  have hs := (scanLevel_pos hn).le
  have he := upper (X:=X) (equal_blocks j).1 hk hp
    (fun e c => scan.reward reg hs e c)
  have hd := g.pos
  have hl : 8*n*d ≤ (H:ℝ) := by unfold H; push_cast; linarith [g.cap_bounds.1]
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hj : 128*d*((j:ℝ)+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp g.wide
  apply le_of_mul_le_mul_right _ hh
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hd]
  change _ * (H:ℝ) ≤ 2*(n:ℝ) + ((j:ℝ)+1)*H at he
  linarith [mul_le_mul_of_nonneg_right he hd.le,mul_le_mul_of_nonneg_right hj hh.le]



variable {V W c M γ : ℝ}

def ceiling (n : ℕ) (V : ℝ) := 400000*V^3*Pair.center n
def mesh (n : ℕ) (V W M γ : ℝ) :=
  let p := Pair.bottom n (1/(2*M*scale n)) γ
  (Pair.priceGrid n p (Pair.topPrice n (Pair.trialCap n (Pair.cell n W)) p)).filter
    (· ≤ ceiling n V)

theorem range (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hs : Sizes n)
    (h : p ∈ mesh n V W M γ) : 600 ≤ W ∧ 8000000*p ≤ W^3 * Pair.center n := by
  have hu : p ≤ 400000*V^3*Pair.center n := (Finset.mem_filter.mp h).2
  have hx : 0 < Pair.center n := by unfold Pair.center; linarith [hs.logLarge]
  have hp : 0 < V := by linarith
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 20000*V) hW 3
  exact ⟨by linarith,by linarith [mul_le_mul_of_nonneg_right he hx.le,
    show 0 < V^3*Pair.center n by positivity]⟩

theorem low (hV : 1 ≤ V) (hM : 1 ≤ V*M) (hγ : γ ≤ 1)
    (hs : Sizes n) (hp : Pair.price n ≤ Pair.center n/2 + 1*Pair.center n) :
    Pair.bottom n (1/(2*M*scale n)) γ ≤ ceiling n V := by
  have hn : 1 < n := by exact_mod_cast hs.sample
  have hx : 0 < Pair.center n := by unfold Pair.center; linarith [hs.logLarge]
  have hv : 0 < V := by linarith
  have hm : 0 < M := pos_of_mul_pos_right (zero_lt_one.trans_le hM) hv.le
  have hsc : 0 < scale n := by unfold scale root factor; have := log_pos hs.sample; positivity
  have ht : 1/(2*M*scale n) ≤ Pair.cell n V := by
    unfold Pair.cell
    rw [div_le_div_iff₀ (by positivity) hsc]
    linarith [mul_le_mul_of_nonneg_right hM hsc.le]
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(2*M*scale n)) ht 3
  have he := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
  rw [Pair.cell_cube hn] at he
  unfold Pair.bottom Pair.slope ceiling
  have := mul_le_of_le_one_left (by positivity :
    0 ≤ (n:ℝ)*(1/(2*M*scale n))^2/96*(1/(2*M*scale n))) hγ
  linarith [le_mul_of_one_le_left hx.le (one_le_pow₀ hV (n:=3))]

theorem high (hV : 1 ≤ V) (hW : V ≤ W) (hs : Sizes n)
    (g : Pair.Geometry n (Pair.joins n) (Pair.cell n V)) (ready : Pair.Ready X W)
    (hp : ceiling n V - Pair.spacing n ≤ p) :
    Menu.total ((menu X (pathCap n W) (start (m:=Pair.joins n)) stop).best p) ≤
      1/Pair.cell n V := by
  have hn := g.sample
  have hv : 0 < V := by linarith
  have hx : 1 ≤ Pair.center n := by unfold Pair.center; linarith [hs.logLarge]
  have ht : Pair.spacing n ≤ 1 := by
    unfold Pair.spacing
    exact div_le_self zero_le_one (one_le_pow₀ hs.sample.le)
  have hc := (g.bin_costs (by linarith [hs.logLarge]) le_rfl g.pos.le).1
  rw [mul_assoc,Pair.cell_cube hn] at hc
  have hl : 1 ≤ V^3 * Pair.center n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV) hx
  have hsc : 0 < scale n := by unfold scale root factor; have := log_pos hs.sample; positivity
  have hk : 2*Pair.trialCap n (Pair.cell n V) ≤ pathCap n W := by
    unfold pathCap Pair.trialCap Pair.cell
    gcongr
  apply small_count g hk ready.2.regular (ready.2.scan _)
  unfold ceiling at hp
  linarith



open MeasureTheory

theorem bracket_event {a : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    (hV : 1 ≤ V) (hv : 1 ≤ V*c) (hW : 20000*V ≤ W)
    (ha : 0 < a) (hu : a ≤ 1/2) (haM : 1200*a ≤ 1/(6144*M^2))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγa : 4*γ*(2/a^2) ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ C/(log n)^4 ∧
      ∀ X ∉ F, Pair.Ready X W ∧
        let j := Pair.joins n
        let d := Pair.cell n W
        let K := Pair.trialCap n d
        let N := Pair.blockCap n j
        let p := Pair.bottom n (1/(2*M*scale n)) γ
        let B := Pair.winnerCap n K N j d p
        (∀ q ∈ mesh n V W M γ, 600 ≤ W ∧ 8000000*q ≤ W^3*Pair.center n) ∧
        ∀ T : ℝ, c*scale n ≤ T → T ≤ M*scale n →
          (menu X (2*K) (start (m:=j)) stop).Bracket (mesh n V W M γ) T B (Pair.spacing n) := by
  have hw : 4 ≤ W*c := by linarith [mul_le_mul_of_nonneg_right hW hc.le]
  obtain ⟨C,hC,he⟩ := Pair.bracket_event hc hcM (by linarith : 1 ≤ W) hw ha hu haM hγ hγ' hγa
  refine ⟨C,hC,?_⟩
  filter_upwards [he,sizes,Pair.geometry hV,Pair.price_small zero_lt_one] with n he hs g hp
  obtain ⟨F,hF,hprob,hgood⟩ := he
  refine ⟨F,hF,hprob,?_⟩
  intro X hX
  obtain ⟨ready,br⟩ := hgood X hX
  refine ⟨ready,?_⟩
  intro j d K N p B
  refine ⟨fun q hq => range hV hW hs hq,?_⟩
  intro T hT ht
  have hn := hs.pos
  have hm := hc.trans_le hcM
  have hv' : 0 < V := by linarith
  have hsc : 0 < scale n := by unfold scale root factor; have := log_pos hs.sample; positivity
  have hl : p ≤ ceiling n V := low hV
    (hv.trans (mul_le_mul_of_nonneg_left hcM hv'.le)) hγ' hs hp
  have h0 : 0 ≤ p := by unfold p Pair.bottom Pair.price Pair.slope; positivity
  have hP : p ≤ Pair.topPrice n K p := by
    have hcost : 0 ≤ Pair.cost n (2*K) := by
      have hj : 0 ≤ scanLevel n := by linarith [hs.level.1]
      unfold Pair.cost rewardBound spanBound Rate.err
      positivity
    unfold Pair.topPrice
    linarith
  have hd : 0 < Pair.spacing n := by unfold Pair.spacing; positivity
  apply trim (br T hT ht) _ (fun _ h => (prices_bounds hP hd h).1) hl
  · intro t h
    refine (high hV (by linarith) hs g ready h).trans (le_trans ?_ hT)
    rw [div_le_iff₀ g.pos]
    unfold Pair.cell
    rw [← mul_div_assoc,le_div_iff₀ hsc]
    linarith [mul_le_mul_of_nonneg_right hv hsc.le]
  exact Finset.mem_image.mpr ⟨0,by simp,by simp only [Nat.cast_zero,zero_mul,add_zero]; exact min_eq_right hP⟩

end MergePrice

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
