module

public import GridH1.SiteSupply
public import GridH1.WideScale

/-! Use the same walk for every eligible occupied bin. The deterministic
level cap costs a logarithm but permits arbitrary zeros outside the spot. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {f g : ℝ → ℝ} {A B a b lam hi : ℝ} {m : ℕ} {P : Bins} {t : ℕ → ℕ}

def wideEligible (g : ℝ → ℝ) (A B a : ℝ) (G l r : ℕ) : Prop :=
  A ≤ (l:ℝ)/G ∧ (r:ℝ)/G ≤ B ∧ NearSlope g a ((l:ℝ)/G) ((r:ℝ)/G)

set_option maxHeartbeats 600000 in
theorem slope_rewarded_selected {v : ℝ} (sel : ℕ → ℕ → Prop) (hf : Dens f g) {d : Walker} (hd : d.GoodAt lam hi v) {l r : ℕ}
    (hτ : Agrees f d.G d.τ l r) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ))
    {X : Fin d.n → ℝ} (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hc : Counted f d.G X)
    (s : GridSeq P d.G m t) (hp : GridFit f X d.G P)
    (hloc : ∀ u v, wideEligible g A B a d.G u v → l ≤ u ∧ v ≤ r) (hb : 4*b ≤ d.a) :
    let N := fun x y => wideEligible g A B a d.G x y ∧ sel x y
    (∑ i ∈ (fullIndices X d.G m t).filter (fun i => sel (t i) (t (i+1))),
      ((slopeSites X P g A B a d.G (t i) (t (i+1)) d.Q (4*b)).card:ℝ)) ≤
      rewarded d N X (times f X) m t true + (rewarded d N X (times f X) m t false:ℝ) +
        6*d.Q*m + 2*(d.Q*(d.n*lossOf f X P)) := by
  intro N
  let J := (fullIndices X d.G m t).filter fun i => sel (t i) (t (i+1))
  let F (i : ℕ) := slopeSites X P g A B a d.G (t i) (t (i+1)) d.Q (4*b)
  let U := J.biUnion F
  have mem {i j} (hj : j ∈ F i) : t i ≤ j ∧ j < t (i+1) :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
  have idx {i} (h : i ∈ J) : i < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have unique {i k j} (hi : i < m) (hk : k < m) (hj : j ∈ F i)
      (h1 : t k ≤ j) (h2 : j < t (k+1)) : i = k := by
    obtain ⟨h3,h4⟩ := mem hj
    rcases lt_trichotomy i k with h|h|h
    · have := s.le_of_le (show i+1 ≤ k from h) hk.le
      omega
    · exact h
    · have := s.le_of_le (show k+1 ≤ i from h) hi.le
      omega
  have dis : (J : Set ℕ).PairwiseDisjoint F := by
    intro i hi k hk hne
    exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne (unique (idx hi) (idx hk) h1 (mem h2).1 (mem h2).2)
  have ins (p : ℕ → Prop) (j : ℕ) (hj : j < d.G) (h : p j) (hh : |drift X P ((j:ℝ)/d.G)| ≤ d.a) :
      j ∈ activeAt p X P d.G d.a := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,h,hh⟩
  have hsub : U ⊆ activeAt (fun j => j ∈ U) X P d.G d.a := by
    intro j hj
    obtain ⟨i,hij,hf'⟩ := Finset.mem_biUnion.mp hj
    have ht := (s.le_of_le (idx hij) le_rfl).trans_eq s.last
    exact ins _ j ((mem hf').2.trans_le ht) hj ((Finset.mem_filter.mp (Finset.mem_filter.mp hf').1).2.trans hb)
  have hcnt : (∑ i ∈ (fullIndices X d.G m t).filter (fun i => sel (t i) (t (i+1))),
      ((slopeSites X P g A B a d.G (t i) (t (i+1)) d.Q (4*b)).card:ℝ)) = U.card := by
    unfold U
    rw [Finset.card_biUnion dis,Nat.cast_sum]
  rw [hcnt]
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (active_rewarded_spot_at (N := N) hf hd hτ hda hx hc s hp.1 ?_)
  intro k hk j hj h1 h2
  obtain ⟨i,hij,hf'⟩ := Finset.mem_biUnion.mp hj
  have := hd.qpos
  obtain rfl := unique (idx hij) hk hf' (by omega) (by omega)
  have hN : N (t i) (t (i+1)) := ⟨(Finset.mem_filter.mp hf').2.2.2,(Finset.mem_filter.mp hij).2⟩
  exact ⟨hN,hloc _ _ hN.1⟩

theorem slope_rewarded (hf : Dens f g) {d : Walker} (hd : d.Good lam hi) {l r : ℕ}
    (hτ : Agrees f d.G d.τ l r) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ))
    {X : Fin d.n → ℝ} (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hc : Counted f d.G X)
    (s : GridSeq P d.G m t) (hp : GridFit f X d.G P)
    (hloc : ∀ u v, wideEligible g A B a d.G u v → l ≤ u ∧ v ≤ r) (hb : 4*b ≤ d.a) :
    let N := wideEligible g A B a d.G
    slopeCount X P g A B a d.G m t d.Q (4*b) ≤
      rewarded d N X (times f X) m t true + (rewarded d N X (times f X) m t false:ℝ) +
        6*d.Q*m + 2*(d.Q*(d.n*lossOf f X P)) := by
  simpa only [slopeCount,and_true,Finset.filter_true] using
    slope_rewarded_selected (fun _ _ => True) hf (hd.atHeight 0) hτ hda hx hc s hp hloc hb

theorem level_cap (f g : ℝ → ℝ) (A B : ℝ) (n G m K : ℕ) (t : ℕ → ℕ) :
    ((∑ j ∈ pairsIn A B G m t, locLev f g (2^0) n G K (t j) (t (j+2)) : ℕ):ℝ) ≤ K*(m:ℝ) := by
  have h : (pairsIn A B G m t).card ≤ m :=
    (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans (by omega))
  have h' := Finset.sum_le_sum (s := pairsIn A B G m t) (fun j _ =>
    locLev_le f g (2^0) n G K (t j) (t (j+2)))
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at h'
  exact_mod_cast h'.trans (Nat.mul_le_mul_left K h)

set_option maxHeartbeats 900000 in
theorem wide_path {d : Walker} {X : Fin d.n → ℝ} {K l r : ℕ} {C Z u R c D : ℝ}
    (hf : Dens f g) (ha : a ≠ 0) (hd : d.Good lam hi)
    (w : WideScale d.n d.G d.Q u R a D b) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ))
    (hσ : d.σ = if 0 < a then 1 else -1) (hh : d.h = 2)
    (hτ : Agrees f d.G d.τ l r) (hl : 0 < l) (hl' : A ≤ (l:ℝ)/d.G) (hr : (r:ℝ)/d.G ≤ B)
    (hloc : ∀ x y, wideEligible g A B a d.G x y → l ≤ x ∧ y ≤ r)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hc : Counted f d.G X)
    (s : GridSeq P d.G m t) (hp : GridFit f X d.G P)
    (hs : SlopeSupply X f g d.G A B a c D) (hc0 : 0 < c)
    (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (ch : ∀ r' k, Segment f X d.G l r r' k →
        (∀ i < r', wideEligible g A B a d.G (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) → ∀ dir,
        (rewarded d (wideEligible g A B a d.G) X (times f X) r' k dir:ℝ) ≤ Z + C*d.Q*
          (r' + (∑ j ∈ Finset.range (r'-1), locLev f g 1 d.n d.G K (k j) (k (j+2)) : ℕ))) :
    c*(u^5/(32*R)) ≤ 2*(Z/d.Q) + 2*(d.n*lossOf f X P) + (24+2*C*(1+K))*m := by
  have hn := hd.clock.npos
  have hg := hd.clock.gpos
  have hsafe (i) (hi : i < m) (h : wideEligible g A B a d.G (t i) (t (i+1))) :=
    safe_of_slope hf hp hn hg hd.qpos ha hσ (hh.le.trans w.low) (s.mem i hi) h.2.2
  have pay := spot_paid hf.cont hn hg hC hZ (by positivity : 0 ≤ (K:ℝ)*m)
    hp s hl hl' hr hloc hsafe (level_cap f g A B d.n d.G m K t) ch
  have h1 := slope_rewarded hf hd hτ hda hx hc s hp hloc (w.height.trans_eq hda.symm)
  have h2 := hs P hp m t s b w.width w.mesh w.top d.Q
  have hm : (occupied X P:ℝ) ≤ m := by exact_mod_cast s.occupied_le X
  have h3 : (16*b*d.G/d.n + 2*d.Q)*occupied X P ≤ 18*(d.Q:ℝ)*m := by
    apply mul_le_mul _ hm (by positivity) (by positivity)
    have he := w.edge
    rw [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have h4 := mul_le_mul_of_nonneg_left w.gain hc0.le
  have hq : (0:ℝ) < d.Q := by exact_mod_cast hd.qpos
  apply le_of_mul_le_mul_left _ hq
  rw [mul_add,mul_add,← mul_assoc _ 2 (Z/_),mul_comm _ 2,mul_assoc,mul_div_cancel₀ _ hq.ne']
  dsimp only at h1
  have p1 := pay true
  have p2 := pay false
  simp only [Nat.cast_zero,zero_mul,zero_add] at p1 p2
  simp only [div_eq_mul_inv] at h4 h2 h3 ⊢
  linarith only [p1,p2,h1,h2,h3,h4]

end OracleCount.GridH1
