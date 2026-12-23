module

public import H1Counts.Main

/-! Local near optimality. The lower bound of `H1Counts` uses that a partition is nearly optimal
only for changes inside one interval [A,B]. The proofs are those of `H1Counts.Force`,
`H1Counts.Inject` and `H1Counts.Block` with this weaker hypothesis. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
open H1Counts (level)
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l t r x y m M T ε c H L q s lo hi a A B u v η β p d ρ γ V κ : ℝ}
  {P C : Bins} {O : Set ℝ}

/-- P is a partition of [0,1] that is optimal up to ε for changes inside [A,B]. -/
structure NearOn (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (A B ε : ℝ) : Prop where
  valid : FreePartition P
  split : ∀ {l x r : ℝ}, (l,r) ∈ P → A ≤ l → r ≤ B → l < x → x < r →
    binLossOf f X l r - binLossOf f X l x - binLossOf f X x r ≤ ε
  replace : ∀ {l r : ℝ} {C : Bins}, A ≤ l → l < r → r ≤ B → IsKnot P l → IsKnot P r →
    Patch (fun _ => True) l r C → lossOf f X (insideBins P l r) ≤ lossOf f X C + ε

private theorem chord_error (s : Spot f lo hi A B) (hf : Continuous f) (hT : 0 < T)
    (hA : A ≤ l) (hlt : l < t) (htr : t < r) (hB : r ≤ B)
    (hz : ∀ x ∈ Icc A B, |discr f X T x - c| ≤ H + |T*prim f x - T*prim f t|) :
    T^2*|fittedCDF X l r t - leftCDF X t - chordDev f l t r| ≤
      2*H + 2*hi*(T*((t-l)*(r-t)))/(r-l) := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have h1 := hz l ⟨hA, by linarith⟩
  have h2 := hz r ⟨by linarith, hB⟩
  have h3 := hz t ⟨by linarith, by linarith⟩
  rw [sub_self, abs_zero, add_zero] at h3
  have t1 := s.time hf hT.le hA hlt.le (by linarith)
  have t2 := s.time hf hT.le (by linarith) htr.le hB
  have p1 : 0 ≤ lo*(T*(t-l)) := by have := s.pos; positivity
  have p2 : 0 ≤ lo*(T*(r-t)) := by have := s.pos; positivity
  rw [abs_sub_comm (T*prim f l), abs_of_nonneg (p1.trans t1.1)] at h1
  rw [abs_of_nonneg (p2.trans t2.1)] at h2
  have he : T^2*(fittedCDF X l r t - leftCDF X t - chordDev f l t r) =
      ((r-t)*(discr f X T l - c) + (t-l)*(discr f X T r - c))/(r-l) - (discr f X T t - c) := by
    unfold fittedCDF chordDev sampleHeight discr
    rw [sampleMass_eq X (hlt.trans htr).le]
    field_simp
    ring
  rw [← abs_of_nonneg (sq_nonneg T), ← abs_mul, he]
  refine (abs_sub _ _).trans ?_
  have h4 : |((r-t)*(discr f X T l - c) + (t-l)*(discr f X T r - c))/(r-l)| ≤
      H + 2*hi*(T*((t-l)*(r-t)))/(r-l) := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right t1.2 H)) hb.le
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right t2.2 H)) ha.le
    have h7 : (H + 2*hi*(T*((t-l)*(r-t)))/(r-l))*(r-l) = H*(r-l) + 2*hi*(T*((t-l)*(r-t))) := by
      field_simp
    rw [h7]
    linarith
  linarith

theorem NearOn.force (h : NearOn f X P A B ε) (hD : Dens f g) (s : Spot f lo hi A B) (w : Wide a hi H L)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (htol : (n:ℝ)*ε ≤ 1)
    (hu : A ≤ u) (huv : u ≤ v) (hv : v ≤ B)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc u v, x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hq : T*prim f u ≤ q) (hq' : q+2*L ≤ T*prim f v)
    (hs : ∀ l r, A ≤ l → l < r → r ≤ B → T*prim f l ≤ q → q+2*L ≤ T*prim f r → NearSlope g a l r)
    (hz : ∀ x ∈ Icc A B, |discr f X T x - c| ≤ H + |T*prim f x - (q+L)|) :
    ∃ x ∈ Ioo A B, IsKnot P x ∧ T*prim f x ∈ Ioo q (q+2*L) := by
  have hL := w.one
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q+L) hD.cont huv ⟨by linarith, by linarith⟩
  have hxv : x < v := hx.2.lt_of_ne fun e => by rw [e] at hxt; linarith
  obtain ⟨⟨l,r⟩, he, hlx, hxr⟩ := h.valid.covers x
    ⟨s.left.trans (hu.trans hx.1), hxv.trans_le (hv.trans s.right)⟩
  obtain ⟨hAl, hrB⟩ := hin _ he x hx ⟨hlx, hxr⟩
  obtain ⟨-, hlr, -⟩ := h.valid.proper _ he
  simp only at hlx hxr hAl hrB hlr
  have kl : IsKnot P l := by
    intro e he' hlt
    rcases h.valid.sep _ he' _ he with h' | h' | h'
    · rw [h'] at hlt; exact (lt_irrefl _ hlt).elim
    · exact h'
    · exact (hlt.not_ge (hlr.le.trans h')).elim
  have kr : IsKnot P r := by
    intro e he' hlt
    rcases h.valid.sep _ he' _ he with h' | h' | h'
    · rw [h']
    · exact h'.trans hlr.le
    · exact (hlt.not_ge h').elim
  have hm {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hmA := hm hu
  have hmB := hm hv
  by_contra hex
  have hno (z : ℝ) (hz : z ∈ Icc A B) (hk : IsKnot P z) (ht : T*prim f z ∈ Ioo q (q+2*L)) :
      False := by
    refine hex ⟨z, ⟨hz.1.lt_of_ne fun e => ?_, hz.2.lt_of_ne fun e => ?_⟩, hk, ht⟩
    · rw [← e] at ht; linarith [ht.1]
    · rw [e] at ht; linarith [ht.2]
  have hleft : T*prim f l ≤ q := by
    by_contra! hlt
    exact hno l ⟨hAl, by linarith⟩ kl ⟨hlt, by linarith [hm hlx]⟩
  have hright : q+2*L ≤ T*prim f r := by
    by_contra! hlt
    exact hno r ⟨by linarith, hrB⟩ kr ⟨by linarith [hm hxr.le], hlt⟩
  have hlx' : l < x := hlx.lt_of_ne fun e => by rw [e] at hleft; linarith
  have ha := sub_pos.mpr hlx'
  have hb := sub_pos.mpr hxr
  have hw := sub_pos.mpr hlr
  have hhi := s.hi_pos
  have t1 := (s.time hD.cont hT.le hAl hlx (by linarith)).2
  have t2 := (s.time hD.cont hT.le (by linarith) hxr.le hrB).2
  have a1 : L ≤ hi*(T*(x-l)) := by linarith
  have a2 : L ≤ hi*(T*(r-x)) := by linarith
  have hw2 : 2*L ≤ hi*(T*(r-l)) := by linarith
  have hP : L^2 ≤ hi^2*(T^2*((x-l)*(r-x))) := by
    have := mul_le_mul a1 a2 (by linarith) (by positivity)
    nlinarith
  have hap := abs_pos.mpr w.slope
  have hsl := hs l r hAl hlr hrB hleft hright
  have hch := chord_error (H := H) (c := c) s hD.cont hT hAl hlx' hxr hrB
    (fun y hy => by rw [hxt]; exact hz y hy)
  have hsmall : |fittedCDF X l r x - leftCDF X x - chordDev f l x r| ≤
      |a| * ((x-l)*(r-x))/8 := by
    refine le_of_mul_le_mul_left (hch.trans ?_) (by positivity : 0 < T^2)
    set Q := (x-l)*(r-x)
    have hQ : 0 < Q := mul_pos ha hb
    have b1 : 2*H ≤ T^2*(|a| * Q)/16 := by
      have h1 := mul_le_mul_of_nonneg_left hP hap.le
      have h2 := w.second
      have : 32*H*hi^2 ≤ (|a| * (T^2*Q))*hi^2 := by linarith
      have := le_of_mul_le_mul_right this (by positivity)
      linarith
    have b2 : 2*hi*(T*Q)/(r-l) ≤ T^2*(|a| * Q)/16 := by
      rw [div_le_iff₀ hw]
      have h1 := w.first
      have h2 := mul_le_mul_of_nonneg_left hw2 hap.le
      have h3 : 32*hi*hi ≤ (|a| * (T*(r-l)))*hi := by nlinarith
      have h4 := le_of_mul_le_mul_right h3 hhi
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hT hQ).le
      nlinarith
    linarith
  have hg := (hD.gain_large hsl hlx' hxr hsmall).trans (h.split he hAl hrB hlx' hxr)
  have h1 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (n:ℝ))
  have h2 : 1 < (n:ℝ)*(a^2*((r-l)*((x-l)*(r-x)))/32) := by
    have c1 := mul_le_mul hw2 hP (by positivity) (by positivity)
    have c2 := pow_le_pow_left₀ (by positivity) w.first 2
    rw [mul_pow, mul_pow, sq_abs] at c2
    have c3 := mul_le_mul_of_nonneg_left c1 (sq_nonneg a)
    have c4 : 256*(hi^2)^2*(2*L) ≤ a^2*L^2*(2*L) := by nlinarith
    have hi1 := w.hi_one
    have c5 : hi^3 ≤ (hi^2)^2*L := by
      calc hi^3 = hi^3*1*1 := by ring
        _ ≤ hi^3*hi*L := by gcongr
        _ = _ := by ring
    have c6 : 0 < hi^3 := by positivity
    have c7 : 512*hi^3 ≤ hi^3*(T^3*(a^2*((r-l)*((x-l)*(r-x))))) := by nlinarith
    have c8 : 512 ≤ T^3*(a^2*((r-l)*((x-l)*(r-x)))) := by
      rw [mul_comm] at c7; exact le_of_mul_le_mul_left c7 c6
    rw [hn]; linarith
  linarith

theorem NearOn.separate (h : NearOn f X P A B ε) (hD : Dens f g) (hc : Calm g a A B O) (ha : a ≠ 0)
    (hm : 0 < m) (hM : 0 < M) (hε : ε < m/M*level a m M * |a|/4)
    (he : (l,r) ∈ P) (hl : A ≤ l) (hr : r ≤ B) (hh : sampleHeight X l r ≤ M)
    (hx : RobustCrossing X l r m x) (hy : RobustCrossing X l r m y)
    (hlx : l ≤ x) (hxy : x < y) (hyr : y ≤ r)
    {z : ℝ} (hz : z ∈ Icc A B) (hO : z ∉ O) (hzx : |x-z| ≤ m/M) : False := by
  have hlr : l < r := (h.valid.proper _ he).2.1
  have hv := level_pos ha hm hM
  have hv1 : level a m M ≤ m/2 := min_le_left _ _
  have hsg : |(SignType.sign a : ℝ)*level a m M| ≤ m/2 := by
    rw [abs_mul, abs_of_pos hv]
    have : |(SignType.sign a : ℝ)| ≤ 1 := by
      rcases lt_or_gt_of_ne ha with h | h <;> simp [h]
    exact (mul_le_of_le_one_left hv.le this).trans hv1
  obtain ⟨t, ht, h1, h2⟩ := hx.level hy hm hlr hlx hxy hyr hM hh hsg
  have p1 : 0 < m/M := by positivity
  have p2 : 0 < m/(2*M) := by positivity
  have hlt : l < t := by linarith
  have htr : t < r := by linarith
  obtain ⟨z1, z2⟩ := abs_le.mp hzx
  have hw : m/M ≤ r-l := by linarith
  have hn := hc.near hD hl hlr hr hz hO (by linarith) (by linarith)
  have hs : level a m M ≤ |a| * ((t-l)*(r-t))/4 := by
    refine (min_le_right _ _).trans ?_
    gcongr
  have hg := (hD.gain_small hn hlt htr hv.le hs ht).trans (h.split he hl hr hlt htr)
  have : m/M*level a m M * |a|/4 ≤ (r-l)*level a m M * |a|/4 := by gcongr
  linarith

/-- Crossings from disjoint blocks inject into occupied bins. -/
theorem NearOn.count (h : NearOn f X P A B ε) (hD : Dens f g) (s : Spot f lo hi A B)
    (hc : Calm g a A B O) (ha : a ≠ 0) (hn : 0 < n) (hβ : 0 < β) (hM : 2*hi + 4*(lo*η^2)/β ≤ M)
    (hε : ε < β/n/M*level a (β/n) M * |a|/4) {ι : Type*} (I : Finset ι) (S : ι → Finset ℝ) {c : ℝ}
    (hcard : ∀ i ∈ I, c ≤ ((S i).card:ℝ))
    (hdis : (I : Set ι).PairwiseDisjoint S)
    (hS : ∀ i ∈ I, ∀ x ∈ S i, (∃ z ∈ Icc A B, z ∉ O ∧ |x-z| ≤ β/n/M) ∧
        ∃ e ∈ P, A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2 ∧
          x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x) :
    (I.card:ℝ)*c ≤ occupied X P := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < β/n := by positivity
  have hhi := s.hi_pos
  have hlo := s.pos
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  let U := I.biUnion S
  have hU : ∀ x ∈ U, (∃ z ∈ Icc A B, z ∉ O ∧ |x-z| ≤ β/n/M) ∧
        ∃ e ∈ P, A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2 ∧
          x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact hS i hi x hx
  choose! k hk using fun x hx => (hU x hx).2
  have hcU : U.card ≤ occupied X P := by
    refine Finset.card_le_card_of_injOn k ?_ ?_
    · intro x hx
      obtain ⟨he, -, -, -, hmem, hr⟩ := hk x hx
      exact Finset.mem_filter.mpr ⟨he, hr.occupied_bin hm (h.valid.proper _ he).2.1 hmem.1⟩
    · have key : ∀ x ∈ U, ∀ y ∈ U, k x = k y → ¬ x < y := by
        intro x hx y hy he hxy
        obtain ⟨he1, e2, e3, e4, e5, e6⟩ := hk x hx
        obtain ⟨-, -, -, -, f5, f6⟩ := hk y hy
        rw [← he] at f5 f6
        obtain ⟨z, hz, hO, hzx⟩ := (hU x hx).1
        have hlr := (h.valid.proper _ he1).2.1
        have hh := (s.height hD.cont hn hβ e2 hlr e3 e4 e6 e5.1 e5.2.le).trans hM
        exact h.separate hD hc ha hm hM0 hε he1 e2 e3 hh e6 f6 e5.1 hxy f5.2.le hz hO hzx
      intro x hx y hy he
      exact le_antisymm (not_lt.mp (key y hy x hx he.symm)) (not_lt.mp (key x hx y hy he))
  have h1 : (U.card:ℝ) = ∑ i ∈ I, ((S i).card:ℝ) := by
    rw [Finset.card_biUnion hdis]; push_cast; rfl
  have h2 := Finset.sum_le_sum hcard
  rw [Finset.sum_const, nsmul_eq_mul, ← h1] at h2
  exact h2.trans (by exact_mod_cast hcU)

end OracleCount
