module
public import PriceSides.BelowLaw
public import Penalised.FastLocateOffset
import Mathlib.Tactic

/-! **A short bin starts where a long bin ends.** At every price of the order of the critical one, the weighted number
of short bins is at most the weighted number of long bins, up to a term that tends to zero. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanSampleRate ScanPooled MarkedBase RawLattice LocateBudget LocateRaw
open scoped Classical
variable {N : ℕ → ℕ} {V Y W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins} {f g v : ℝ → ℝ}
  {b U T α p q s M d w : ℝ} {D : Bins}

/-- The bin before (l,r) is long. -/
def Owned (D : Bins) (d : ℝ) (e : ℝ × ℝ) := ∃ a, (a,e.1) ∈ D ∧ d < e.1-a

/-- Each owned short bin pays with the long bin before it. -/
theorem owned_total (hD : FreePartition D) (hM : 0 ≤ M) (hv : ∀ x ∈ Icc (0:ℝ) 1, v x ∈ Icc 0 M)
    {I : Set ℝ} {S : Finset ℤ} {a c : ℤ → ℝ}
    (hS : ∀ e ∈ D, e.2-e.1 ≤ d → e.1 ∈ I → ¬Owned D d e → e ∈ ShapePacking.meeting D S a c) :
    RawWeight.total true d ((I).indicator v) D ≤
      RawWeight.total false d ((I).indicator v) D + M*RawSparse.count D S a c := by
  let G := (bins D d (I)).filter (Owned D d)
  let B := (bins D d (I)).filter fun e => ¬Owned D d e
  have hp (e) (he : e ∈ D) : 0 ≤ (I).indicator v (EventRaw.point false e) :=
    indicator_apply_nonneg fun _ => (hv _ (RawWeight.point_mem hD he false)).1
  rw [← MarkedSum.total_eq,MarkedSum.total,← Finset.sum_filter_add_sum_filter_not _ (Owned D d)]
  apply add_le_add
  · have ho (e) (he : e ∈ G) : Owned D d e := (Finset.mem_filter.mp he).2
    choose! l hl using ho
    have inj : InjOn (fun e : ℝ × ℝ => (l e,e.1)) G := by
      intro e he e' he' h
      have hm (e) (he : e ∈ G) := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      exact LocateJunction.unique (m := true) hD (hm e he) (hm e' he') (congrArg Prod.snd h)
    have hw (e) (he : e ∈ G) : v e.1 = RawWeight.weight false d ((I).indicator v) (l e,e.1) := by
      obtain ⟨hd,_,hx⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have h1 := hD.proper e hd
      simp only [RawWeight.weight,EventRaw.keep,EventRaw.point,Bool.false_eq_true,ite_false]
      rw [ite_eq_left ⟨(hl e he).2,h1.2.1.trans_le h1.2.2⟩,indicator_of_mem hx]
    calc
      _ = ∑ e ∈ G, RawWeight.weight false d ((I).indicator v) (l e,e.1) := Finset.sum_congr rfl hw
      _ = ∑ e ∈ G.image fun e => (l e,e.1), RawWeight.weight false d ((I).indicator v) e :=
        (Finset.sum_image inj).symm
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ => ?_
        · intro e he
          obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
          exact (hl e' he').1
        · unfold RawWeight.weight
          split
          · exact hp e he
          · exact le_rfl
  · have hsub : B ⊆ ShapePacking.meeting D S a c := by
      intro e he
      obtain ⟨he,ho⟩ := Finset.mem_filter.mp he
      obtain ⟨hd,hs,hx⟩ := Finset.mem_filter.mp he
      exact hS e hd hs hx ho
    calc
      _ ≤ ∑ _ ∈ B, M := Finset.sum_le_sum fun e he =>
        (hv _ (RawWeight.point_mem hD (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 true)).2
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) hM

/-- Away from the ends of a slope, and outside a small event, every short bin is owned. -/
theorem owned_window (reg : Regime atTop N V Y W) (P : MarkedCell.Model f g b U T)
    (ha : 0 ≤ α) (hz : Tendsto (fun i => z i/V i) atTop (𝓝 1))
    (hs : 0 < s) (hp : 0 ≤ p) (hq : q ≤ 1) (hf : ShapeSeparation.Steep f p q s) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ k ∈ eligible (Y i) 1 0 p q B,
      ∃ E : Set (Fin (N i) → ℝ), (data f (N i)).real E ≤ C/(V i)^6 ∧
      ∀ X ∉ E, ∀ D, NearMax (W i) 1 (criterion α (z i) X) D →
        ∀ e ∈ D, e.2-e.1 ≤ Y i/V i^6 →
        e.1 ∈ Icc (RawClip.a (Y i) 1 0 p k) (RawClip.b (Y i) 1 0 q k) → Owned D (Y i/V i^6) e := by
  obtain ⟨B,hB,hgeo⟩ := ShapeIsolate.uniform reg ha P.pos P.ordered hs P.dens P.slopes
  have hB' := zero_lt_one.trans_le hB
  let A := 32*B
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨δ,_,C,hC,hsite⟩ := hgeo (2*A+1) T (by positivity) P.nn
  refine ⟨A+1,by positivity,C,hC,?_⟩
  filter_upwards [reg.pos,hsite,ShapeSpacing.price reg.level hz] with i hh hi hprice k hk
  let y := EventPhase.origin (Y i) 1 0 k
  let l := y - A*Y i
  let r := y + Y i*1 + A*Y i
  have hk' := (mem_eligible.mp hk).2
  have hl' : p < l := by unfold l y; linarith only [hk'.1,hh]
  have hr' : r < q := by unfold r y; linarith only [hk'.2,hh]
  have hw : l ≤ r := by unfold l r; linarith only [hh,mul_pos hA hh]
  have h1 := hp.trans hl'.le
  have h2 := hr'.le.trans hq
  obtain ⟨E,_,hE,hgood⟩ := hi.2 l r h1 hw h2 (by unfold r l; linarith only)
    (fun x hx => hf x (Ioo_subset_Ioo hl'.le hr'.le hx)) (fun x hx z hz' =>
      P.lip x (Icc_subset_Icc h1 h2 hx) z (Icc_subset_Icc h1 h2 hz'))
  refine ⟨E,hE,fun X hx D hd e hd' hshort ht => ?_⟩
  obtain ⟨ha',hb'⟩ := RawClip.eligible_eq hk' hh (by positivity)
  rw [ha',hb'] at ht
  change e.1 ∈ Icc y (y+Y i*1) at ht
  have hlo : l ≤ e.1-32*(B*Y i) := by unfold l A; linarith only [ht.1]
  have hhi : e.1+32*(B*Y i) ≤ r := by unfold r A; linarith only [ht.2]
  rcases (hgood X hx).2 hprice hd _ _ hd' _ (left_mem_Icc.mpr (hd.valid.1.proper _ hd').2.1.le) hlo hhi with h|h
  · exact (hi.1.not_ge (h.1.trans hshort)).elim
  obtain ⟨_,_,a,_,_,_,h3,_,h4,_⟩ := h
  exact ⟨a,h3,hi.1.trans_le h4⟩

/-- **On a slope, at most one short bin for each long one.** -/
theorem owned_local (r : Row N V Y W z f α fit) (P : MarkedCell.Model f g b U T)
    (hs : 0 < s) (hp : 0 ≤ p) (hq : q ≤ 1) (hf : ShapeSeparation.Steep f p q s)
    (hw : LocateRaw.Weight v M) (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ v x) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      localMass true f (fit i) (Y i) (V i) v (p,q) ≤ localMass false f (fit i) (Y i) (V i) v (p,q) + e i := by
  have := P.dens.prob
  obtain ⟨B,hB,C,hC,hwin⟩ := owned_window r.reg P r.power r.price hs hp hq hf
  obtain ⟨K,_,hrd⟩ := RawSparse.uniform r.reg P.dens P.slopes P.pos P.ordered r.power 1 T zero_le_one 2 5 ℤ
  let cost := fun i => RawRate.cost b 1 T (W i) (Y i) (V i) (K/(N i:ℝ)^2) (K/(Y i*V i^6)) (B+1) 1 C
  have hc : Tendsto (fun i => Y i*V i*cost i) atTop (𝓝 0) := RawRate.cost_zero r.reg zero_lt_one b 1 T K (B+1) C
  refine ⟨fun i => Y i*(M*cost i),?_,?_⟩
  · have h := (hc.div_atTop r.reg.level).const_mul M
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
  filter_upwards [hwin,hrd,r.reg.pos,r.obs,r.near,ShapeSpacing.price r.reg.level r.price,
    r.reg.level.eventually (eventually_ge_atTop 1)] with i hwin rd hh ho hd hz hl
  let S := EndpointGrid.active (Y i) 1 p q
  let J := eligible (Y i) 1 0 p q B
  let l := RawClip.a (Y i) 1 0 p
  let u := RawClip.b (Y i) 1 0 q
  let δ := Y i/V i^6
  choose! E hE hgood using hwin
  let F := fun k => if k ∈ J then E k else Set.univ
  have hF : (∑ k ∈ S, (data f (N i)).real (F k)) ≤ 2*((B+1)/1+2) + (1/(Y i*1)+3)*(C/V i^6) := by
    rw [← Finset.sum_sdiff (EndpointGrid.eligible_subset hh zero_lt_one hB.le p q)]
    apply add_le_add
    · refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => measureReal_le_one)) ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (EndpointGrid.boundary_bound hh zero_lt_one hB.le p q).trans_eq (by ring)
    refine le_trans (Finset.sum_le_sum (g := fun _ => C/V i^6) (fun k hk => ?_)) ?_
    · change (data f (N i)).real (if k ∈ J then E k else Set.univ) ≤ _
      rw [ite_eq_left (show k ∈ J from hk)]
      exact hE k hk
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (eligible_card hh zero_lt_one 0 p q B) (by positivity)
  have tiles : ShapeSparse.Tiles f S l u (Y i) (V i) 1 T := by
    simpa only [mul_one] using RawClip.tiles_on hh zero_lt_one hp hq (one_le_pow₀ hl (n := 3)) P.nn
      (fun x hx y hy => P.lip x (Icc_subset_Icc hp hq hx) y (Icc_subset_Icc hp hq hy)) 0 S
  let v' := (Icc p q).indicator v
  have hint (m : Bool) : Integrable (fun X => RawWeight.total m δ v' (fit i X)) (data f (N i)) :=
    (hw.ind measurableSet_Icc).int ho (hd.mono fun _ h => h.valid) rd.width m δ
  let Z := fun X => max 0 (RawWeight.total true δ v' (fit i X)-RawWeight.total false δ v' (fit i X))
  have hZ : Integrable Z (data f (N i)) := (integrable_const 0).sup ((hint true).sub (hint false))
  have hb : ∀ᵐ X ∂data f (N i), |Z X| ≤
      M*(RawSparse.count (fit i X) (RawSparse.failed S F X) l u+2*(RawSparse.failed S F X).card) := by
    filter_upwards [hd] with X hX
    have hcount : 0 ≤ RawSparse.count (fit i X) (RawSparse.failed S F X) l u := Nat.cast_nonneg _
    have hM := hw.pos
    rw [abs_of_nonneg (le_max_left ..)]
    have h := owned_total (d := δ) (I := Icc p q) hX.valid.1 hM
      (fun x hx => ⟨hn x hx,(le_abs_self _).trans (hw.bound x hx)⟩) (S := RawSparse.failed S F X) (a := l) (c := u) ?_
    · refine (max_le (by positivity) (sub_le_iff_le_add'.mpr h)).trans (mul_le_mul_of_nonneg_left ?_ hM)
      exact le_add_of_nonneg_right (by positivity)
    intro e he hs' hx ho'
    obtain ⟨k,hk,hk'⟩ := EndpointGrid.covers hh zero_lt_one hp hq hx
    refine Finset.mem_filter.mpr ⟨he,k,RawSparse.mem_failed.mpr ⟨hk,?_⟩,hk'.2,hk'.1.trans (hX.valid.1.proper e he).2.1.le⟩
    by_contra hbad
    by_cases hj : k ∈ J
    · rw [show F k = E k from ite_eq_left hj] at hbad
      exact ho' (hgood k hj X hbad _ hX e he hs' hk')
    · exact hbad (by rw [show F k = Set.univ from ite_eq_right hj]; trivial)
  have hmean := (rd.expected (S := RawSparse.failed S F) (F := F) (J := 2) (c := M) tiles hz hd
    (Eventually.of_forall fun X => ⟨fun _ h => (RawSparse.mem_failed.mp h).1,fun _ h => (RawSparse.mem_failed.mp h).2⟩)
    (by norm_num) hw.pos hZ.aemeasurable hb).2
  have hle := hmean.trans (mul_le_mul_of_nonneg_left (RawRate.bound_le_cost P.pos zero_le_one hF) hw.pos)
  have hdiff : (∫ X, RawWeight.total true δ v' (fit i X) ∂data f (N i)) -
      (∫ X, RawWeight.total false δ v' (fit i X) ∂data f (N i)) ≤ M*cost i := by
    rw [← integral_sub (hint true) (hint false)]
    exact (integral_mono ((hint true).sub (hint false)) hZ.abs fun X => (le_max_right _ _).trans (le_abs_self _)).trans hle
  have := mul_le_mul_of_nonneg_left hdiff hh.le
  unfold localMass LocateRaw.mass RawTransfer.mean
  change Y i*(∫ X, RawWeight.total true δ v' (fit i X) ∂data f (N i)) ≤
    Y i*(∫ X, RawWeight.total false δ v' (fit i X) ∂data f (N i))+_
  linarith

end OracleCount.PriceSides
