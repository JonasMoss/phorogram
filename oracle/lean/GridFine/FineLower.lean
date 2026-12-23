module

public import GridFine.FineScale
public import GridFine.BadCells
public import GridFine.OffStrip
public import GridFine.FineActive
public import GridFine.FineReward
public import GridCounts.LowerCoarse

/-! The lower bound in probability for n^{3/4} ≤ G ≤ n^{8/9}. The window is a
large multiple of the critical bin size, and the multiple depends on δ. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- The pathwise inequality behind the lower bound, for one sample. -/
theorem fine_path {n G Q m K k₀ : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}
    {T h l lam M θ c₁ A₂ D₀ Z : ℝ}
    {Kc V : ℕ → ℝ} {d : WalkData}
    {ok : ℝ → Prop} (w : FineScale n G Q T h l lam M θ) (hd : FineGood d ok) (hdn : d.n = n)
        (hdG : d.G = G)
    (hdQ : d.Q = Q) (hda : d.a = √((n:ℝ)/G)*√(Q:ℝ)) (hA₂ : 0 < A₂)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : PartitionOn (OnGrid G) B) (s : GridSeq B G m g)
    (P : Fin n → Prop)
    (hok : ∀ i, P i → ∀ j < m, X i ∈ Ico ((g j:ℝ)/G) ((g (j+1):ℝ)/G) → ok (binHeight X G g j))
    (hstrip : c₁*(√((n:ℝ)/G)*√(Q:ℝ)/4)*T^2 ≤
      ((Finset.univ.filter fun i : Fin n => P i ∧ |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ))
    (hKc : CellBound X G Kc) (hKc0 : ∀ e, 0 ≤ Kc e) (hloss : (n:ℝ)*totalLoss X B ≤ D₀)
    (hch : ∀ dir, (fineCharged d ok X G m g dir:ℝ) ≤ Z +
      A₂*Q*(m + (∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ)))
    (hV : ∀ k, (visited g m (Q*2^k):ℝ) ≤ V k) :
    c₁/8*√(T*G/Q) ≤ 129*(∑ e ∈ Finset.range G, Kc e)/((n:ℝ)/G*Q) + 64*D₀/Q^2 + 2*Z/Q + 2*D₀ +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, V k + (2*A₂+8+4*A₂*k₀)*(m+1) := by
  have hG : 0 < G := hdG ▸ hd.gpos
  have hn : 0 < n := hdn ▸ hd.npos
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ : (0:ℝ) < Q := by exact_mod_cast w.pos
  have h1 := fine_cells hB hG hn w.pos hKc hKc0 hX w.size s P hok
  have h2 := fine_active_le s hB hd hdn hdG (by rw [hda,hdQ]) hX
  rw [hdQ,hda] at h2
  set Ac := ((okActive X B G m g ok (√((n:ℝ)/G)*√(Q:ℝ))).card:ℝ)
  set R := √(T*G/Q)
  set SK := ∑ e ∈ Finset.range G, Kc e
  have hs2 : 0 < (n:ℝ)/G := by positivity
  have hSK : 0 ≤ SK := Finset.sum_nonneg fun e _ => hKc0 e
  have h3 : c₁/8*(Q*R) ≤ 129*SK/((n:ℝ)/G) + 64*(n*totalLoss X B)/Q + Ac := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*((n:ℝ)/G))
    calc 2*((n:ℝ)/G)*(c₁/8*(Q*R)) = c₁/4*((n:ℝ)/G*(Q*R)) := by ring
      _ = c₁*(√((n:ℝ)/G)*√(Q:ℝ)/4)*T^2 := by rw [← w.balance]; ring
      _ ≤ 2*((n:ℝ)/G)*(64*(n*totalLoss X B)/Q + Ac) + 257*SK := hstrip.trans h1
      _ ≤ 2*((n:ℝ)/G)*(64*(n*totalLoss X B)/Q + Ac) + 258*SK := by gcongr; norm_num
      _ = _ := by field_simp; ring
  have hlev : ((∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ):ℝ) ≤
      2*k₀*(m+1) + 2*∑ k ∈ Finset.Ico k₀ K, V k := by
    refine le_trans (Nat.cast_le.mpr (s.level_sum Q K)) ?_
    push_cast
    have hsub : Finset.range K ⊆ Finset.range k₀ ∪ Finset.Ico k₀ K := by
      intro k hk
      have := Finset.mem_range.mp hk
      rcases lt_or_ge k k₀ with h|h
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h,this⟩)
    have hdis : Disjoint (Finset.range k₀) (Finset.Ico k₀ K) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_union hdis]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ _ ∈ Finset.range k₀, 2*((m:ℝ)+1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have : (visited g m (Q*2^k):ℝ) ≤ m+1 := by exact_mod_cast visited_le g m _
            linarith
        _ = _ := by simp; ring
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by linarith [hV k]
  set S := ((∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ):ℝ)
  set SV := ∑ k ∈ Finset.Ico k₀ K, V k
  have h4 : c₁/8*(Q*R) ≤ 129*SK/((n:ℝ)/G) + 64*D₀/Q + 2*Z + 2*Q*D₀ + 2*A₂*Q*(m+S) + 8*Q*m := by
    have h5 : 64*(n*totalLoss X B)/Q ≤ 64*D₀/Q := by gcongr
    have h6 : 2*(Q*(n*totalLoss X B)) ≤ 2*(Q*D₀) := by gcongr
    linarith [hch true,hch false]
  have h5 : 2*A₂*Q*(m+S) ≤ 2*A₂*Q*(m+(2*k₀*(m+1)+2*SV)) := by gcongr
  refine le_of_mul_le_mul_left ?_ hQ
  have e : (Q:ℝ)*(129*SK/((n:ℝ)/G*Q) + 64*D₀/Q^2 + 2*Z/Q + 2*D₀ + 4*A₂*SV + (2*A₂+8+4*A₂*k₀)*(m+1))
      =
      129*SK/((n:ℝ)/G) + 64*D₀/Q + 2*Z + 2*Q*D₀ + 4*A₂*Q*SV + Q*((2*A₂+8+4*A₂*k₀)*(m+1)) := by
    field_simp
  rw [e]
  have h6 : 0 ≤ 2*A₂*Q + 8*Q := by positivity
  nlinarith

/-- A bin with nearly the right height at a point outside the bad cells has an
admissible height. -/
theorem good_height {n G Q m : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {g : ℕ → ℕ}
    {h M T x : ℝ} (hn : 0 < n) (hG : 0 < G) (hB : PartitionOn allowed B) (s : GridSeq B G m g)
    (hx : x ∈ Ioo (0:ℝ) 1) (hk : ⌊(G:ℝ)*x⌋₊ ∉ badCells n G Q h M T)
    (he : ∃ e ∈ B, x ∈ Ico e.1 e.2 ∧ |sampleHeight X e.1 e.2 - density x| ≤ M/T)
    {j : ℕ} (hj : j < m) (hxj : x ∈ Ico ((g j:ℝ)/G) ((g (j+1):ℝ)/G)) :
    ¬ BadHeight h Q (binHeight X G g j) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨e,he,hxe,hH⟩ := he
  have heq : e = ((g j:ℝ)/G,(g (j+1):ℝ)/G) := by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint he (s.mem j hj) hne) hxe hxj
  subst heq
  intro hbad
  have h0 : 0 ≤ (G:ℝ)*x := mul_nonneg hG'.le hx.1.le
  refine hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.floor_lt h0).mpr ?_),x,
    sampleHeight X ((g j:ℝ)/G) ((g (j+1):ℝ)/G) - density x,?_,?_,hH,?_⟩)
  · nlinarith [hx.2]
  · rw [div_le_iff₀ hG']; linarith [Nat.floor_le h0]
  · rw [lt_div_iff₀ hG']; linarith [Nat.lt_floor_add_one ((G:ℝ)*x)]
  · have e1 := seqHeight_eq X hn hG s hj
    unfold seqHeight at e1
    have hlt := s.lt j hj
    have e2 : (n:ℝ)/G*(density x + (sampleHeight X ((g j:ℝ)/G) ((g (j+1):ℝ)/G) - density x)) =
        binHeight X G g j := by
      rw [add_sub_cancel,e1,binHeight,Nat.cast_sub (gridCum_mono X G hlt.le),Nat.cast_sub hlt.le]
      field_simp
    rw [e2]; exact hbad

set_option maxHeartbeats 1000000 in
/-- For n^{3/4} ≤ G ≤ n^{8/9}, written with integer powers. -/
theorem grid_min_fine {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^3 ≤ (G:ℝ)^4 → (G:ℝ)^9 ≤ (n:ℝ)^8 →
    (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨c₁,D₁,M,θ,hc₁,hD₁,hM,hθ,hstrip⟩ := off_strip
  obtain ⟨M₀,hM₀,hcell⟩ := cell_max
  obtain ⟨A₁,hA₁,hcomp⟩ := common_comparator
  obtain ⟨c₂,hc₂,hmean⟩ := fine_reward_mean
  obtain ⟨A₃,hA₃,hvis⟩ := visited_grid
  let κ := c₁/8
  have hκ : 0 < κ := by unfold κ; positivity
  -- the window is a large multiple of the critical size
  let l := max 6 (max (16*(129*M₀)/(δ*κ)) (256*(M+1)/θ))
  have hl6 : 6 ≤ l := le_max_left _ _
  have hlM : 129*M₀ ≤ δ*κ/16*l := by
    have : 16*(129*M₀)/(δ*κ) ≤ l := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hlθ : 256*(M+1) ≤ θ*l^8 := by
    have h1 : 256*(M+1)/θ ≤ l := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hθ] at h1
    have h2 : l ≤ l^8 := le_self_pow₀ (by linarith) (by norm_num)
    exact h1.trans (by rw [mul_comm]; gcongr)
  have hl0 : 0 < l := by linarith
  clear_value l
  obtain ⟨A₂,hA₂,hcharged⟩ := fine_charged_bound c₂ (224*l^6) hc₂ (by
    have : 1 ≤ l^6 := one_le_pow₀ (by linarith)
    linarith)
  obtain ⟨k₀,hk₀⟩ : ∃ k₀ : ℕ, 16*A₂*A₃*(3/4:ℝ)^k₀ ≤ δ*κ/8 := by
    have h1 : Tendsto (fun k : ℕ => 16*A₂*A₃*(3/4:ℝ)^k) atTop (nhds (16*A₂*A₃*0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually_le_const (show (0:ℝ) < δ*κ/8 by positivity)).exists
  let C₄ := 66*A₁ + 6*A₂ + 24*A₂*A₃
  have hC₄ : 0 < C₄ := by unfold C₄; positivity
  let lam := max 4 (max D₁ (16*C₄/(δ*κ)))
  have hl3 : 4 ≤ lam := le_max_left _ _
  have hlD : D₁ ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlC : C₄ ≤ δ*κ/16*lam := by
    have : 16*C₄/(δ*κ) ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  clear_value lam
  let b₀ := 2*A₂+8+4*A₂*k₀
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  obtain ⟨N,hscale⟩ := fine_scale hl6 (by linarith : 1 ≤ lam) hM hθ hlθ
  refine ⟨κ/(8*b₀*l),by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hstrip (δ/2) (by positivity),ht.eventually_ge_atTop (max (max 16 N) (16*b₀*l/κ))]
      with n hstr hn' G hG hGn
  obtain ⟨hT,hTb⟩ := max_le_iff.mp hn'
  obtain ⟨hT,hTN⟩ := max_le_iff.mp hT
  obtain ⟨_,hn,_⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  obtain ⟨Q,h,w⟩ := hscale n G T hTN hn (by
    calc T^9 = (n:ℝ)^3 := by rw [hn]; ring
      _ ≤ _ := hG) (by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    calc ((G:ℝ)^3)^3 = (G:ℝ)^9 := by ring
      _ ≤ (n:ℝ)^8 := hGn
      _ = _ := by rw [hn]; ring)
  have hlamG := w.coarse
  have h4TG : 4*T ≤ G := (mul_le_mul_of_nonneg_right hl3 hT'.le).trans hlamG
  have hTG : T ≤ G := by linarith
  have hD₁G : D₁*T ≤ G := (mul_le_mul_of_nonneg_right hlD hT'.le).trans hlamG
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hQ : 0 < Q := w.pos
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hGn4 := w.fine
  -- the exceptional set of cells is small
  let I := badCells n G Q h M T
  have hI : (I.card:ℝ) ≤ θ*G := (badCells_card hn1 hG0 w.h0 w.width hM hT' w.near).trans w.bad
  obtain ⟨E,_,hEp,hE⟩ := hstr G I hD₁G (Finset.filter_subset _ _) hI
  let ok (v : ℝ) : Prop := ¬ BadHeight h Q v
  let d : WalkData := ⟨n,G,Q,√((n:ℝ)/G)*√(Q:ℝ),h,ENNReal.ofReal c₂⟩
  have hd : FineGood d ok := ⟨hn1,hG0,hQ,ENNReal.one_le_ofReal.mpr hc₂.le,
    fun dir o y z U v hv h1 h2 => hmean n G Q dir o y z U _ h v hn1 hG0 hQ h1 h2 w.h0 w.hh
      (by linarith [w.width]) w.one w.high (by linarith [w.height]) le_rfl hv⟩
  let K := 3*⌈T⌉₊
  have hK1 : (K:ℝ) ≤ 6*T := by
    have := (Nat.ceil_lt_add_one hT'.le).le
    unfold K; push_cast; linarith
  have hKG : G ≤ Q*2^K := by
    have h1 : (T:ℝ) ≤ 2^⌈T⌉₊ := (Nat.le_ceil T).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    have h2 : (n:ℝ) ≤ 2^K := by
      unfold K
      rw [hn,mul_comm,pow_mul]
      gcongr
    have h3 : n ≤ 2^K := by exact_mod_cast h2
    calc G ≤ n := by omega
      _ ≤ 1*2^K := by rw [one_mul]; exact h3
      _ ≤ _ := Nat.mul_le_mul_right _ hQ
  obtain ⟨Kc,hKi,hK0,hKm,hKa⟩ := hcell n G (by
    have : (3:ℝ) ≤ G := by linarith
    exact_mod_cast this) (by omega)
  obtain ⟨D₀,_,hD0,hDi,hDm,hDa⟩ := hcomp n T hT hn
  obtain ⟨Z,hZi,hZ0,hZm,hZa⟩ := hcharged d ok hd rfl w.hle (show G ≤ n by omega) K hKG w.sum
  have hv (k : ℕ) := hvis n T hT hn G h4TG hGn4 (Q*2^k) (by positivity)
  choose V hVi hV0 hVm hVa using hv
  set R := √(T*G/Q)
  have hR : 0 < R := by unfold R; positivity
  let Φ (X : Fin n → ℝ) := 129*(∑ e ∈ Finset.range G, Kc e X)/((n:ℝ)/G*Q) + 64*D₀ X/Q^2 + 2*Z X/Q +
      2*D₀ X +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X
  have i1 : Integrable (fun X => 129*(∑ e ∈ Finset.range G, Kc e X)/((n:ℝ)/G*Q))
      (iidLaw linearLaw n) :=
    ((integrable_finsetSum _ fun e _ => hKi e).const_mul 129).div_const _
  have i2 : Integrable (fun X => 64*D₀ X/(Q:ℝ)^2) (iidLaw linearLaw n) :=
      (hDi.const_mul 64).div_const _
  have i3 : Integrable (fun X => 2*Z X/(Q:ℝ)) (iidLaw linearLaw n) := (hZi.const_mul 2).div_const _
  have i4 : Integrable (fun X => 2*D₀ X) (iidLaw linearLaw n) := hDi.const_mul 2
  have i5 : Integrable (fun X => 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X) (iidLaw linearLaw n) :=
    (integrable_finsetSum _ fun k _ => hVi k).const_mul _
  have hΦi : Integrable Φ (iidLaw linearLaw n) := (((i1.add i2).add i3).add i4).add i5
  have hΦ0 (X) : 0 ≤ Φ X := by
    have h1 := Finset.sum_nonneg fun e (_ : e ∈ Finset.range G) => hK0 e X
    have h2 := Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico k₀ K) => hV0 k X
    have h3 := hD0 X
    have h4 := hZ0 X
    unfold Φ; positivity
  have hΦe : ∫ X, Φ X ∂iidLaw linearLaw n =
      129*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂iidLaw linearLaw n)/((n:ℝ)/G*Q) +
          64*(∫ X, D₀ X ∂iidLaw linearLaw n)/Q^2 +
      2*(∫ X, Z X ∂iidLaw linearLaw n)/Q + 2*(∫ X, D₀ X ∂iidLaw linearLaw n) +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n := by
    have e1 := integral_add (((i1.add i2).add i3).add i4) i5
    have e2 := integral_add ((i1.add i2).add i3) i4
    have e3 := integral_add (i1.add i2) i3
    have e4 := integral_add i1 i2
    refine e1.trans ?_
    refine (congrArg (· + _) (e2.trans (congrArg (· + _) (e3.trans (congrArg (· + _) e4))))).trans
        ?_
    rw [integral_div,integral_div,integral_div,integral_const_mul,integral_const_mul,
        integral_const_mul,
      integral_const_mul,integral_const_mul,integral_finsetSum _ fun e _ => hKi e,
      integral_finsetSum _ fun k _ => hVi k]
  have hΦm : ∫ X, Φ X ∂iidLaw linearLaw n ≤ δ/2*(κ*R/2) := by
    rw [hΦe]
    have h1 : ∑ e ∈ Finset.range G, ∫ X, Kc e X ∂iidLaw linearLaw n ≤ G*M₀ := by
      refine (Finset.sum_le_sum fun e _ => hKm e).trans ?_
      simp
    have a1 : 129*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂iidLaw linearLaw n)/((n:ℝ)/G*Q) ≤
        δ*κ/16*R := by
      calc _ ≤ 129*(G*M₀)/((n:ℝ)/G*Q) := by gcongr
        _ = 129*M₀*((G:ℝ)^2/(n*Q)) := by field_simp
        _ ≤ δ*κ/16*l*((G:ℝ)^2/(n*Q)) := by gcongr
        _ = δ*κ/16*(l*((G:ℝ)^2/(n*Q))) := by ring
        _ ≤ _ := by have := w.cells; gcongr
    have hDn : 0 ≤ ∫ X, D₀ X ∂iidLaw linearLaw n := integral_nonneg hD0
    have a2 : 64*(∫ X, D₀ X ∂iidLaw linearLaw n)/(Q:ℝ)^2 ≤ 64*A₁*T := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (1:ℝ) ≤ (Q:ℝ)^2 := one_le_pow₀ hQ'
      have h3 : 0 ≤ 64*A₁*T := by positivity
      nlinarith only [hDm,mul_le_mul_of_nonneg_left h2 h3]
    have hlog : 1+log n ≤ 3*T := by
      have : log n ≤ 3*(T-1) := by
        rw [hn,log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      linarith
    have a3 : 2*(∫ X, Z X ∂iidLaw linearLaw n)/(Q:ℝ) ≤ 6*A₂*T := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : ∫ X, Z X ∂iidLaw linearLaw n ≤ A₂*Q*(1+log n) := hZm
      have h3 : A₂*Q*(1+log n) ≤ A₂*Q*(3*T) := by gcongr
      linarith
    have a4 : 2*(∫ X, D₀ X ∂iidLaw linearLaw n) ≤ 2*A₁*T := by linarith
    have a5 : ∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n ≤ A₃*(R*(4*(3/4:ℝ)^k₀)+6*T) :=
        by
      calc _ ≤ ∑ k ∈ Finset.Ico k₀ K, A₃*(R*(1/√((2:ℝ)^k))+1) := by
            refine Finset.sum_le_sum fun k _ => (hVm k).trans (le_of_eq ?_)
            push_cast
            rw [← div_div,sqrt_div (by positivity),mul_one_div]
        _ = A₃*(R*∑ k ∈ Finset.Ico k₀ K, 1/√((2:ℝ)^k)+(K-k₀:ℕ)) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
          simp
        _ ≤ _ := by
          have h2 := root_tail k₀ K
          have h3 : ((K-k₀:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.sub_le _ _
          have h4 : ((K-k₀:ℕ):ℝ) ≤ 6*T := h3.trans hK1
          gcongr
    have a6 : 4*A₂*∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n ≤ δ*κ/8*R + 24*A₂*A₃*T :=
        by
      calc _ ≤ 4*A₂*(A₃*(R*(4*(3/4:ℝ)^k₀)+6*T)) := by gcongr
        _ = 16*A₂*A₃*(3/4:ℝ)^k₀*R + 24*A₂*A₃*T := by ring
        _ ≤ _ := by gcongr
    have hl0 : 0 < lam := by linarith
    have h7 : C₄*(R/lam) ≤ δ*κ/16*R := by
      calc C₄*(R/lam) ≤ (δ*κ/16*lam)*(R/lam) := by gcongr
        _ = _ := by field_simp
    have h8 : T ≤ R/lam := by rw [le_div_iff₀ hl0]; linarith [w.time]
    have h11 : C₄*T ≤ C₄*(R/lam) := by gcongr
    have h12 : C₄*T = 66*A₁*T + 6*A₂*T + 24*A₂*A₃*T := by unfold C₄; ring
    linarith
  refine lower_of_markov hEp hΦi hΦ0 (by positivity : 0 < κ*R/2) hΦm ?_
  filter_upwards [hKa,hDa,hZa,ae_all_iff.mpr hVa,linearLaw_pi_interior n,
    sampleTimes_injective n] with X hK hD hZX hV hX hinj hXE hΦX
  obtain ⟨B,hB,hcount,hstrict⟩ := gridMin_strict X hG0
  obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG0
  have hm := s.le_occupied hn1 hG0 hstrict
  have hm' : (m:ℝ) ≤ gridMinCount G X + 1 := by rw [hcount]; exact_mod_cast hm
  obtain ⟨C,hC,hCl⟩ := hD G h4TG
  have hloss : (n:ℝ)*totalLoss X B ≤ D₀ X := by
    have := hB.bound C hC
    rw [add_zero] at this
    exact (mul_le_mul_of_nonneg_left this hn0.le).trans hCl
  have hst := hE X hXE hX hinj B hB (√((n:ℝ)/G)*√(Q:ℝ)/4) (by linarith [w.height])
    (by linarith [w.height'])
  obtain ⟨P,hP,hst⟩ : ∃ P : Fin n → Prop, (∀ i, P i → ⌊(G:ℝ)*X i⌋₊ ∉ I ∧ ∃ e ∈ B,
      X i ∈ Ico e.1 e.2 ∧ |sampleHeight X e.1 e.2 - density (X i)| ≤ M/T) ∧
      c₁*(√((n:ℝ)/G)*√(Q:ℝ)/4)*T^2 ≤ ((Finset.univ.filter fun i : Fin n => P i ∧
        |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ) :=
    ⟨_,fun _ h => h,by convert hst⟩
  have hok (i : Fin n) (hi : P i) (j : ℕ) (hj : j < m)
      (hij : X i ∈ Ico ((g j:ℝ)/G) ((g (j+1):ℝ)/G)) : ok (binHeight X G g j) :=
    good_height hn1 hG0 hB.valid s (hX i) (hP i hi).1 (hP i hi).2 hj hij
  have hp := fine_path (k₀ := k₀) (K := K) w hd rfl rfl rfl rfl hA₂ hX hB.valid s P hok hst
      (Kc := fun e => Kc e X) hK
    (fun e => hK0 e X) hloss (fun dir => hZX B hB hstrict m g s dir) (fun k => hV k B hB m g s)
  have hp' : κ*R ≤ Φ X + b₀*(m+1) := hp
  have h1 : κ*R/2 ≤ b₀*(gridMinCount G X + 2) := by
    have : b₀*((m:ℝ)+1) ≤ b₀*(gridMinCount G X + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hb₀.le
    linarith
  have h2 := w.order
  have hTJ := le_gridOrder hn1 hG0 hT' hn hTG
  have h3 : 16*b₀*l ≤ κ*gridOrder n G := by
    rw [div_le_iff₀ hκ] at hTb
    nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h4 : κ*gridOrder n G ≤ κ*(2*l*R) := by gcongr
  have h5 : κ*R/2*(4*l) ≤ b₀*(gridMinCount G X + 2)*(4*l) := by gcongr
  linarith

end OracleCount.GridFine
