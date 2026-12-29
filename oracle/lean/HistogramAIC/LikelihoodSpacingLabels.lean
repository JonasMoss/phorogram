module
public import HistogramAIC.LikelihoodSpacingShift
import Mathlib.Tactic
/-! Local rank labels for spacing shifts under the actual broad velocity.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing

open MeasureTheory PoissonGrid Broad
variable {m n N : ℕ} (i : Activation.Block n) {X Y : Sample m} {e : Fin N → Fin m}

def count (X : Sample m) := binCount (localSample i X) (start i) (stop i)

theorem ordered (X : Sample m) : Ordered (localSample i X) (start i) :=
  Broad.decoded n i (draw m X)

theorem record_end (X : Sample m) :
    record i (draw m X) (stop i) = binCount X (start i) (stop i) := by
  unfold record PoissonGrid.cell countIn binCount
  rw [min_self]
  apply Finset.sum_congr rfl
  intro j _
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem raw_count (hc : count i X < n) :
    binCount X (start i) (stop i) = count i X := by
  have ht : stop i < 2 := lt_of_le_of_lt ((equal_blocks _).1.hi i) (by norm_num)
  let j : Fin n := ⟨count i X,hc⟩
  have he := ((ordered i X).rank j (stop i)).trans (Sparse.rank i X j ht)
  rw [record_end] at he
  have hh : binCount X (start i) (stop i) ≤ count i X :=
    le_of_not_gt (fun h => (lt_irrefl (count i X)) (he.mpr h))
  exact (Sparse.count i X le_rfl ((equal_blocks _).2 i).le le_rfl (hh.trans hc.le)).symm

structure Labels (e : Fin N → Fin m) (X : Sample m) : Prop where
  number : count i X = N
  point : ∀ j : Fin N, Broad.pos (localSample i X) (start i) (stop i) N (j.val+1) = X (e j)

theorem located (hc : count i X = N) (hn : N ≤ n) (j : Fin N) :
    Broad.pos (localSample i X) (start i) (stop i) N (j.val+1) =
      localSample i X (Fin.castLE hn j) ∧
    localSample i X (Fin.castLE hn j) ∈ Ioc (start i) (stop i) := by
  have hh : (Fin.castLE hn j).val < count i X := j.isLt.trans_eq hc.symm
  have hp := (ordered i X).vertex_eq (r:=stop i) (Fin.castLE hn j) hh
  change atNode _ _ _ (vertex n (count i X) _) = _ at hp
  rw [hc] at hp
  exact ⟨hp,(ordered i X).left _,((ordered i X).rank _ _).mp hh⟩

theorem label_ae :
    ∀ᵐ X ∂iid m, ∀ N, count i X = N → N < n →
      ∃ e : Fin N → Fin m, Function.Injective e ∧ ∀ᶠ Y in 𝓝 X, Labels i e Y := by
  filter_upwards [decoder (m:=m) i,ae_all_iff.mpr (fun a : Transport.Selector m n =>
    counts a (start i) (stop i)),pi_ae_injective (μ:=linearLaw) m] with X hx hy hi N hc hn
  obtain ⟨a,ha⟩ := hx
  have hN : N ≤ m := by
    rw [← hc,← raw_count i (hc.trans_lt hn)]
    exact count_le X _ _
  let e := fun j : Fin N => Tuple.sort (pad i X) (Fin.castLE hN j)
  refine ⟨e,(Tuple.sort (pad i X)).injective.comp (fun j k he => Fin.ext (congrArg (@Fin.val m) he)),?_⟩
  have sel (j : Fin N) : a (Fin.castLE hn.le j) = some (e j) := by
    let k := Fin.castLE hn.le j
    have ht : localSample i X k < 2 := lt_of_le_of_lt
      ((located i hc hn.le j).2.2.trans ((equal_blocks _).1.hi i)) (by norm_num)
    have he : localSample i X k = pad i X (e j) := congrFun (decode_record i X) (Fin.castLE hN j)
    have eq : localSample i X k = X (e j) := by
      unfold pad at he
      split at he
      · exact he
      exact (ht.ne he).elim
    have hh := congrFun ha.self_of_nhds k
    rw [eq] at hh
    change a k = _
    unfold Transport.pick at hh
    cases hk : a k <;> rw [hk] at hh
    · exact (ht.ne ((eq.trans hh.symm))).elim
    exact congrArg some (hi hh)
  filter_upwards [ha,hy a] with Y hv hw
  have hY : count i Y = N := by rw [hv,ha.self_of_nhds] at hw; exact hw.trans hc
  refine ⟨hY,fun j => ?_⟩
  rw [(located i hY hn.le j).1,← hv,Transport.pick,sel]
  rfl


variable {i}

theorem Labels.moves (hx : Labels i e X) (he : Function.Injective e) (j : Fin N)
    {t : ℝ} (hy : Labels i e (X+t • shift e j)) :
    Moves (localSample i X) (localSample i (X+t • shift e j)) (start i) (stop i) j t := by
  intro k
  cases k with
  | zero => simp [Broad.pos,vertex,atNode]
  | succ k =>
    by_cases hk : k < N
    · let u : Fin N := ⟨k,hk⟩
      rw [show k = u.val from rfl,hy.point,hx.point,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,shift_at e he]
      have hu : u.val+1 ≤ N := hk
      split_ifs <;> first | ring1 | omega
    simp [Broad.pos,vertex,hk,show ¬ k+1 ≤ N by omega,atNode]

theorem Labels.support (hx : Labels i e X) (he : Function.Injective e) (hn : N < n)
    (k : Fin m) (hk : X k ∈ Ioc (start i) (stop i)) : k ∈ Set.range e := by
  let S := Finset.univ.filter fun u => X u ∈ Ioc (start i) (stop i)
  have hs : (Finset.univ.image e) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [← hx.point,(located i hx.number hn.le j).1]
      exact (located i hx.number hn.le j).2
    rw [Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
    have hc := (raw_count i (hx.number.trans_lt hn)).trans hx.number
    simpa [binCount,Finset.sum_boole,S] using hc.le
  have hu : k ∈ Finset.univ.image e := hs.symm ▸ (show k ∈ S from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  simpa using hu

variable [NeZero n] (A : Config n)

theorem speed_eq (hc : count i X = N) (k : Fin m) :
    MotionTest.velocity A 0 i X k = field (plan n N (groupSize n) (cutoff n))
      (start i) (stop i) (floorWeight n) (localSample i X,X k) := by
  subst N
  rfl

theorem Labels.off (hx : Labels i e X) (he : Function.Injective e) (hn : N < n)
    (k : Fin m) (hk : k ∉ Set.range e) : MotionTest.velocity A 0 i X k = 0 := by
  rw [speed_eq A hx.number]
  apply field_outside _ ((equal_blocks _).2 i).le A.h.base.floor_pos
  by_cases h : X k ≤ start i
  · exact Or.inl h
  exact Or.inr (le_of_not_gt (fun h' => hk (hx.support he hn k ⟨lt_of_not_ge h,h'.le⟩)))

theorem Labels.diff_eq (hx : Labels i e X) (j : Fin N) :
    diff e (MotionTest.velocity A 0 i X) j =
      jump (localSample i X) (start i) (stop i) (floorWeight n) N (groupSize n) (cutoff n) j := by
  let p := plan n N (groupSize n) (cutoff n)
  have he (k : Fin (N+1)) : extend e (MotionTest.velocity A 0 i X) k =
      Broad.velocity p (localSample i X) (start i) (stop i) (floorWeight n) k.val := by
    cases k using Fin.cases with
    | zero =>
      rw [extend,Fin.cons_zero]
      exact (field_outside p ((equal_blocks _).2 i).le A.h.base.floor_pos
        (localSample i X) (Or.inl (le_refl (start i)))).symm
    | succ u =>
      rw [extend,Fin.cons_succ,Function.comp_apply,speed_eq A hx.number]
      change _ = field p _ _ _ (_,Broad.pos _ _ _ N (u.val+1))
      rw [hx.point]
  change extend e _ j.succ - extend e _ j.castSucc = _
  rw [he,he]
  rfl


theorem Moves.active {b c : ℕ} {l r t d : ℝ} {j : Fin N} {Z W : Sample n}
    (h : Moves Z W l r j t) (hd : 0 < d)
    (hw : Witnesses (plan n N b c) Z l r d) (ht : |t| ≤ 1/(n:ℝ)) :
    enable (plan n N b c) l r d W = 1 := by
  let p := plan n N b c
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply enable_one _ hd
  intro a
  let S := (p.group a).filter fun e => 4/(n:ℝ) ≤ width l r Z e
  have he (u : Edge n) (hu : u ∈ S) : Broad.weight l r W u = 1 := by
    obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hu
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    have hm : 3/(n:ℝ) ≤ width l r W (Broad.edge n N k) := by
      rw [h.width_eq]
      rw [show (3:ℝ)/n = 4/n-1/n by ring]
      split_ifs <;> linarith [abs_le.mp ht,abs_nonneg t]
    exact smoothTransition.one_of_one_le (by linarith [(div_le_iff₀ hn).mp hm] :
      1 ≤ (n:ℝ)*width l r W (Broad.edge n N k)-2)
  refine (hw a).trans ?_
  calc
    (S.card : ℝ) = ∑ u ∈ S, Broad.weight l r W u := by
      rw [Finset.sum_congr rfl he]; simp
    _ ≤ Broad.mass p l r W a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => smoothTransition.nonneg _)

omit [NeZero n] in
theorem along (ha : ∀ᶠ Y in 𝓝 X, Labels i e Y) (j : Fin N) :
    ∀ᶠ t : ℝ in 𝓝 0, Labels i e (X+t • shift e j) := by
  have h : Continuous (fun t : ℝ => X+t • shift e j) := by fun_prop
  exact (show Tendsto (fun t : ℝ => X+t • shift e j) (𝓝 0) (𝓝 X) by
    simpa [ContinuousAt] using h.continuousAt (x:=0)).eventually ha

def activePlan (n N : ℕ) := plan n N (groupSize n) (cutoff n)

include A in
theorem same_enable (ha : ∀ᶠ Y in 𝓝 X, Labels i e Y) (he : Function.Injective e)
    (hw : Witnesses (activePlan n N) (localSample i X) (start i) (stop i) (floorWeight n))
    (j : Fin N) :
    ∀ᶠ t : ℝ in 𝓝 0, enable (activePlan n N) (start i) (stop i) (floorWeight n)
        (localSample i (X+t • shift e j)) =
      enable (activePlan n N) (start i) (stop i) (floorWeight n) (localSample i X) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h0 : Moves (localSample i X) (localSample i X) (start i) (stop i) j 0 :=
    fun k => by simp
  have hp : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1/(n:ℝ) :=
    continuous_abs.continuousAt.eventually (ge_mem_nhds (by rw [abs_zero]; positivity))
  filter_upwards [along ha j,hp] with t ht ht'
  exact ((ha.self_of_nhds.moves he j ht).active A.h.base.floor_pos hw ht').trans
    (h0.active A.h.base.floor_pos hw (by rw [abs_zero]; positivity)).symm


def Normal (i : Activation.Block n) (X : Sample m) (N : ℕ) :=
  Initial (activePlan n N) (localSample i X) (start i) (stop i) (amplitude n) (increment n) ∧
    Witnesses (activePlan n N) (localSample i X) (start i) (stop i) (floorWeight n)

def sharp (n : ℕ) (W : ℝ) := rate n (floorWeight n) (increment n) 0 18 W
def crude (n : ℕ) := rate n (floorWeight n) 8 (switchRate n (floorWeight n))
  (2*(8+2/Broad.block n)) (Rule.Change.slope*n)

theorem upper_zero (ha : ∀ᶠ Y in 𝓝 X, Labels i e Y) (he : Function.Injective e)
    (hn : N ≤ n) (hw : Normal i X N) {u j : Fin N}
    (hu : group N (groupSize n) (cutoff n) u < group N (groupSize n) (cutoff n) j) :
    entry e (MotionTest.velocity A 0 i) X u j = 0 := by
  apply abs_nonpos_iff.mp
  apply entry_bound e u j le_rfl
  have hb : 0 < groupSize n := by have := A.h.base.four; omega
  filter_upwards [along ha j,same_enable A ha he hw.2 j] with t ht ht'
  rw [ht.diff_eq A,ha.self_of_nhds.diff_eq A,
    (ha.self_of_nhds.moves he j ht).earlier_jump hn hb ((equal_blocks _).2 i).le
      (ordered i X).mono (ordered i _).mono ht' hu]
  simp

theorem sharp_entry (ha : ∀ᶠ Y in 𝓝 X, Labels i e Y) (he : Function.Injective e)
    (hn : N ≤ n) (hw : Normal i X N) (u j : Fin N) :
    |entry e (MotionTest.velocity A 0 i) X u j| ≤
      sharp n (if u = j then Rule.Change.slope*n else 0) := by
  have hd := A.h.base.floor_pos
  have hD := (abs_nonneg _).trans (hw.1.increments (group N (groupSize n) (cutoff n) u))
  have hs := Rule.Change.slope_nonneg
  apply entry_bound e u j (rate_nonneg n hd hD le_rfl (by norm_num) (by split <;> positivity))
  filter_upwards [along ha j,same_enable A ha he hw.2 j] with t ht ht'
  rw [ht.diff_eq A,ha.self_of_nhds.diff_eq A]
  exact (ha.self_of_nhds.moves he j ht).ordinary hn ((equal_blocks _).2 i).le
    (ordered i X).mono (ordered i _).mono hd hw.1 ht' u

theorem crude_entry (ha : ∀ᶠ Y in 𝓝 X, Labels i e Y) (he : Function.Injective e)
    (hn : N ≤ n) (u j : Fin N) :
    |entry e (MotionTest.velocity A 0 i) X u j| ≤ crude n := by
  have hd := A.h.base.floor_pos
  have hs := Rule.Change.slope_nonneg
  have hb : 0 < groupSize n := by have := A.h.base.four; omega
  unfold crude
  rw [show Broad.block n = stop i-start i from (Rate.Pair.block_width i).symm]
  have hp := sub_pos.mpr ((equal_blocks _).2 i)
  apply entry_bound e u j (rate_nonneg n hd (by norm_num) (by unfold switchRate; positivity)
    (by positivity) (by positivity))
  filter_upwards [along ha j] with t ht
  rw [ht.diff_eq A,ha.self_of_nhds.diff_eq A]
  exact (ha.self_of_nhds.moves he j ht).rough hn hb ((equal_blocks _).1.lo i)
    ((equal_blocks _).1.hi i) ((equal_blocks _).2 i) (ordered i X).mono (ordered i _).mono
    hd (cutoff n) u


open Trace Sparse

def ordinaryCost (n : ℕ) :=
  cutoff n * ((sharp n (Rule.Change.slope*n))^2 + 2*groupSize n*(sharp n 0)^2 +
    (2*amplitude n)^2)

def roughCost (n : ℕ) :=
  cutoff n * ((crude n)^2 + 2*((cutoff n:ℝ)+1)*(crude n)^2 + (2*4)^2)

theorem ordinary_energy (ha : ∀ᶠ Y in 𝓝 X, Labels i e Y) (he : Function.Injective e)
    (hn : N < n) (hc : N ≤ cutoff n) (hs : groupSize n ≤ N+1)
    (hr : Rows (MotionTest.velocity A 0 i) X) (hx : ∀ j, 0 ≤ X j) (hw : Normal i X N) :
    energy (MotionTest.velocity A 0 i) X ≤ ordinaryCost n := by
  have hb : 0 < groupSize n := by have := A.h.base.four; omega
  refine (energy_bound e (D:=sharp n (Rule.Change.slope*n)) (B:=sharp n 0) (V:=amplitude n)
    he hr (ha.self_of_nhds.off A he hn) hb hc hs
    (fun _ _ hij => upper_zero A ha he hn.le hw hij) ?_ ?_ ?_ hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  · intro u
    simpa using sharp_entry A ha he hn.le hw u u
  · intro u j _ hij
    simpa [hij] using sharp_entry A ha he hn.le hw u j
  intro j
  rw [speed_eq A ha.self_of_nhds.number]
  exact field_bound ((equal_blocks _).2 i).le (ordered i X).mono A.h.base.floor_pos
    hw.1.nonneg hw.1.size _

theorem rough_energy (ha : ∀ᶠ Y in 𝓝 X, Labels i e Y) (he : Function.Injective e)
    (hn : N < n) (hc : N ≤ cutoff n)
    (hr : Rows (MotionTest.velocity A 0 i) X) (hx : ∀ j, 0 ≤ X j) :
    energy (MotionTest.velocity A 0 i) X ≤ roughCost n := by
  have hb : 0 < groupSize n := by have := A.h.base.four; omega
  refine (energy_bound e (D:=crude n) (B:=crude n) (V:=4)
    he hr (ha.self_of_nhds.off A he hn) (Nat.succ_pos N) hc le_rfl ?_
    (fun u => crude_entry A ha he hn.le u u)
    (fun u j _ _ => crude_entry A ha he hn.le u j) ?_ hx).trans ?_
  · intro u j hij
    have hz (k : Fin N) : (group N (N+1) (cutoff n) k).val = 0 := by
      simp [group,Nat.div_eq_of_lt (show k.val < N+1 by omega)]
    exact (hij.ne (Fin.ext ((hz u).trans (hz j).symm))).elim
  · intro j
    rw [speed_eq A ha.self_of_nhds.number]
    exact field_bound ((equal_blocks _).2 i).le (ordered i X).mono A.h.base.floor_pos
      (by norm_num) (bridge_bound hn.le hb ((equal_blocks _).1.lo i)
        ((equal_blocks _).1.hi i) ((equal_blocks _).2 i)) _
  unfold roughCost
  rw [Nat.cast_succ]
  gcongr

theorem inactive_energy (hr : Rows (MotionTest.velocity A 0 i) X)
    (hoff : cutoff n < count i X ∨ count i X+1 < groupSize n) :
    energy (MotionTest.velocity A 0 i) X = 0 := by
  have he : splits (count i X) (groupSize n) (cutoff n) = 0 := by
    unfold splits
    split
    next h => rw [Nat.div_eq_of_lt (hoff.resolve_left h.not_gt)]
    rfl
  have hz (j) : MotionTest.velocity A 0 i X j = 0 := by
    rw [speed_eq A (rfl : count i X = _)]
    unfold field
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro k _
    have := k.isLt
    omega
  unfold energy
  simp [Matrix.trace,Sparse.diag,hr _ (hz _),drift,hz]

theorem scheduled_energy (i : Activation.Block n) (m : ℕ) (hc : cutoff n < n) :
    ∀ᵐ X ∂iid m, energy (MotionTest.velocity A 0 i) X ≤ roughCost n ∧
      (Normal i X (count i X) → energy (MotionTest.velocity A 0 i) X ≤ ordinaryCost n) := by
  filter_upwards [label_ae (m:=m) i,Sparse.scheduled A 0 i,linearLaw_pi_interior m] with X ha hr hx
  by_cases hoff : cutoff n < count i X ∨ count i X+1 < groupSize n
  · rw [inactive_energy A hr hoff]
    unfold roughCost ordinaryCost
    exact ⟨by positivity,fun _ => by positivity⟩
  push Not at hoff
  have hn := hoff.1.trans_lt hc
  obtain ⟨e,he,hy⟩ := ha _ rfl hn
  have hX := fun j => (hx j).1.le
  exact ⟨rough_energy A hy he hn hoff.1 hr hX,
    ordinary_energy A hy he hn hoff.1 hoff.2 hr hX⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing
