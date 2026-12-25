module

public import TameBins.ProfileTailsIndex
public import TameBins.ProfileTailsWindow
import Mathlib.Tactic

/-!
# The ends of a density with index between 1 and 3/2

`tails_goal`: each leading end has its windows, and all other places meet few bins. Section 6 of
`oracle/notes/contents-proof.md`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
namespace Tails
open TameBins.Sparse.Ends

variable {f ψ : ℝ → ℝ} {e : End} {D S S' : Set ℝ} {a p q s v C : ℝ} {A : ℕ → ℝ} {L : EReal}

/-! ## Sets that meet `o(A n)` bins -/

/-- `S` meets `o(A n)` bins. -/
def Few (D : Set ℝ) (f : ℝ → ℝ) (A : ℕ → ℝ) (S : Set ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, MeetD D f n S (η * A n)

theorem Few.union (h : Few D f A S) (h' : Few D f A S') : Few D f A (S ∪ S') := fun η hη => by
  filter_upwards [h _ (half_pos hη), h' _ (half_pos hη)] with n h1 h2
  exact (h1.union h2).mono subset_rfl (by linarith)

theorem Few.biUnion {ι : Type*} (s : Finset ι) {S : ι → Set ℝ} (h0 : Few D f A ∅)
    (h : ∀ i ∈ s, Few D f A (S i)) : Few D f A (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A power of `n` below `1 / p` is small against the level. -/
theorem Power.few (h : Power ψ p a) (hA : IsLevel ψ a A) (hs : s * p < 1) (K : ℝ)
    (hS : ∀ᶠ n : ℕ in atTop, MeetD D f n S (K * (n : ℝ) ^ s)) : Few D f A S := fun η hη => by
  have hp : 0 < p := one_pos.trans h.one_lt
  obtain ⟨t, h1, h2⟩ := exists_between ((lt_div_iff₀ hp).2 hs)
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (t - s)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hS, h.level_pow hA ((lt_div_iff₀ hp).1 h2), h3.eventually_ge_atTop (K / η),
    eventually_gt_atTop 0] with n h4 h5 h6 h7
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h7
  refine h4.mono subset_rfl ?_
  rw [div_le_iff₀ hη] at h6
  calc K * (n : ℝ) ^ s ≤ (n : ℝ) ^ (t - s) * η * (n : ℝ) ^ s := by gcongr
    _ = η * ((n : ℝ) ^ (t - s) * (n : ℝ) ^ s) := by ring
    _ = η * (n : ℝ) ^ t := by rw [← Real.rpow_add hn]; ring_nf
    _ ≤ η * A n := by gcongr

/-- **Lemma 18.** An end below a power with exponent `-q` meets at most `K n ^ (1 / q)` bins. -/
theorem other_end (hf : Density f) (hD : IsDomain f D) (h : Arm f e a) (hC : 0 ≤ C) (hq : 1 < q)
    (hq' : q < 3 / 2) (hb : ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-q)) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, MeetD D f n (e.arm a) (K * (n : ℝ) ^ (1 / q)) := by
  obtain ⟨C₀, hC₀, h1⟩ := part_few
  have ha0 : 0 < a := one_pos.trans_le h.one_le
  have hq0 : 0 < q := by linarith
  have hV : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / q)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨C₀ * (2 / (1 - 2 / 3 * q) * C ^ (2 / 3 : ℝ)) + C / (q - 1), ?_⟩
  filter_upwards [hV.eventually_ge_atTop a, eventually_gt_atTop 0] with n h2 h3
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h3
  obtain ⟨V, hVn⟩ : ∃ V, V = (n : ℝ) ^ (1 / q) := ⟨_, rfl⟩
  rw [← hVn] at h2 ⊢
  have hV0 : 0 < V := ha0.trans_le h2
  have hpow : ∀ t, V ^ t = (n : ℝ) ^ (1 / q * t) := fun t => by rw [hVn, ← Real.rpow_mul hn.le]
  rw [End.arm, ← Ioc_union_Ioi_eq_Ioi h2, image_union]
  refine ((h1 f D e a hf hD h n V).union (MeetD.tally hf D n
    (e.measurableSet_slice measurableSet_Ioi))).mono subset_rfl ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have h4 := sum_shells (φ := fun u => n * e.psi f u) (B := n * C) h.one_le h2 hq0.le hq'
      (by positivity) fun u hu => ⟨mul_nonneg hn.le (psi_nonneg hf e u), by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb u hu.1) hn.le⟩
    refine (mul_le_mul_of_nonneg_left h4 hC₀.le).trans (le_of_eq ?_)
    have h5 : (n : ℝ) ^ (2 / 3 : ℝ) * V ^ (1 - 2 / 3 * q) = V := by
      rw [hpow, hVn, ← Real.rpow_add hn]
      congr 1; field_simp; ring
    rw [Real.mul_rpow hn.le hC]
    calc _ = C₀ * (2 / (1 - 2 / 3 * q) * C ^ (2 / 3 : ℝ)) *
          ((n : ℝ) ^ (2 / 3 : ℝ) * V ^ (1 - 2 / 3 * q)) := by ring
      _ = _ := by rw [h5]
  · rw [e.setIntegral_slice measurableSet_Ioi]
    have h4 := mass_le hV0 hq (integrableOn_psi hf.integrable e measurableSet_Ioi)
      fun u hu => hb u (h2.trans (le_of_lt hu))
    refine (mul_le_mul_of_nonneg_left h4 hn.le).trans (le_of_eq ?_)
    have h5 : (n : ℝ) * V ^ (1 - q) = V := by
      rw [hpow, hVn]; nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn]
      congr 1; field_simp; ring
    calc _ = C / (q - 1) * ((n : ℝ) * V ^ (1 - q)) := by ring
      _ = _ := by rw [h5]

/-- **The inside and the outside part** of a leading end. The constant does not depend on `v`. -/
theorem lead_rest (hf : Density f) (hD : IsDomain f D) (harm : Arm f e a)
    (h : Power (e.psi f) p a) (hA : IsLevel (e.psi f) a A) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ v ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ n : ℕ in atTop,
        MeetD D f n (e.pt '' Ioc a (A n * (2 * v)) ∪ e.pt '' Ici (A n * (1 / v)))
          (K * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) * A n) := by
  obtain ⟨C₀, hC₀, h1⟩ := part_few
  have hp := h.one_lt
  have hp' := h.lt
  have hc : 0 ≤ C₀ * (2 / (1 / 2 - p / 3)) :=
    mul_nonneg hC₀.le (div_nonneg two_pos.le (by linarith))
  have hc' : 0 ≤ 2 / (p - 1) := div_nonneg two_pos.le (by linarith)
  refine ⟨C₀ * (2 / (1 / 2 - p / 3)) + 2 / (p - 1), add_nonneg hc hc', fun v hv => ?_⟩
  have hv0 := hv.1
  filter_upwards [h.inside hA (show 0 < 2 * v by linarith) (by linarith [hv.2]), h.outside hA, hA]
    with n h2 h3 h4
  have h0 : 0 < A n := h.a_pos.trans_le h4.1
  refine ((h1 f D e a hf hD harm n _).union (MeetD.tally hf D n
    (e.measurableSet_slice measurableSet_Ici))).mono subset_rfl ?_
  rw [e.setIntegral_slice measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h5 := mul_le_mul_of_nonneg_left h2 hC₀.le
  have h6 := h3 v ⟨hv0, by linarith [hv.2]⟩
  have h7 : 0 ≤ (2 * v) ^ (1 / 2 - p / 3) * A n := by positivity
  have h8 : 0 ≤ v ^ ((p - 1) / 2) * A n := by positivity
  have h9 := mul_nonneg hc h8
  have h10 := mul_nonneg hc' h7
  refine (add_le_add h5 h6).trans ?_
  linarith

theorem Live.falls (h : Live f e) : ∀ᶠ a in atTop, Falls f e a := by
  obtain ⟨-, a, -, -, h2⟩ := h
  filter_upwards [eventually_ge_atTop a] with b hb x hx using h2 x (e.arm_mono hb hx)

/-- The bound for the inside and the outside parts tends to zero. -/
theorem bound_lim (K : ℝ) (hp : 1 < p) (hp' : p < 3 / 2) :
    Tendsto (fun v : ℝ => K * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) + v) (𝓝[>] 0)
      (𝓝 0) := by
  have h1 : ContinuousAt (fun v : ℝ =>
      K * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) + v) 0 :=
    ((continuousAt_const.mul (((continuousAt_const.mul continuousAt_id).rpow_const
      (.inr (by linarith))).add (continuousAt_id.rpow_const (.inr (by linarith))))).add
        continuousAt_id)
  have h2 := h1.tendsto
  rw [mul_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)] at h2
  simpa using h2.mono_left nhdsWithin_le_nhds

end Tails

open Tails TameBins.Sparse.Ends

/-- **The ends.** -/
theorem tails_goal : TailsGoal := by
  intro f D hf hl hD h1 h2
  classical
  have hd := hf.density
  obtain ⟨G, hG, ⟨e₀, he₀, hlim₀⟩, hcov⟩ := exists_leading hf hl hD h1 h2
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  generalize (index f).toReal = p at *
  set H := G.filter fun e => HasLim f e (p : ℝ)
  set E := G.filter fun e => ¬HasLim f e (p : ℝ)
  have hH : ∀ e ∈ H, Live f e ∧ HasLim f e (p : ℝ) := fun e he =>
    ⟨(hG e (Finset.mem_filter.1 he).1).1, (Finset.mem_filter.1 he).2⟩
  -- the other ends are below a power
  have hE : ∀ e ∈ E, ∃ q C : ℝ, p < q ∧ q < 3 / 2 ∧ 0 ≤ C ∧
      ∀ᶠ a in atTop, ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-q) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    obtain ⟨hlive, L, hL, hpL⟩ := hG e he1
    have h3 : (p : EReal) < L := hpL.lt_of_ne fun h3 => he2 (h3 ▸ hL)
    obtain ⟨q, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1
      (lt_min h3 (EReal.coe_lt_coe_iff.2 hp2 : (p : EReal) < ((3 / 2 : ℝ) : EReal)))
    obtain ⟨C, hC, h6⟩ := exists_bound hlive hL (h5.trans_le (min_le_left _ _))
    exact ⟨q, C, EReal.coe_lt_coe_iff.1 h4, EReal.coe_lt_coe_iff.1 (h5.trans_le (min_le_right _ _)),
      hC, h6⟩
  choose! q C hq hq' hC hbound using hE
  obtain ⟨a, ⟨harm, hdis, hmild⟩, hpow, hfall, hbd⟩ := (hcov.and
    (((Finset.eventually_all H).2 fun e he => (hH e he).1.power hf (hH e he).2 hp1 hp2).and
      (((Finset.eventually_all H).2 fun e he => (hH e he).1.falls).and
        ((Finset.eventually_all E).2 hbound)))).exists
  have hHG : ∀ e ∈ H, e ∈ G := fun e he => (Finset.mem_filter.1 he).1
  have hEG : ∀ e ∈ E, e ∈ G := fun e he => (Finset.mem_filter.1 he).1
  have hne : H.Nonempty := ⟨e₀, Finset.mem_filter.2 ⟨he₀, hlim₀⟩⟩
  let g : Fin H.card ≃ H := H.equivFin.symm
  have hg : ∀ i, Power ((g i).1.psi f) p a := fun i => hpow _ (g i).2
  have hga : ∀ i, Arm f (g i).1 a := fun i => harm _ (hHG _ (g i).2)
  choose A hA using fun i => (hg i).exists_level
  choose K hK0 hK using fun i => lead_rest hd hD (hga i) (hg i) (hA i)
  let i₀ : Fin H.card := ⟨0, hne.card_pos⟩
  -- all places that are not on a leading end
  have hfew : Few D f (A i₀) ((⋃ e ∈ G, e.arm a)ᶜ ∪ ⋃ e ∈ E, e.arm a) := by
    have h3 : Few D f (A i₀) (⋃ e ∈ G, e.arm a)ᶜ := by
      obtain ⟨B, -, -, h4⟩ := hmild
      exact (hg i₀).few (hA i₀) (by linarith) B (.of_forall h4)
    have h4 : Few D f (A i₀) ∅ := fun η hη => (h3 η hη).mono fun n h => h.mono (by simp) le_rfl
    refine h3.union (Few.biUnion E h4 fun e he => ?_)
    have h5 : 1 < q e := hp1.trans (hq e he)
    obtain ⟨B, h6⟩ := other_end hd hD (harm e (hEG e he)) (hC e he) h5 (hq' e he) (hbd e he)
    refine (hg i₀).few (hA i₀) ?_ B h6
    rw [one_div_mul_eq_div, div_lt_one (by linarith)]; exact hq e he
  refine ⟨H.card, fun i => (g i).1.σ, fun i => (g i).1.σ * (g i).1.z, A,
    fun v => (∑ i, K i) * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) + v, hne.card_pos,
    fun i => (g i).1.dir, fun i => (hg i).level_top (hA i), bound_lim _ hp1 hp2, fun v hv => ?_⟩
  have hv0 := hv.1
  have hvv : v < 2 * v := by linarith
  have hv2 : v < 1 / v := by rw [lt_div_iff₀ hv0]; nlinarith [hv.2]
  -- the windows in the coordinate `u`
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < A i n ∧ a ≤ A i n * v ∧
      {x | (g i).1.σ * x ∈ between (fun x => f ((g i).1.σ * x)) n (left (g i).1 (A i n * v))
        (right (g i).1 (A i n * v))
        (start (g i).1 f n (A i n * v) (A i n * (2 * v)) (A i n * (1 / v)))
        (stop (g i).1 f n (A i n * v) (A i n * (2 * v)) (A i n * (1 / v)))} =
          (g i).1.pt '' Ioo (A i n * (2 * v)) (A i n * (1 / v)) := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(hg i).window_bounds (hA i) hv] with n ⟨k1, k2, k3, _⟩
    refine ⟨k2, k3, ext fun x => ?_⟩
    rw [mem_ofPred_eq, mem_between (hg i) k1 k3 (by gcongr) (by gcongr), ← mul_assoc (g i).1.σ,
      (g i).1.sq_dir, one_mul]
  refine ⟨v ^ p / 2, v ^ (-p) + 1, fun i n => left (g i).1 (A i n * v),
    fun i n => right (g i).1 (A i n * v), fun i n => tail ((g i).1.psi f) n (A i n * v),
    fun i n => start (g i).1 f n (A i n * v) (A i n * (2 * v)) (A i n * (1 / v)),
    fun i n => stop (g i).1 f n (A i n * v) (A i n * (2 * v)) (A i n * (1 / v)),
    half_pos (Real.rpow_pos_of_pos hv0 p), ?_,
    fun i => window hd hD (hga i) (hfall _ (g i).2) (hg i) (hA i) hv, ?_,
    fun i g' hg' => total_lim (hg i) (hA i) hv hg', ?_⟩
  · have h3 : v ^ p ≤ 1 := Real.rpow_le_one hv0.le (by linarith [hv.2]) (by linarith)
    linarith [Real.rpow_nonneg hv0.le (-p)]
  · filter_upwards [hb] with n hn i j hij
    rw [(hn i).2.2, (hn j).2.2]
    refine (hdis _ (hHG _ (g i).2) _ (hHG _ (g j).2) fun h =>
      hij (g.injective (Subtype.ext h))).mono ?_ ?_
    · refine image_mono fun u hu => (hn i).2.1.trans_lt (lt_trans ?_ hu.1)
      have := (hn i).1; gcongr
    · refine image_mono fun u hu => (hn j).2.1.trans_lt (lt_trans ?_ hu.1)
      have := (hn j).1; gcongr
  · filter_upwards [hb, eventually_all.2 fun i => hK i v hv, hfew v hv0] with n hn h3 h4
    have hsum := MeetD.sum hd Finset.univ fun i _ => h3 i
    refine (h4.union hsum).mono (fun x hx => ?_) ?_
    · by_cases h5 : x ∈ ⋃ e ∈ G, e.arm a
      · obtain ⟨e, he, u, hu, rfl⟩ := mem_iUnion₂.1 h5
        by_cases h6 : HasLim f e (p : ℝ)
        · refine .inr (mem_iUnion₂.2 ⟨g.symm ⟨e, Finset.mem_filter.2 ⟨he, h6⟩⟩,
            Finset.mem_univ _, ?_⟩)
          obtain ⟨i, hi⟩ : ∃ i, i = g.symm ⟨e, Finset.mem_filter.2 ⟨he, h6⟩⟩ := ⟨_, rfl⟩
          have h7 : (g i).1 = e := by rw [hi]; simp
          rw [← hi]
          have h8 : ¬e.pt u ∈ (g i).1.pt '' Ioo (A i n * (2 * v)) (A i n * (1 / v)) := fun h8 =>
            hx (mem_iUnion.2 ⟨i, by rw [(hn i).2.2]; exact h8⟩)
          rw [h7] at h8 ⊢
          by_cases h9 : u ≤ A i n * (2 * v)
          · exact .inl (mem_image_of_mem _ ⟨hu, h9⟩)
          · refine .inr (mem_image_of_mem _ (not_lt.1 fun h10 => h8 (mem_image_of_mem _
              ⟨not_le.1 h9, h10⟩)))
        · exact .inl (.inr (mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, h6⟩,
            mem_image_of_mem _ hu⟩))
      · exact .inl (.inl h5)
    · have h5 : A i₀ n ≤ ∑ i, A i n := Finset.single_le_sum (f := fun i => A i n)
        (fun i _ => (hn i).1.le) (Finset.mem_univ i₀)
      have h6 : ∑ i, K i * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) * A i n ≤
          (∑ i, K i) * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) * ∑ i, A i n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h7 : K i ≤ ∑ i, K i := Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ i)
        have := (hn i).1
        gcongr
      have h7 := mul_le_mul_of_nonneg_left h5 hv0.le
      rw [add_mul]
      linarith

end TameBins.Profile
