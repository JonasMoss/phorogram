module

public import MenuLower.Bar
public import MenuLower.Group
public import Mathlib.Data.Nat.Nth

/-! # A menu completed to a mesh

Allowed set A in the Gaussian model on m cells of width d. The mesh consists of the points of A and
the multiples of h, so its gaps are at most h d. A multiple i h is a centre if no point of A lies
strictly between (i-1)h and (i+1)h. Chains through A avoid all centres. By `mean_excess` they cost
const (h d)^{3/2} more per centre than the best chain on the mesh. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk MeshExcess

variable {q : ℕ → ℕ} {d μ : ℝ} {h m i : ℕ} {A : Finset ℕ} {E : Finset ℕ} {M : ℕ}

/-! ### The completed mesh -/

/-- q enumerates a set that contains 0, A and the multiples of h, and nothing else. -/
structure Completes (q : ℕ → ℕ) (h : ℕ) (A : Finset ℕ) : Prop where
  mono : StrictMono q
  mem : ∀ l, h ∣ q l ∨ q l ∈ A
  mult : ∀ i, ∃ l, q l = i*h
  all : ∀ a ∈ A, ∃ l, q l = a

theorem exists_completes (hh : 0 < h) (A : Finset ℕ) : ∃ q, Completes q h A := by
  classical
  let Q : ℕ → Prop := fun x => h ∣ x ∨ x ∈ A
  have hinf : (Set.ofPred Q).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun i : ℕ => i*h)
      (fun a b e => Nat.eq_of_mul_eq_mul_right hh e) fun i => Or.inl (dvd_mul_left h i)
  exact ⟨Nat.nth Q, Nat.nth_strictMono hinf, fun l => Nat.nth_mem_of_infinite hinf l,
    fun i => ⟨_, Nat.nth_count (p := Q) (Or.inl (dvd_mul_left h i))⟩,
    fun a ha => ⟨_, Nat.nth_count (p := Q) (Or.inr ha)⟩⟩

namespace Completes
variable (H : Completes q h A)
include H

theorem first : q 0 = 0 := by
  obtain ⟨l, hl⟩ := H.mult 0
  have := H.mono.monotone (Nat.zero_le l)
  omega

theorem gap (hh : 0 < h) (l : ℕ) : q (l+1) ≤ q l + h := by
  obtain ⟨j, hj⟩ := H.mult (q l / h + 1)
  have h1 := Nat.div_add_mod (q l) h
  have h2 := Nat.mod_lt (q l) hh
  have h3 : q l / h * h = h * (q l / h) := mul_comm _ _
  rw [add_mul, one_mul] at hj
  have h4 : l < j := H.mono.lt_iff_lt.1 (by omega)
  have := H.mono.monotone (show l+1 ≤ j from h4)
  omega

theorem isMesh (hh : 0 < h) (hd : 0 < d) (hμ : h*d ≤ μ) : IsMesh (gapMesh q d) μ := by
  refine ⟨fun l => ?_, fun l => ?_⟩
  · exact (evenMesh_isMesh hd).mono (H.mono (Nat.lt_succ_self l))
  · have h1 : (q (l+1) : ℝ) ≤ q l + h := by exact_mod_cast H.gap hh l
    have := mul_le_mul_of_nonneg_right h1 hd.le
    simp only [gapMesh, evenMesh]; linarith

/-- The two gaps at an empty window are equal to h. -/
theorem centre (hh : 0 < h) (hi : 0 < i) (hA : ∀ a ∈ A, (i-1)*h < a → a < (i+1)*h → False)
    {e : ℕ} (he : q e = i*h) : 0 < e ∧ q (e+1) = (i+1)*h ∧ q (e-1) = (i-1)*h := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  have key (x : ℕ) (h1 : i*h < q x) (h2 : q x < (i+1+1)*h) : q x = (i+1)*h := by
    rcases H.mem x with ⟨y, hy⟩ | hx
    · rw [hy, mul_comm h] at h1 h2 ⊢
      have := Nat.lt_of_mul_lt_mul_right h1
      have := Nat.lt_of_mul_lt_mul_right h2
      rw [show y = i+1 by omega]
    · exact (hA _ hx h1 h2).elim
  have e1 : (i+1)*h = i*h + h := by ring
  have e2 : (i+1+1)*h = i*h + h + h := by ring
  obtain ⟨a, ha⟩ := H.mult i
  obtain ⟨b, hb⟩ := H.mult (i+1+1)
  have hae : a < e := H.mono.lt_iff_lt.1 (by omega)
  have heb : e < b := H.mono.lt_iff_lt.1 (by omega)
  have g1 := H.mono (Nat.lt_succ_self e)
  have g2 := H.mono (show e-1 < e by omega)
  have g3 := H.mono.monotone (show e+1 ≤ b from heb)
  have g4 := H.mono.monotone (show a ≤ e-1 by omega)
  simp only [Nat.succ_eq_add_one] at g1
  refine ⟨by omega, ?_, ?_⟩
  · by_contra hne
    have := key (e+1) (by omega) (by omega)
    omega
  · by_contra hne
    have := key (e-1) (by omega) (by omega)
    omega

end Completes

/-! ### Chains -/

/-- One more bin in a least partition. -/
theorem leastCost_step {p W : ℕ → ℝ} {S : Set ℕ} {a b : ℕ} (hab : a < b) (h0 : 0 ∉ S) (ha : a ∉ S)
    (hb : b ∉ S) : leastCost p W S b ≤ leastCost p W S a + binCost p W a b := by
  rw [← sub_le_iff_le_add]
  refine le_leastCost (avoids_one h0 ha) fun σ hσ => ?_
  have h1 : Has p W S 0 a (total p W σ 0 a) :=
    ⟨σ, hσ.zero, hσ.last, fun k hk => ⟨Nat.zero_le k, hσ.le k hk, hσ.avoid k hk⟩, le_rfl⟩
  obtain ⟨τ, t1, t2, t3, t4⟩ := h1.join (Nat.zero_le a) hab.le (Has.bin hab ha hb le_rfl)
  have := leastCost_le (p := p) (W := W) (S := S) (M := b)
    ⟨t1, t2, fun k hk => (t3 k hk).2.1, fun k hk => (t3 k hk).2.2⟩
  linarith

/-- Chains through A are partitions of the uneven mesh that avoid E. -/
theorem least_le_bar (H : Completes q h A) (hd : 0 < d) (hm : 0 < m) (hmA : m ∈ A) (hM : q M = m)
    (hE : ∀ e ∈ E, 0 < e ∧ q e ∉ A) (g : ℕ → ℝ) :
    leastCost (gapMesh q d) (path (gapMesh q d) (gapSum q g)) E M ≤
      opt (barCost A m (modelCost 1 1 d g)) m := by
  classical
  have hex (x : ℕ) : ∃ l, x = 0 ∨ x ∈ A → q l = x := by
    by_cases hx : x = 0 ∨ x ∈ A
    · rcases hx with rfl | hx
      · exact ⟨0, fun _ => H.first⟩
      · obtain ⟨l, hl⟩ := H.all x hx; exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose ι hι using hex
  have hιE (x : ℕ) (hx : x = 0 ∨ x ∈ A) : ι x ∉ (E : Set ℕ) := fun he => by
    have h1 := hE _ (Finset.mem_coe.1 he)
    rw [hι x hx] at h1
    rcases hx with rfl | hx
    · have := H.mono h1.1
      rw [H.first, hι 0 (Or.inl rfl)] at this
      exact lt_irrefl _ this
    · exact h1.2 hx
  have h00 : ι 0 = 0 := H.mono.injective (by rw [hι 0 (Or.inl rfl), H.first])
  have hMm : ι m = M := H.mono.injective (by rw [hι m (Or.inr hmA), hM])
  have h0E : 0 ∉ (E : Set ℕ) := by rw [← h00]; exact hιE 0 (Or.inl rfl)
  have key := le_bar (A := A) (c := modelCost 1 1 d g)
    (Φ := fun x => leastCost (gapMesh q d) (path (gapMesh q d) (gapSum q g)) E (ι x)) hm hmA
    (fun _ _ hij => modelCost_nonneg zero_le_one hd.le g hij) ?_ fun i j hij hj hi hjA => ?_
  · rwa [hMm] at key
  · rw [h00]
    refine (leastCost_le (π := {0}) ⟨by simp, by simp, by simp, by simpa using h0E⟩).trans ?_
    simp [total, SharpCount.Mesh.tot_self]
  · have hlt : ι i < ι j := H.mono.lt_iff_lt.1 (by rw [hι i hi, hι j (Or.inr hjA)]; exact hij)
    have h1 := leastCost_step (p := gapMesh q d) (W := path (gapMesh q d) (gapSum q g)) hlt h0E
      (hιE i hi) (hιE j (Or.inr hjA))
    rwa [binCost_gap H.mono H.first hd g hlt, hι i hi, hι j (Or.inr hjA)] at h1

/-- Partitions of the uneven mesh are chains on the even mesh. -/
theorem opt_le_gap (H : Completes q h A) (hd : 0 < d) (hM : q M = m) {S : Set ℕ} {π : Finset ℕ}
    (hπ : Avoids S M π) (g : ℕ → ℝ) : opt (modelCost 1 1 d g) m ≤
      total (gapMesh q d) (path (gapMesh q d) (gapSum q g)) π 0 M := by
  rw [← hM]
  refine SharpCount.Mesh.chain_induct (P := fun b => opt (modelCost 1 1 d g) (q b) ≤
    total (gapMesh q d) (path (gapMesh q d) (gapSum q g)) π 0 b) hπ.zero ?_
    (fun s e hs he h1 h2 h3 ih => ?_) M hπ.last (Nat.zero_le M)
  · rw [H.first, opt_zero, total, SharpCount.Mesh.tot_self]
  · rw [total_add π h1 h2.le, total_bin hs he h2 h3, binCost_gap H.mono H.first hd g h2]
    exact (opt_le _ (H.mono h2)).trans (add_le_add ih le_rfl)

/-! ### The excess -/

/-- The Gaussian block with allowed set A costs at least the free constant and a fixed amount
for every centre. -/
theorem centre_excess : ∃ μ > 0, ∃ c > 0, ∀ {q : ℕ → ℕ} {d : ℝ} {h m M : ℕ} {A E : Finset ℕ},
    Completes q h A → 0 < d → 0 < h → h*d ≤ μ → 0 < m → m ∈ A → q M = m →
    (∀ e ∈ E, IsCentre (gapMesh q d) M e ∧ q e ∉ A ∧ q (e+1) = q e + h) →
    sharpC * (m*d) + c * (E.card * (h*d*√(h*d))) ≤ barRisk A 1 1 d m := by
  obtain ⟨μ, hμ, c, hc, K⟩ := mean_excess
  refine ⟨μ, hμ, c, hc, fun {q d h m M A E} H hd hh hhd hm hmA hM hE => ?_⟩
  have hmesh := H.isMesh hh hd hhd
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h0 => by rw [h0, H.first] at hM; omega
  have h1 := K hmesh hM0 fun e he => (hE e he).1
  have h2 : ∑ e ∈ E, (gapMesh q d (e+1) - gapMesh q d e) *
      √(gapMesh q d (e+1) - gapMesh q d e) = E.card * (h*d*√(h*d)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun e he => ?_
    have : gapMesh q d (e+1) - gapMesh q d e = h*d := by
      simp only [gapMesh, evenMesh, (hE e he).2.2]; push_cast; ring
    rw [this]
  rw [h2] at h1
  have hg := gapSum_measurable q
  have hME : M ∉ (E : Set ℕ) := fun he => (hE M (Finset.mem_coe.1 he)).2.1 (hM ▸ hmA)
  have h0E : 0 ∉ (E : Set ℕ) := fun he => (hE 0 (Finset.mem_coe.1 he)).1.pos.false
  have law (S : Set ℕ) (h0 : 0 ∉ S) (hS : M ∉ S) :
      Integrable (fun g => leastCost (gapMesh q d) (path (gapMesh q d) (gapSum q g)) S M)
        gaussLaw ∧ ∫ g, leastCost (gapMesh q d) (path (gapMesh q d) g) S M ∂gaussLaw =
      ∫ g, leastCost (gapMesh q d) (path (gapMesh q d) (gapSum q g)) S M ∂gaussLaw := by
    have hi := leastCost_int hmesh hM0 h0 hS
    rw [← gaussLaw_gap H.mono] at hi
    refine ⟨hi.comp_measurable hg, ?_⟩
    conv_lhs => rw [← gaussLaw_gap H.mono]
    exact integral_map hg.aemeasurable (leastCost_meas _ S M).aestronglyMeasurable
  obtain ⟨i1, e1⟩ := law ∅ (notMem_empty _) (notMem_empty _)
  obtain ⟨i2, e2⟩ := law E h0E hME
  have low : modelRisk 1 1 d m ≤
      ∫ g, leastCost (gapMesh q d) (path (gapMesh q d) (gapSum q g)) ∅ M ∂gaussLaw :=
    integral_mono (modelOpt_integrable 1 1 d m) i1 fun g =>
      le_leastCost (avoids_one (notMem_empty _) (notMem_empty _)) fun σ hσ =>
        opt_le_gap H hd hM hσ g
  have up : ∫ g, leastCost (gapMesh q d) (path (gapMesh q d) (gapSum q g)) E M ∂gaussLaw ≤
      barRisk A 1 1 d m :=
    integral_mono i2 (barModel_int hm hmA 1 zero_le_one hd.le) fun g =>
      least_le_bar H hd hm hmA hM (fun e he => ⟨(hE e he).1.pos, (hE e he).2.1⟩) g
  rw [e1, e2] at h1
  linarith [sharpC_mul_le hd hm]

/-- The same with the number of centres: there are m/h windows, and every point of A meets at most
two of them. -/
theorem window_excess : ∃ μ > 0, ∃ c > 0, ∀ {d : ℝ} {h m K : ℕ} {A : Finset ℕ},
    0 < d → 0 < h → h*d ≤ μ → 0 < m → m ∈ A → 20 ≤ K*(h*d) →
    sharpC * (m*d) + c * (((m/h : ℕ) - 2*K - 2*A.card) * (h*d*√(h*d))) ≤ barRisk A 1 1 d m := by
  classical
  obtain ⟨μ, hμ, c, hc, H0⟩ := centre_excess
  refine ⟨μ, hμ, c, hc, fun {d h m K A} hd hh hhd hm hmA hK => ?_⟩
  obtain ⟨q, H⟩ := exists_completes hh A
  obtain ⟨M, hM⟩ := H.all m hmA
  choose ι hι using H.mult
  have hhd0 : 0 < h*d := by positivity
  have hK0 : 0 < K := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hK; norm_num at hK
  let B : Finset ℕ := A.image (· / h) ∪ A.image (· / h + 1)
  let I : Finset ℕ := Finset.Ico K (m/h - K) \ B
  have hI (i : ℕ) (hi : i ∈ I) : K ≤ i ∧ i + K < m/h + 1 ∧
      ∀ a ∈ A, (i-1)*h < a → a < (i+1)*h → False := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
    refine ⟨h3, by omega, fun a ha h5 h6 => h2 ?_⟩
    have h7 : a/h < i+1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have h8 : i-1 ≤ a/h := (Nat.le_div_iff_mul_le hh).2 h5.le
    rcases (by omega : i = a/h ∨ i = a/h+1) with h9 | h9
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, ha, h9.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, ha, h9.symm⟩)
  have hinj : Function.Injective ι := fun a b e => by
    have := congrArg q e
    rw [hι, hι] at this
    exact Nat.eq_of_mul_eq_mul_right hh this
  have hE : ∀ e ∈ I.image ι, IsCentre (gapMesh q d) M e ∧ q e ∉ A ∧ q (e+1) = q e + h := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h3⟩ := hI i hi
    have hi0 : 0 < i := by omega
    obtain ⟨c1, c2, c3⟩ := H.centre hh hi0 h3 (hι i)
    have r1 : i*h < (i+1)*h := Nat.mul_lt_mul_of_pos_right (by omega) hh
    have r2 : (i-1)*h < i*h := Nat.mul_lt_mul_of_pos_right (by omega) hh
    have r3 : (i+K)*h ≤ m := (Nat.mul_le_mul_right h (by omega)).trans (Nat.div_mul_le_self m h)
    have k1 : (K:ℝ) ≤ i := by exact_mod_cast h1
    have k2 : ((i:ℝ)+K)*h ≤ m := by exact_mod_cast r3
    have k3 : ((i-1:ℕ):ℝ) = i - 1 := by rw [Nat.cast_sub hi0]; simp
    refine ⟨⟨c1, H.mono.lt_iff_lt.1 ?_, ?_, ?_, ?_⟩, fun ha => ?_, ?_⟩
    · rw [hι, hM]
      refine lt_of_lt_of_le ?_ r3
      exact Nat.mul_lt_mul_of_pos_right (by omega) hh
    · simp only [gapMesh, evenMesh, c2, c3, hι]; push_cast; rw [k3]; ring
    · simp only [gapMesh, evenMesh, hι, H.first]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right k1 hhd0.le]
    · simp only [gapMesh, evenMesh, hι, hM]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right k2 hd.le]
    · rw [hι] at ha; exact h3 _ ha r2 r1
    · rw [c2, hι]; ring
  have h1 := H0 H hd hh hhd hm hmA hM hE
  have card : ((m/h : ℕ):ℝ) - 2*K - 2*A.card ≤ (I.image ι).card := by
    rw [Finset.card_image_of_injective _ hinj]
    have b1 : B.card ≤ A.card + A.card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    have b2 := Finset.le_card_sdiff B (Finset.Ico K (m/h - K))
    rw [Nat.card_Ico] at b2
    have b3 : m/h ≤ I.card + 2*K + 2*A.card := by simp only [I]; omega
    have : ((m/h:ℕ):ℝ) ≤ I.card + 2*K + 2*A.card := by exact_mod_cast b3
    linarith
  have h2 : 0 ≤ h*d*√(h*d) := by positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right card h2) hc.le
  linarith

end OracleCount.MenuLower
