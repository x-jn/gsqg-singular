/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRingTransfer

@[expose] public section

/-!
# Complete off-axis classification of the scalar Fourier blocks

The positive and negative blocks have the same real pair. All remaining
points are on the imaginary axis, including the entire zero block.
The edge used here is a lattice separator.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {P : F →L[ℂ] F} {k b c d C : ℝ} {z : ℂ}

theorem neg_spectrum_iff : z ∈ spectrum ℂ (-P) ↔ -z ∈ spectrum ℂ P := by
  rw [spectrum.mem_iff,spectrum.mem_iff,map_neg,← neg_add',IsUnit.neg_iff,sub_neg_eq_add]

theorem SimpleEigen.neg (h : SimpleEigen P (-z)) : SimpleEigen (-P) z := by
  have he (x : F) : (-P) x = z • x ↔ P x = (-z) • x := by
    change -P x = z • x ↔ _
    rw [neg_smul,neg_eq_iff_eq_neg]
  obtain ⟨⟨x,hx,hs,hu⟩,hh⟩ := h
  refine ⟨⟨x,hx,(he x).mpr hs,fun y hy => hu y ((he y).mp hy)⟩,fun u v h₁ h₂ => ?_⟩
  apply hh u (-v) ((he u).mp h₁)
  rw [← h₂,spectralShift_apply,spectralShift_apply,map_neg,neg_smul,smul_neg,neg_neg]
  rfl

theorem BlockSpectrum.neg (h : BlockSpectrum P k b c d C) :
    BlockSpectrum (-P) k b c d C := by
  refine ⟨fun z hz he => (h.1 (-z) (by simpa using hz) (neg_spectrum_iff.mp he)).neg,
    fun hk z he => ?_,fun hk => ?_⟩
  · simpa using h.2.1 hk (-z) (neg_spectrum_iff.mp he)
  obtain ⟨r,hr,hs,hh⟩ := h.2.2 hk
  refine ⟨r,hr,hs,fun z hz => ?_⟩
  rw [neg_spectrum_iff,hh (-z) (by simpa using hz),neg_eq_iff_eq_neg,neg_inj,or_comm]

end General

variable {α L δ k R ε b c d D : ℝ} {φ : ℝ → ℝ} {n : ℕ}
  {S : RingSpace L →L[ℂ] RingSpace L}

theorem ScalarRepresentation.neg (h : ScalarRepresentation φ α L k S) :
    ScalarRepresentation φ α L (-k) (-S) := by
  intro f
  have he : profileMode α L (-k) f = profileMode α L k f := by
    funext t
    simp only [profileMode,periodicBlock,periodFold,block,abs_neg]
  filter_upwards [h f,Lp.coeFn_neg (S f)] with t ht hh
  change (-S f) t = _
  rw [hh,Pi.neg_apply,ht,he,Complex.ofReal_neg,mul_neg,neg_mul]

theorem ScalarRepresentation.unique {T : RingSpace L →L[ℂ] RingSpace L}
    (h : ScalarRepresentation φ α L k S) (h' : ScalarRepresentation φ α L k T) : S = T := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [h f,h' f] with t ht ht'
  exact ht.trans ht'.symm

theorem zero_block (φ : ℝ → ℝ) (α L : ℝ) :
    ScalarRepresentation φ α L 0 0 := by
  intro f
  change ∀ᵐ t ∂ringMeasure L, (0:RingSpace L) t = _
  filter_upwards [Lp.coeFn_zero ℂ 2 (ringMeasure L)] with t ht
  simp only [ht,Pi.zero_apply,Complex.ofReal_zero,mul_zero,zero_mul]

theorem ScalarRepresentation.profile (h : ScalarRepresentation φ α L (δ*n) S)
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (p : Bump ε φ)
    [IsProbabilityMeasure (density φ)] (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : 0 < n)
    (H : Operators (density φ) α L (δ*n))
    (hh : BlockSpectrum (H.complex s p.profile) (δ*n) b c d D) :
    BlockSpectrum S (δ*n) b c d D := by
  obtain ⟨J,hj⟩ := inclusion_exists s.thin p L
  have hk : 0 < δ*((n:ℤ):ℝ) := by positivity
  have he : δ*((n:ℤ):ℝ) = δ*n := by rw [Int.cast_natCast]
  apply BlockSpectrum.transfer (J:=J) hh
  intro z hz
  have u := ScalarRepresentation.transfer ha hu s p hL hδ hper hk hj (S:=S) (z:=z)
  rw [he] at u
  exact u H h hz

theorem scalar_lattice (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ (C d D : ℝ), 0 < C ∧ 0 < d ∧ 0 < D ∧
      ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
      ∃ c > 0, |c-b| ≤ C*δ^(α+1) ∧
        (∀ n : ℕ, 0 < n → (Growing (density φ) (periodicWeak (density φ) α L (δ*n)) ↔
          δ*n < c)) ∧ ∀ n : ℤ, n ≠ 0 →
        ∃ S : RingSpace L →L[ℂ] RingSpace L, ScalarRepresentation φ α L (δ*n) S ∧
          BlockSpectrum S |δ*n| b c d D := by
  intro b
  obtain ⟨C,d,D,hC,hd,hD,h⟩ := graph_lattice ha hu s p
  refine ⟨C,d,D,hC,hd,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop (10*π)] with L hl hL
  intro δ hδ hper
  obtain ⟨c,hc,he,hg,ht⟩ := hl δ hδ hper
  refine ⟨c,hc,he,hg,fun n hn => ?_⟩
  have ht' := Int.natAbs_pos.mpr hn
  have hk : 0 < δ*(n.natAbs:ℝ) := by positivity
  obtain ⟨H,hh⟩ := ht _ ht'
  obtain ⟨S,hs⟩ := scalar_exists ha hu (by linarith [two_le_pi] : 10 < L)
    hδ hper s.thin p hk
  have hsp := hs.profile ha hu s p hL hδ hper ht' H hh
  have ha' : δ*(n.natAbs:ℝ) = |δ*n| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_mul,abs_of_pos hδ]
  rw [ha'] at hs hsp
  rcases lt_or_gt_of_ne (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr hn)) with h₁|h₁
  · exact ⟨-S,by simpa only [abs_of_neg h₁,neg_neg] using hs.neg,hsp.neg⟩
  exact ⟨S,by rwa [abs_of_pos h₁] at hs,hsp⟩

end GsqgSingular.Riesz
