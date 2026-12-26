/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitFinal
public import GsqgSingular.StripLimitFlat
public import GsqgSingular.StripLimitMatrix

@[expose] public section

/-!
# The finite-row reduction including the physical singularity orders

All conclusions refer to the same initial datum and the same solution.
The assumptions are on the true finite rows and their component strips.
The stage version derives the stretch conditions directly from the
admissible frames.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale

variable {α b first c C r R γ Γ A : ℝ} {g : Rows} {q : Profile}
variable {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}

/-- The conclusion of the reduction, with a fixed row sequence and
the convergence of a subsequence of its actual initial data. -/
def SingularLimit (α S : ℝ) (f : ℕ → Smooth) (θ : ℕ → Path) : Prop :=
    ∃ (f₀ : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      BlowupAt α S (center f₀.val) ∧
      ∃ χ v, Maximal α (center f₀.val) χ v ∧ Diverges α χ S ∧
        ∃ (A : ℝ → ℝ) (M : ℝ) (B : ℝ → ℝ) (z : Field),
          VelocityTrace S v (Ioo 0 1) M B ∧
          ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly χ z (𝓝[<] S) ∧
          TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] S) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ x y,
            dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
            SmoothTrace.SeminormLimit S γ (fun t => gradient (χ t)) (gradient z)) ∧
          TendstoUniformly (fun n x => θ (φ n) S x - mean f₀.val) z atTop ∧
          (∀ x, z x ≤ z 0) ∧ ¬ CriticalAtZero α z ∧
          VelocityLaw α z (v S) ∧
          (∀ x, HasDerivWithinAt (fun t => closeScalar S χ z t x)
            (-(fderiv ℝ z x (v S x))) (Iic S) S) ∧
          (∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v S) W) ∧
          DivergesAtZero α S χ v ∧
          Orders α S χ ∧ PhysicalOrders S v ∧
          FlatMaximum S χ ∧ (∀ t ∈ Ico 0 S, χ t 0 = center f₀.val 0) ∧
          z 0 = center f₀.val 0 ∧ MatrixOrders S v

theorem from_lengths_ordered (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n))
    (hi : BoundedJets f)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hq : Geometry b first r R g q) :
    SingularLimit α (T b) f θ := by
  have hT := T_pos b
  obtain ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd, A', M, B, z, hvel, hz, pz,
    h₀, h₁, hh, hsem, hclosed, hmax, hcrit, hl, ht, hn, hlocal⟩ :=
    from_lengths_endpoint hα hu (by linarith : 0 < b) hc hC hf hr hR hs he hg hi hp hj
      (fun n i h => (hq n i h _ (right_mem_Icc.mpr hT.le)).1)
  have ho := actual_order hα hu hb hf hr hR hγ hΓ hA hs he hg hw hq hφ hlim hm hbl.2.2.1
  have hsol (s : ℝ) (h : 0 < s) (hst : s < T b) : Solves α (center f₀.val) s χ v :=
    hm.solves s h (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hst).trans_eq hbl.2.2.1.symm)
  have hflat := flat_maximum hα hu.le hf hr hs he hg hq hlim hm hbl.2.2.1
  have hphysical := ho.physical hα hu.le hT hsol
  exact ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd, A', M, B, z, hvel, hz, pz,
    h₀, h₁, hh, hsem, hclosed, hmax, hcrit, hl, ht, hn, hlocal,
    ho, hphysical, hflat,
    fun _ h => hflat.value hsol h, hflat.terminal_value hT hsol h₀,
    hphysical.matrix hα hu hT hsol (by
      filter_upwards [Ico_mem_nhdsLT hT] with t ht
      exact (hflat t ht).1)⟩

open FrameChain

def stageRows {b : ℝ} (Y : ℕ → ℕ → Stage b) : Rows := fun n => lengths (Y n)

/-- The strain condition in an admissible stage is differentiated in
physical time. No separate estimate on the rate windows is required. -/
theorem from_stages {Y : ℕ → ℕ → Stage b} {d : WaveBounds} {c₀ : ℝ}
    (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b) (hc : 0 < c) (hC : 1 ≤ C)
    (hf : 0 < first) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A)
    (hl : laws d α b c C A c₀)
    (hy : ∀ n i, i ≤ n → (Y n i).admissible c C A i)
    (hsucc : ∀ n i, i+1 ≤ n →
      follows b (budget d c₀ C) i (Y n i).F.g (Y n (i+1)).F.g)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first (stageRows Y)) q θ)
    (hi : ∀ m, ScaledJets b first (stageRows Y) q {0} m)
    (hp : ScaledJets b first (stageRows Y) q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first (stageRows Y) q (Icc 0 (T b)) m)
    (hq : Geometry b first r R (stageRows Y) q) :
    SingularLimit α (T b) f θ := by
  have hg (n : ℕ) : Growth b c (budget d c₀ C) n (stageRows Y n) :=
    growth hl (hy n) (hsucc n)
  have hi' := (initial (by linarith : 0 < b) (zero_lt_one.trans hα) hc
    (budget_pos hC) hf hg hi).bounded hs he
  exact from_lengths_ordered hα hu hb hc (budget_pos (d := d) (c₀ := c₀) hC) hf hr hR
    hc (zero_lt_one.trans_le hC) hA hs he
    hg (fun n => endStretch_of_stages (hy n)) hi' hp hj hq

end GsqgSingular.StripLimit
