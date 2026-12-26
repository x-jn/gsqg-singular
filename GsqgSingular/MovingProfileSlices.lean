/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJets
public import GsqgSingular.MovingProfileJoin
public import GsqgSingular.EarlyProfileSupport
public import GsqgSingular.TrialInitialReady

@[expose] public section

/-!
# Profile margins and initial bounds

The gluing estimates require only range, parity, differentiability
and the two margins furnished by the characteristic construction.
The trial jets use unscaled derivative bounds before mollification.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open EarlyEnergy (Cb)
open TrialInitial (High Bounded)
open StripMollify (Slice)
open StripTimes (epsilon)
open OldField (strip)

variable {k m : ℕ} {a t B C D E l L : ℝ} {J H : ℕ → ℝ} {f g : Field}
  {W Wb : Path} {φ : ℝ → ℝ}

theorem early_slice (hw : EarlyProfile.Admissible a W) (hs : EarlyProfile.Spatial a (m+1) W)
    (he : ∀ t ∈ Icc 0 a, ∀ z, W t (-z) = W t z)
    (hm : ∀ t ∈ Icc 0 a, EarlyProfile.Margins (W t)) (ht : t ∈ Icc 0 a) :
    Slice (W t) :=
  ⟨(hs.1 _ ht).of_le (by simp),he _ ht,hw.range _ ht,
    fun x hx => (hm _ ht).1 x (by linarith),
    fun x hx => (hm _ ht).2 x (by linarith)⟩

theorem cb_lower (hf : Cb m f B) (hk : k ≤ m) : Cb k f B :=
  ⟨hf.reg.of_le (by exact_mod_cast hk),hf.nonneg,fun w hw => hf.bound _ (hw.trans hk)⟩

theorem initial_bound (hf : Cb m (f-g) B) (hg : Cb m g C) (hk : k ≤ m)
    (hB : B ≤ 1) (hC : C ≤ D) (hJ : ∀ i ≤ k, 2^i * (1+D) ≤ J i) :
    Bounded k f J :=
  bounded_sum (cb_lower hf hk) (cb_lower hg hk)
    (fun i hi => (mul_le_mul_of_nonneg_left (add_le_add hB hC)
      (by positivity : 0 ≤ (2:ℝ)^i)).trans (hJ i hi))

theorem high_of_cb (hJ : ∀ i, 2^i * (1+D) ≤ J i)
    (hf : ∀ k, H k ≤ L → Cb k (f-g) 1)
    (hg : ∀ k, H k ≤ L → Cb k g D) : High L H J f :=
  fun k hk => bounded_sum (hf k hk) (hg k hk) (fun i _ => hJ i)

theorem starting_jet (hW : ∀ t ∈ Icc 0 a, Cb m ((W-Wb) t) 1)
    (hb : ∀ t ∈ Icc 0 a, Cb m (Wb t) D) (ha : 0 ≤ a)
    (hm : 9 ≤ m) (hJ : ∀ i ≤ 9, 2^i * (1+D) ≤ J i) :
    Bounded 9 (W 0) J :=
  initial_bound (f := W 0) (g := Wb 0) (hW _ (left_mem_Icc.mpr ha))
    (hb _ (left_mem_Icc.mpr ha)) hm le_rfl le_rfl hJ

theorem early_gradient (hW : ∀ t ∈ Icc 0 a, Cb m ((W-Wb) t) 1)
    (hb : ∀ t ∈ Icc 0 a, Cb m (Wb t) D) (hm : 1 ≤ m)
    (ht : t ∈ Icc 0 a) (x : Point) : ‖fderiv ℝ (W t) x‖ ≤ 2*(1+D) :=
  gradient_sum (f := W t) (g := Wb t) (hW _ ht) (hb _ ht) hm x

theorem early_difference (hW : ∀ t ∈ Icc 0 a, Cb m ((W-Wb) t) (epsilon l ^ 2))
    (hb : ∀ t ∈ Icc 0 a, ∀ z : Point, |z.1| ≤ D → |Wb t z-strip φ z| ≤ E*epsilon l^2)
    (ht : t ∈ Icc 0 a) (x : Point) (hx : |x.1| ≤ D) :
    |W t x-strip φ x| ≤ (1+E)*epsilon l^2 := by
  have hh : |W t x-Wb t x| ≤ epsilon l^2 := (hW _ ht).val x
  rw [show W t x-strip φ x = (W t x-Wb t x)+(Wb t x-strip φ x) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hh (hb _ ht x hx)).trans_eq (by ring))

end GsqgSingular.MovingProfile
end
