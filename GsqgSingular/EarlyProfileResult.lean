/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileFixed
public import GsqgSingular.EarlyProfileDifference

@[expose] public section

/-!
# Symmetry and the regularized difference equation

The choice of profile is independent of the requested differentiability
order. Reflection is preserved by each iterate starting at zero.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff

namespace GsqgSingular.EarlyProfile

variable {S : ℝ} {K N J G : ℝ≥0} {ξ : ℝ → ℝ} {k : Point → Point} {d : Input}
  {m : ℕ} {b Y : Velocity} {g : Field} {v : Velocity}

theorem Transport.constant_path {W : Path} {X : ℝ → Point}
    (hw : Transport S v W) (hs : Spatial S (m+1) W)
    (hX : TorusFlow.Trajectory S v X) {t r : ℝ} (ht : t ∈ Icc 0 S) (hr : r ∈ Icc 0 S) :
    W t (X t) = W r (X r) := by
  have hd (s) (hmem : s ∈ Icc 0 S) :
      HasDerivWithinAt (fun q => W q (X q)) 0 (Icc 0 S) s := by
    simpa only [sub_add_cancel, add_neg_cancel] using!
      (spatial_increment hs hX hmem).fun_add (hw s hmem (X s))
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun q => W q (X q)) (f' := fun _ => (0 : ℝ))
    (C := 0) hd (by simp) hr ht
  simpa [sub_eq_zero] using he

namespace Bounds

theorem profile_even (h : Bounds S K N J G ξ k d)
    (hv : ∀ s ∈ Icc 0 S, ∀ x, d.V s (-x) = -d.V s x)
    (hξ : ∀ x, ξ (-x) = ξ x) (hk : ∀ x, k (-x) = -k x)
    (hb : ∀ s ∈ Icc 0 S, ∀ x, d.Wb s (-x) = d.Wb s x)
    (hg : ∀ x, d.g (-x) = d.g x) {s : ℝ} (_hs : s ∈ Icc 0 S) (x : Point) :
    h.profile s (-x) = h.profile s x := by
  let σ := weight S K N J G k
  let f (n : ℕ) := h.iterateMap^[n] (0 : Trial S)
  have he (n : ℕ) (a : Icc 0 S) (y : Point) : f n (a,-y) = f n (a,y) := by
    induction n generalizing a y with
    | zero => rfl
    | succ n ih =>
      let W := decode h.time σ (f n)
      have had : Admissible S W := decode_admissible _ _ _
      have ho : ∀ r ∈ Icc 0 S, ∀ z, velocity d.V d.ν ξ k d.Wb W r (-z) =
          -velocity d.V d.ν ξ k d.Wb W r z := by
        intro r hr z
        have hw (p : Point) : (W r - d.Wb r) (-p) = (W r - d.Wb r) p := by
          simp only [Pi.sub_apply, W, decode, ih, hb r hr]
        have hc : conv k (W r - d.Wb r) (-z) = -conv k (W r - d.Wb r) z :=
          smear_odd hk hw z
        simp only [velocity, hv r hr, Prod.fst_neg, hξ, hc, smul_neg, neg_add]
      have hh : h.step (f n) a (-y) = h.step (f n) a y :=
        (h.velocity_drift had).pull_even h.time ho hg a y
      simp only [f, Function.iterate_succ_apply']
      exact congrArg (fun z => Real.exp (-(σ * (S-a))) * z) hh
  have ht : Tendsto f atTop (𝓝 h.weighted) := h.contracting.tendsto_iterate_fixedPoint 0
  have heval (z : Icc 0 S × Point) : Tendsto (fun n => f n z) atTop (𝓝 (h.weighted z)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const z).continuous.tendsto _).comp ht
  have hf (a : Icc 0 S) : h.weighted (a,-x) = h.weighted (a,x) :=
    tendsto_nhds_unique (heval _) ((heval (a,x)).congr'
      (Eventually.of_forall fun n => (he n a x).symm))
  unfold profile decode
  rw [hf]

/-- Uniqueness on the closed time interval at the level of the actual
transport equation. Only one spatial derivative of the competitor is used. -/
theorem profile_unique (h : Bounds S K N J G ξ k d) {W : Path} (hw : Admissible S W)
    (hreg : Spatial S (m+1) W) (ht : Transport S (velocity d.V d.ν ξ k d.Wb W) W)
    (hg : W S = d.g) : EqOn W h.profile (Icc 0 S) := by
  let σ := weight S K N J G k
  have hp : 0 ≤ σ := (weight_pos S K N J G k).le
  let f := encode σ hp hw
  have hd (r : ℝ) (hr : r ∈ Icc 0 S) : decode h.time σ f r = W r :=
    decode_encode h.time σ hp hw hr
  have he (a : Icc 0 S) (x : Point) : h.step f a x = W a x := by
    let hv := h.velocity_drift (decode_admissible h.time σ f)
    let X := hv.path a x
    have hX : TorusFlow.Trajectory S (velocity d.V d.ν ξ k d.Wb W) X := by
      intro r hr
      have hd' := hv.path_solves a x r hr
      simp only [velocity,hd r hr] at hd'
      exact hd'
    have hm := ht.constant_path hreg hX (right_mem_Icc.mpr h.time) a.property
    rw [hg, show X a = x from hv.path_start a x] at hm
    exact (hv.pull_apply h.time d.g a.property x).trans hm
  have hf : Function.IsFixedPt h.iterateMap f := by
    apply BoundedContinuousFunction.ext
    rintro ⟨a,x⟩
    exact congrArg (fun z => Real.exp (-(σ * (S-a))) * z) (he a x)
  have heq : f = h.weighted := h.contracting.fixedPoint_unique hf
  intro s hs
  exact (hd s hs).symm.trans (congrArg (fun z => decode h.time σ z s) heq)

theorem difference (h : Bounds S K N J G ξ k d)
    (hv : Spatial S (m+1) d.V) (hξ : ContDiff ℝ (m+1 : ℕ) ξ)
    (hg : ContDiff ℝ (m+1 : ℕ) d.g)
    (hb : Transport S b d.Wb) (hwb : Spatial S (m+1) d.Wb)
    (he : ∀ s ∈ Icc 0 S, ∀ x, d.V s x = b s x + Y s x) :
    Difference S (velocity d.V d.ν ξ k d.Wb h.profile)
      (forcing Y d.ν ξ k (h.profile-d.Wb)) d.Wb (h.profile-d.Wb) := by
  refine (h.profile_transport hv hξ hg).difference hb (h.profile_spatial hv hξ hg) hwb ?_
  intro s hs x
  rw [velocity, he s hs, add_assoc]
  rfl

/-- Data available for differentiating the weighted integrals before
using any estimate independent of the kernel radius. -/
theorem regular_difference (h : Bounds S K N J G ξ k d)
    (hv : Spatial S (m+1) d.V) (hξ : ContDiff ℝ (m+1 : ℕ) ξ)
    (hg : ContDiff ℝ (m+1 : ℕ) d.g)
    (hb : Transport S b d.Wb) (hwb : Spatial S (m+1) d.Wb)
    (he : ∀ s ∈ Icc 0 S, ∀ x, d.V s x = b s x + Y s x)
    (hY : Spatial S m Y)
    {R H : ℝ} (hjoin : ∀ x, R < |x.1| → d.g x = d.Wb S x)
    (hgt : ∀ x, H < |x.2| → d.g x = 0)
    (hy : ∀ s ∈ Icc 0 S, ∀ x, R < |x.1| → Y s x = 0)
    (hc : ∀ r, R < |r| → ξ r = 0)
    (hbt : ∀ s ∈ Icc 0 S, ∀ x, H < |x.2| → d.Wb s x = 0) :
    let u := h.profile - d.Wb
    let v := velocity d.V d.ν ξ k d.Wb h.profile
    let F := forcing Y d.ν ξ k u
    Difference S v F d.Wb u ∧ Spatial S (m+1) u ∧
      Spatial S m (source v F d.Wb u) ∧ CompactSlab S u := by
  have hd := h.difference hv hξ hg hb hwb he
  have hu := (h.profile_spatial hv hξ hg).sub hwb
  have hv' := h.spatial_velocity h.admissible hv hξ
  have hf := h.spatial_forcing h.admissible hY (hξ.of_le (by exact_mod_cast Nat.le_succ m))
  refine ⟨hd,hu,hu.source hv'.lower hwb hf,hd.compactSlab_forcing hu
    (h.velocity_drift h.admissible) ?_ hy hc hbt⟩
  intro x hx
  change h.profile S x - d.Wb S x ≠ 0 at hx
  rw [h.profile_terminal] at hx
  constructor
  · exact abs_le.mp (le_of_not_gt fun hr => hx (sub_eq_zero.mpr (hjoin x hr)))
  · exact abs_le.mp (le_of_not_gt fun hh => hx (by
      rw [hgt x hh,hbt S (right_mem_Icc.mpr h.time) x hh,sub_self]))

end Bounds

end GsqgSingular.EarlyProfile

