/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueDifference
public import GsqgSingular.EarlyProfileBackground
public import GsqgSingular.EarlyProfileConcrete
public import GsqgSingular.EarlyProfileConstruct
public import GsqgSingular.EnergyUnique

@[expose] public section

/-!
# The slow equation on the full interval and on each prefix
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.BareGlue
open EarlyProfile (Spatial Transport affine background rightHandSide)
open EarlyEnergy (Cb)
open UniformDecay (time)
open MovingFrame

variable {α d S T t w ν q L : ℝ} {k : ℕ} {χ b a : ℝ → ℝ}
  {W : Path} {U V O : Velocity} {x : Point} {f : Field}
  {M : ℝ → Mat} {F : Frame S M}

theorem spatial_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → Point → E} (hv : Spatial S k h) (hT : T ≤ S) :
    Spatial T k h := by
  have hm : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  exact ⟨fun s hs => hv.1 s (hm hs),
    fun j hj => (hv.2 j hj).mono fun _ hz => ⟨hm hz.1,hz.2⟩⟩

theorem Track.restrict (h : Track S k W (time S W)) (ht : 0 < T) (hT : T ≤ S) :
    Track T k W (time T W) := by
  have hm : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  have h' : Track T k W (time S W) :=
    ⟨spatial_restrict h.1 hT,spatial_restrict h.2.1 hT,fun _ hs x =>
      (h.2.2 _ (hm hs) x).mono hm⟩
  exact h'.with_time ht

theorem transport_track (hv : Spatial S k V) (hg : Spatial S (k+1) W)
    (he : Transport S V W) : Track S k W (rightHandSide V W) := by
  have hs : Spatial S k (fun s x => fderiv ℝ (W s) x (V s x)) :=
    spatial_apply hg.deriv hv
  have hn := spatial_smul hs (c := fun _ => (-1:ℝ)) continuousOn_const
  refine ⟨hg,spatial_congr hn ?_,he⟩
  intro s _
  funext x
  simp only [rightHandSide,Pi.smul_apply,neg_one_smul]

theorem slow_track (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hχ : ContinuousOn χ (Icc 0 S)) (hb : ContinuousOn b (Icc 0 S))
    (hν : ContinuousOn a (Icc 0 S)) (ho : Spatial S k O)
    (hg : Spatial S (k+1) W)
    (he : Transport S (affine χ b + background α d a W O) W)
    (ht : 0 < T) (hT : T ≤ S) : Track T k W (time T W) := by
  have hr := (EarlyProfile.affine_regular hχ hb k).add
    (EarlyProfile.background_spatial ha hu hd hν hg ho)
  exact ((transport_track hr hg he).with_time (ht.trans_le hT)).restrict ht hT

theorem transport_rate (he : Transport S V W) (ht : 0 < T) (hT : T ≤ S)
    (hs : t ∈ Icc 0 T) (x : Point) :
    time T W t x = -(fderiv ℝ (W t) x (V t x)) := by
  have hm : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  exact ((he _ (hm hs) x).mono hm).derivWithin (uniqueDiffOn_Icc ht _ hs)

theorem slow_eq (he : Transport S (affine χ b + background α d a W O) W)
    (ht : 0 < T) (hT : T ≤ S) (hs : t ∈ Icc 0 T) (hν : ν = a t)
    (Y : Point → Point) (x : Point) :
    material α d ν (affine χ b t + Y) (W t) (time T W t) x =
      fderiv ℝ (W t) x (Y x-O t x) := by
  rw [material,Pi.add_apply,transport_rate he ht hT hs,advect,neg_add_eq_sub,← map_sub,hν]
  congr 1
  simp only [background,Pi.add_apply]
  abel

theorem derivative_active (hf : ∀ x, |x.2| ≤ 85/100 → f x = 1)
    (hg : ∀ x, 114/100 ≤ |x.2| → f x = 0)
    (hne : fderiv ℝ f x ≠ 0) : 80/100 ≤ |x.2| ∧ |x.2| ≤ 120/100 := by
  have hc := continuous_snd.abs.continuousAt (x := x)
  constructor
  · by_contra! h
    have he : f =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [hc.eventually (gt_mem_nhds
        (by linarith : |x.2| < 85/100))] with y hy
      exact hf y (le_of_lt hy)
    exact hne (by rw [he.fderiv_eq]; simp)
  · by_contra! h
    have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hc.eventually (lt_mem_nhds
        (by linarith : 114/100 < |x.2|))] with y hy
      exact hg y (le_of_lt hy)
    exact hne (by rw [he.fderiv_eq]; simp)

theorem derivative_price (hf : Cb 40 f q) {v : Point} (hv : ‖v‖ ≤ exp (-50000*L))
    (hL : 8 ≤ L) (hq : q ≤ exp L) : |fderiv ℝ f x v| ≤ exp (-49500*L) := by
  have h₁ : |fderiv ℝ f x (1,0)| ≤ q := by
    simpa only [GlobalEnergy.step_apply,one_mul,GlobalEnergy.axis] using!
      hf.one (by decide) false x
  have h₂ : |fderiv ℝ f x (0,1)| ≤ q := by
    simpa only [GlobalEnergy.step_apply,one_mul,GlobalEnergy.axis] using!
      hf.one (by decide) true x
  have hv₁ : |v.1| ≤ exp (-50000*L) := (norm_fst_le v).trans hv
  have hv₂ : |v.2| ≤ exp (-50000*L) := (norm_snd_le v).trans hv
  rw [EnergyUnique.gradient_components]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hv₁ h₁ (abs_nonneg _) (exp_pos _).le)
    (mul_le_mul hv₂ h₂ (abs_nonneg _) (exp_pos _).le)).trans ?_
  rw [← two_mul]
  have h₃ : 2 ≤ exp L := by linarith only [hL,add_one_le_exp L]
  refine (mul_le_mul h₃ (mul_le_mul_of_nonneg_left hq (exp_pos _).le)
    (mul_nonneg (exp_pos _).le hf.nonneg) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith only [hL])

theorem slow_source (he : Transport S (affine χ b + background α d a W O) W)
    (ht : 0 < T) (hT : T ≤ S) (hs : t ∈ Icc 0 T) (hν : ν = a t)
    {Y : Point → Point} (h₁ : ∀ z, |z.2| ≤ 85/100 → W t z = 1)
    (h₂ : ∀ z, 114/100 ≤ |z.2| → W t z = 0)
    (hW : Cb 40 (W t) q) (hL : 8 ≤ L) (hq : q ≤ exp L)
    (hV : 80/100 ≤ |x.2| ∧ |x.2| ≤ 120/100 → ‖Y x-O t x‖ ≤ exp (-50000*L)) :
    |material α d ν (affine χ b t + Y) (W t) (time T W t) x| ≤ exp (-49500*L) := by
  rw [slow_eq he ht hT hs hν]
  by_cases hz : fderiv ℝ (W t) x = 0
  · rw [hz]
    simpa using (exp_pos (-49500*L)).le
  exact derivative_price hW (hV (derivative_active h₁ h₂ hz)) hL hq

end GsqgSingular.BareGlue

