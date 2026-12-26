/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldBase
public import GsqgSingular.OldFieldH3

@[expose] public section

/-!
# Nonconstant realizations of the exterior estimates

For every allowed exponent one can take an arbitrarily thin periodic
layer with positive central shear. Both the old field and the younger
scalar in this example come from smooth, nonconstant periodic data.
The construction checks the local estimates and makes no dynamical
assertion.
-/

noncomputable section
open Set Real
namespace GsqgSingular.OldField
open GraphLevel FirstProfile MovingFrame Stretch

variable {α e R₀ : ℝ} {φ : ℝ → ℝ}

theorem active_layer (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (hR₀ : 0 < R₀) :
    ∃ ρ ∈ Ioc 0 R₀, ∃ g : Field,
      Layers α ρ 1 {0} (fun _ => g) (fun _ => ρ) (fun _ => 1)
        (fun _ => ρ) (fun _ => (1,0)) ∧
      g 0 = ρ^α ∧ g (0,ρ*(5/4)) = 0 ∧
      β₀ α (strip φ)/2 ≤ (entries (jac α g)).b := by
  have A : Admissible e (Icc (-(1:ℝ)) 0) (signedDensity φ) 0 :=
    admissible_of_bump hp he he' contDiffOn_const (by intro w _; norm_num [Pi.zero_def])
  have hn := normalized hp he'
  have hs := strip_shear hp he'
  have hb := shear_positive ha hu hp he' he
  obtain ⟨C,_,hc⟩ := central_error ha hu zero_le_one
  obtain ⟨_,P,ρ,hP,hρ,hρ',hper,_,hcost,hthin⟩ := large_cell ha zero_lt_one (half_pos hb)
    (Real.rpow_pos_of_pos hR₀ (α-1)) C 1
  rw [mul_one] at hthin
  have hρ₀ := (Real.rpow_le_rpow_iff hρ.le hR₀.le (sub_pos.mpr ha)).mp hthin
  have hP₀ : 0 < P := by linarith only [hP]
  have hP' : 5 < P := by
    linarith only [mul_le_of_le_one_left hP₀.le hρ',hper,Real.pi_gt_three]
  have hw : 5/2 < P := by linarith only [hP']
  let f := flat hP₀ ρ (signedDensity φ)
  let g := ρ^α • f
  have hreg : SmoothPeriodic f :=
    flat_regular hP₀ hw hρ hper zero_lt_one A hn (signedDensity_smooth hp)
  have hbound := strip_bound hP₀ ρ hp he'
  have hpt (z : Point) (hz : |z.2| ≤ ρ/2) : f z = 1 :=
    flat_shape hP₀ hw hρ hper zero_lt_one A hn z (by linarith only [hz,hρ])
  have h0 : g 0 = ρ^α := by
    rw [show g 0 = ρ^α*f 0 by rfl,hpt 0 (by simp; positivity),mul_one]
  have hg : Function.Even g := by
    have hf := scalar_even hP₀ hw zero_lt_one A hn (left_mem_Icc.mpr zero_le_one)
      (fun _ _ _ => by simp) 1 ρ
    rw [flat_scalar] at hf
    exact fun z => congrArg (ρ^α * ·) (hf z)
  refine ⟨ρ,⟨hρ,hρ₀⟩,g,?_,h0,?_,?_⟩
  · refine ⟨hρ,zero_le_one,by simp,fun _ _ => le_rfl,fun _ _ => by norm_num [dot],
      fun _ _ => by linarith only [hρ],fun _ _ => GlobalEnergy.smul_reg hreg _,
      fun _ _ => hg,?_,?_⟩
    · intro j _ z
      change |ρ^α * f z| ≤ 1 * ρ^α
      rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hρ _),one_mul]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hρ.le _) (hbound _)
    intro j _ z hz
    have hy : |z.2| ≤ ρ/2 := by
      simpa [transpose_apply,dot,J_apply] using hz.2
    change ρ^α * f z = g 0
    rw [hpt z hy,h0,mul_one]
  · have hz : ‖((0,5/4) : Point)‖ ≤ P/4 := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      norm_num
      linarith only [hP']
    have ht := strip_match hP₀ hρ hp he' _ hz
    have heq : f (0,ρ*(5/4)) = 0 := by
      rw [← show ρ • ((0,5/4) : Point) = (0,ρ*(5/4)) by ext <;> simp]
      exact ht.trans (hp.outer_zero he' (y := 5/4) (by rw [abs_of_pos (by norm_num)]; linarith))
    rw [show g (0,ρ*(5/4)) = ρ^α * f (0,ρ*(5/4)) by rfl,heq,mul_zero]
  have hh := hc hP hρ hreg hbound hs.toUniform (strip_flat hp he') (strip_match hP₀ hρ hp he')
  have h : |(entries (jac α g)).b - β₀ α (strip φ)| ≤ β₀ α (strip φ)/2 :=
    (EarlyStretch.box_of_norm (hh.trans hcost)).b
  linarith only [(abs_le.mp h).1]


theorem active_trial (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D d R : ℝ}, 0 < D → 0 < d → d ≤ R →
      ∃ (ρ δ : ℝ) (g f : Field),
        0 < δ ∧ 4*δ*R ≤ ρ/4 ∧
        SmoothPeriodic g ∧ SmoothPeriodic f ∧
        g 0 ≠ g (0,ρ*(5/4)) ∧ f 0 ≠ f (0,ρ*(5/4)) ∧
        0 < (entries (jac α g)).b ∧
        let V := trial α δ d (1,0) (jac α g) {0} (fun _ => g) f
        Realized α D d R V ∧ Causal.Exterior.Admissible α D C d R V := by
  obtain ⟨C,hC,hfix⟩ := admissible ha hu
  obtain ⟨φ,hp⟩ := Band.bump_exists (by norm_num : (0:ℝ) < 1/10)
  have he : (0:ℝ) < 1/10 := by norm_num
  obtain ⟨ρ,hρ,g,hl,h₀,hg,hβ⟩ := active_layer ha hu hp he le_rfl zero_lt_one
  have hi : 0 ∈ ({0} : Finset ℕ) := by simp
  have hreg := hl.regular 0 hi
  have hp₀ := hρ.1
  have hpow := Real.rpow_pos_of_pos hp₀ α
  have hne : g 0 ≠ g (0,ρ*(5/4)) := by rw [h₀,hg]; exact hpow.ne'
  refine ⟨C,hC,?_⟩
  intro D d R hD hd hdR
  have hR := hd.trans_le hdR
  let τ := D^(-(α-1)/2)
  have ht : 0 < τ := Real.rpow_pos_of_pos hD _
  let δ := min (ρ/(16*R)) ((τ*ρ)/R^2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hbox : 4*δ*R ≤ ρ/4 := by
    have h : δ ≤ ρ/(16*R) := min_le_left _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 16*R)).mp h]
  have hs : 1*R^2*(δ/ρ) ≤ τ := by
    rw [one_mul,← mul_div_assoc,div_le_iff₀ hp₀,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < R^2)).mp (min_le_right _ _)
  let ν := τ / d^(1-α)
  have hn : 0 < ν := div_pos ht (Real.rpow_pos_of_pos hd _)
  have hd' : ν*d^(1-α) ≤ τ := (div_mul_cancel₀ τ (Real.rpow_pos_of_pos hd _).ne').le
  let a := ν * δ^α / ρ^α
  have ha' : 0 < a := div_pos (by positivity) hpow
  let f := a • g
  have hf := GlobalEnergy.smul_reg hreg a
  have hval (y : Point) : |f y| ≤ ν*δ^α := by
    change |a*g y| ≤ _
    rw [abs_mul,abs_of_pos ha']
    have h : |g y| ≤ ρ^α := by simpa only [one_mul] using hl.amplitude 0 hi y
    exact (mul_le_mul_of_nonneg_left h ha'.le).trans_eq
      (div_mul_cancel₀ _ hpow.ne')
  have heven (y : Point) : f (-y) = f y := congrArg (a * ·) (hl.even 0 hi y)
  have hn' : f 0 ≠ f (0,ρ*(5/4)) := by
    change a*g 0 ≠ a*g (0,ρ*(5/4))
    exact fun h => hne (mul_left_cancel₀ ha'.ne' h)
  have hm : fderiv ℝ (old α {0} (fun _ => g)) 0 = jac α g := by simp [old,jac]
  have hunit : dot (1,0) (1,0) = 1 := by norm_num [dot]
  have hmeas : Measurable f := hf.1.continuous.measurable
  refine ⟨ρ,δ,g,f,hδ,hbox,hreg,hf,hne,hn',
    (half_pos (shear_positive ha hu hp le_rfl he)).trans_le hβ,?_⟩
  exact ⟨⟨δ,ν,ρ,1,(1,0),jac α g,{0},fun _ => g,fun _ => ρ,fun _ => 1,fun _ => ρ,
    fun _ => (1,0),f,hl,hδ,hunit,hmeas,hval,heven,hbox,hs,hd',hm,rfl⟩,
    hfix hl hD hd hdR hδ hunit hmeas hval heven hbox hs hd' hm⟩

end GsqgSingular.OldField
end
