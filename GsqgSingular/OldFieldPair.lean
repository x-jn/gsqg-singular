/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPersistence
public import GsqgSingular.OldFieldH3
public import GsqgSingular.GlobalEnergyMargin
public import GsqgSingular.FirstProfileAssembly

@[expose] public section

/-!
# Two profiles transported by their common active velocity

The old layer and the remainder use precisely the inverse flow of the
same solution.  The exterior estimates hold simultaneously in all unit
frames, so choosing a frame continuously in time is allowed.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.OldField
open MovingFrame Stretch FirstProfile Synthesis TorusFlow

variable {α ρ ν δ D d R C S T t : ℝ} {u : Velocity} {θ : Path} {g f : Field}

theorem passive_restrict (h : TorusFlow.Regular S u) (h' : TorusFlow.Regular T u) (hT : T ≤ S)
    (ht : t ∈ Icc 0 T) (g : Field) : passive h' g t = passive h g t := by
  have hs : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  funext x
  obtain ⟨X,rfl,hX⟩ := exists_trajectory h (hs ht) x
  have hX' : Trajectory T u X := fun r hr => (hX r (hs hr)).mono hs
  exact (passive_trace h' g hX' ht).trans (passive_trace h g hX (hs ht)).symm

theorem passive_pair (hu : α ≤ 2) (h : Solves α (center (g+f)) S θ u)
    (hg : SmoothPeriodic g) (hf : SmoothPeriodic f) (ht : t ∈ Icc 0 S) :
    let G := passive (of_solves h) g t
    let F := passive (of_solves h) f t
    θ t = (fun x => G x + F x - mean (g+f)) ∧ u t = velocity α G + velocity α F := by
  intro G F
  have he : θ t = fun x => G x + F x - mean (g+f) := active_eq h ht
  have hG : SmoothPeriodic G := (passive_regular (of_solves h) h.velocitySmooth hg).slice ht
  have hF : SmoothPeriodic F := (passive_regular (of_solves h) h.velocitySmooth hf).slice ht
  have hreg := GlobalEnergy.add_reg hG hF
  refine ⟨he,?_⟩
  rw [← GlobalEnergy.velocity_sum_two hu hG hF]
  have hl := h.law _ ht
  rw [he] at hl
  exact FourierUnique.velocity_unique ((of_solves h).differentiable _ ht).continuous
    (velocity_smooth hu hreg).continuous (h.velocityPeriodic _ ht) (velocity_periodic _ _)
    hl (Shift.velocity_sub_const hreg.1.continuous (velocity_law hu hreg) _)

theorem single_layer (hρ : 0 < ρ) (hg : SmoothPeriodic g) (he : Function.Even g)
    (hb : ∀ x, |g x| ≤ ρ^α) (hp : ∀ x : Point, |x.2| ≤ ρ/4 → g x = g 0) :
    Layers α (ρ/2) ((2:ℝ)^α) {0} (fun _ => g) (fun _ => ρ/2) (fun _ => (2:ℝ)^α)
      (fun _ => ρ/2) (fun _ => (1,0)) := by
  refine ⟨half_pos hρ,by positivity,by simp,fun _ _ => le_rfl,
    fun _ _ => by norm_num [dot],fun _ _ => by linarith,fun _ _ => hg,fun _ _ => he,?_,?_⟩
  · intro _ _ x
    rw [← Real.mul_rpow (by norm_num) (by positivity),show 2*(ρ/2) = ρ by ring]
    exact hb x
  intro _ _ x hx
  apply hp
  simpa [transpose_apply,dot,J_apply,show ρ/2/2 = ρ/4 by ring] using hx.2

theorem single_realized (hδ : 0 < δ) (hρ : 0 < ρ) (hg : SmoothPeriodic g)
    (he : Function.Even g) (hb : ∀ x, |g x| ≤ ρ^α)
    (hp : ∀ x : Point, |x.2| ≤ ρ/4 → g x = g 0)
    (hf : SmoothPeriodic f) (he' : Function.Even f) (hν : ∀ x, |f x| ≤ ν*δ^α)
    (hbox : 4*δ*R ≤ ρ/2/4) (hs : (2:ℝ)^α*R^2*(δ/(ρ/2)) ≤ D^(-(α-1)/2))
    (hr : ν*d^(1-α) ≤ D^(-(α-1)/2)) {e : Point} (hu : dot e e = 1) :
    Realized α D d R (trial α δ d e (jac α g) {0} (fun _ => g) f) := by
  refine ⟨δ,ν,ρ/2,(2:ℝ)^α,e,jac α g,{0},fun _ => g,fun _ => ρ/2,fun _ => (2:ℝ)^α,
    fun _ => ρ/2,fun _ => (1,0),f,single_layer hρ hg he hb hp,hδ,hu,
    hf.1.continuous.measurable,hν,he',hbox,hs,hr,?_,rfl⟩
  simp [old,jac]

theorem realized_admissible (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D d R : ℝ}, 0 < D → 0 < d → d ≤ R →
      ∀ {V : Point → Point}, Realized α D d R V → Causal.Exterior.Admissible α D C d R V := by
  obtain ⟨C,hC,h⟩ := admissible ha hu
  refine ⟨C,hC,?_⟩
  intro D d R hD hd hdR V hv
  obtain ⟨δ,ν,ρ,H,e,M,S,g,r,b,l,o,f,hl,hδ,he,hf,hν,he',hbox,hs,hr,hm,rfl⟩ := hv
  exact h hl hD hd hdR hδ he hf hν he' hbox hs hr hm

/-- All fields are recovered from the unprojected, active solution.
Both plateau bounds are kept, including the short-scale one. -/
theorem pair_interval (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hg : SmoothPeriodic g) (he : Function.Even g) (hb : ∀ x, |g x| ≤ ρ^α)
    (hp : ∀ x : Point, |x.2| ≤ ρ/2 → g x = g 0)
    (hf : SmoothPeriodic f) (he' : Function.Even f) (hν : ∀ x, |f x| ≤ ν*δ^α)
    (hp' : ∀ x : Point, |x.2| ≤ δ/2 → f x = f 0)
    (hbox : 4*δ*R ≤ ρ/2/4) (hs : (2:ℝ)^α*R^2*(δ/(ρ/2)) ≤ D^(-(α-1)/2))
    (hr : ν*d^(1-α) ≤ D^(-(α-1)/2)) {m : ℝ} (hm : Hyperbolic m (jac α (g+f))) :
    Datum (center (g+f)) ∧
    ∃ (T : ℝ) (θ : Path) (u : Velocity) (h : Solves α (center (g+f)) T θ u),
      ∀ t ∈ Icc 0 T,
      let G := passive (of_solves h) g t
      let F := passive (of_solves h) f t
      θ t = (fun x => G x + F x - mean (g+f)) ∧
      u t = velocity α G + velocity α F ∧ u t 0 = 0 ∧
      Hyperbolic m (fderiv ℝ (u t) 0) ∧
      (∀ x : Point, |x.2| ≤ ρ/4 → G x = g 0) ∧
      (∀ x : Point, |x.2| ≤ δ/4 → F x = f 0) ∧
      ∀ e : Point, dot e e = 1 →
        Realized α D d R (trial α δ d e (jac α G) {0} (fun _ => G) F) := by
  have hgf := GlobalEnergy.add_reg hg hf
  have hd := centered_datum hgf
  obtain ⟨S,θ,u,h⟩ := Lifetime.initial_existence (uniformDuration ha hu.le) hd.regular
  have hm' : Hyperbolic m (fderiv ℝ (u 0) 0) := by
    rw [velocity_initial hu.le h hgf]
    exact hm
  obtain ⟨A,hA,h₀⟩ := short_hyperbolic h hm'
  obtain ⟨B,hB,h₁⟩ := passive_short_plateau (of_solves h) hρ hp
  obtain ⟨L,hL,h₂⟩ := passive_short_plateau (of_solves h) hδ hp'
  let T := min A (min B L)
  have hTa : T ≤ A := min_le_left _ _
  have hTb : T ≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have hTl : T ≤ L := (min_le_right _ _).trans (min_le_right _ _)
  have hTs := hTa.trans hA.2
  have hT : 0 < T := lt_min hA.1 (lt_min hB.1 hL.1)
  have h' := Lifetime.restrict h hT hTs
  have he₀ (x : Point) : center (g+f) (-x) = center (g+f) x := by
    simp only [center,Pi.add_apply,he x,he' x]
  refine ⟨hd,T,θ,u,h',?_⟩
  intro t ht G F
  have hG : SmoothPeriodic G := (passive_regular (of_solves h') h'.velocitySmooth hg).slice ht
  have hF : SmoothPeriodic F := (passive_regular (of_solves h') h'.velocitySmooth hf).slice ht
  have hPG (x : Point) (hx : |x.2| ≤ ρ/4) : G x = g 0 := by
    exact (congrFun (passive_restrict (of_solves h) (of_solves h') hTs ht g) x).trans
      (h₁ _ (Icc_subset_Icc_right hTb ht) x hx)
  have hPF (x : Point) (hx : |x.2| ≤ δ/4) : F x = f 0 := by
    exact (congrFun (passive_restrict (of_solves h) (of_solves h') hTs ht f) x).trans
      (h₂ _ (Icc_subset_Icc_right hTl ht) x hx)
  have hvel := (FlowReflection.symmetry ha hu.le h' he₀ ht 0).2
  rw [neg_zero] at hvel
  obtain ⟨hsum,hu'⟩ := passive_pair hu.le h' hg hf ht
  refine ⟨hsum,hu',neg_eq_self.mp hvel.symm,h₀ _ (Icc_subset_Icc_right hTa ht),hPG,hPF,?_⟩
  intro e hee
  exact single_realized hδ hρ hG (FlowReflection.passive_even ha hu.le h' he₀ he ht)
    (fun x => hb (back (of_solves h') t x)) (fun x hx => (hPG x hx).trans (hPG 0 (by simp; positivity)).symm)
    hF (FlowReflection.passive_even ha hu.le h' he₀ he' ht)
    (fun x => hν (back (of_solves h') t x)) hbox hs hr hee

end GsqgSingular.OldField
end
