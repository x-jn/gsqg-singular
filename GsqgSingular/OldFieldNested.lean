/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPair

@[expose] public section

/-!
# Nested active waves on a short common interval

The two wavelengths are fitted separately to the same torus.  The
younger physical amplitude is ν δ^α.  Its rate ν can be specified before
choosing the widths if d is chosen to keep the exterior tail small.
-/

noncomputable section
open Set
namespace GsqgSingular.OldField
open MovingFrame Stretch FirstProfile Synthesis TorusFlow

variable {α ν m D R E ρ : ℝ} {g f : Field}

theorem add_hyperbolic (ha : 1 < α) (hu : α < 2)
    (hg : SmoothPeriodic g) (he : Function.Even g)
    (hf : SmoothPeriodic f) (he' : Function.Even f) (hn : 0 < ν)
    (hb : 0 < (entries (jac α g)).b) (hc : 0 < (entries (jac α g)).c)
    (hb' : 0 < (entries (jac α f)).b) (hc' : 0 < (entries (jac α f)).c)
    (hm : m ≤ (entries (jac α f)).b * (entries (jac α f)).c) :
    Hyperbolic (ν^2*m) (jac α (g+ν • f)) := by
  let A := entries (jac α (g+ν • f))
  let B := entries (jac α f)
  have ht : A.a + A.d = 0 :=
    (solenoidal_velocity ha hu (GlobalEnergy.add_reg hg (GlobalEnergy.smul_reg hf ν))
      (fun x => by simp only [Pi.add_apply,Pi.smul_apply,he x,he' x])).trace 0
  have hb₀ : ν*B.b < A.b := by
    unfold A
    rw [jac_add hu.le hg (GlobalEnergy.smul_reg hf ν),jac_smul hu.le hf]
    exact lt_add_of_pos_left _ hb
  have hc₀ : ν*B.c < A.c := by
    unfold A
    rw [jac_add hu.le hg (GlobalEnergy.smul_reg hf ν),jac_smul hu.le hf]
    exact lt_add_of_pos_left _ hc
  have hb₁ := (mul_pos hn hb').trans hb₀
  have hc₁ := (mul_pos hn hc').trans hc₀
  have hbound : ν^2*m < A.b*A.c := by
    calc
      ν^2*m ≤ ν^2*(B.b*B.c) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = ν*B.b*(ν*B.c) := by ring
      _ < A.b*A.c := mul_lt_mul_of_pos_right hb₀ (mul_pos hn hc') |>.trans
        (mul_lt_mul_of_pos_left hc₀ hb₁)
  refine ⟨hb₁,hc₁,hbound,?_⟩
  change A.a*A.d - A.b*A.c < -(ν^2*m)
  rw [show A.d = -A.a by linarith only [ht]]
  linarith only [sq_nonneg A.a,hbound]

theorem inner_width (hD : 0 < D) (hρ : 0 < ρ) (hR : 0 < R) (hE : 0 < E) (α : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ δ ∈ Ioc 0 L, δ ≤ E*ρ ∧ 4*δ*R ≤ ρ/2/4 ∧
      (2:ℝ)^α*R^2*(δ/(ρ/2)) ≤ D^(-(α-1)/2) := by
  let H := (2:ℝ)^α*R^2
  let τ := D^(-(α-1)/2)
  have hH : 0 < H := by unfold H; positivity
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨min (E*ρ) (min (ρ/(32*R)) (τ*(ρ/2)/H)),by positivity,?_⟩
  intro δ hδ
  obtain ⟨he,h⟩ := le_min_iff.mp hδ.2
  obtain ⟨hb,hs⟩ := le_min_iff.mp h
  refine ⟨he,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity : 0 < 32*R)).mp hb]
  change H*(δ/(ρ/2)) ≤ τ
  rw [← mul_div_assoc,div_le_iff₀ (half_pos hρ),mul_comm H]
  exact (le_div_iff₀ hH).mp hs

/-- A fixed selected branch realizes the H3 estimate in all frames along
a common classical solution with a hyperbolic central stagnation point.
The interval length is positive and may depend on both cell sizes. -/
theorem nested_episode (ha : 1 < α) (hu : α < 2) :
    ∃ (C e μ₀ η c : ℝ) (φ : ℝ → ℝ),
      0 < C ∧ 0 < e ∧ 0 < μ₀ ∧ 0 < η ∧ 0 < c ∧ Band.Bump e φ ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ (k : ℝ) (w : ℝ → ℂ), 0 < k ∧ Band.SmoothWave e φ (α-1) k μ w ∧
      ∀ r ∈ Ioc 0 η, ∀ {D d R ν E : ℝ}, 0 < D → 0 < d → d ≤ R → 0 < ν →
      ν*d^(1-α) ≤ D^(-(α-1)/2) → 0 < E →
      ∃ ρ ∈ Ioc 0 E, ∃ δ ∈ Ioc 0 (E*ρ), ∃ (g f : Field),
      SmoothPeriodic g ∧ SmoothPeriodic f ∧
      (∀ z : Point, ‖z‖ ≤ 1 → g (ρ • z) = ρ^α*sheet φ k w r z) ∧
      (∀ z : Point, ‖z‖ ≤ 1 → f (δ • z) = ν*(δ^α*sheet φ k w r z)) ∧
      0 < (entries (jac α g)).b ∧ 0 < (entries (jac α f)).c ∧
      Datum (center (g+f)) ∧
      ∃ (T : ℝ) (θ : Path) (u : Velocity) (h : Solves α (center (g+f)) T θ u),
        ∀ t ∈ Icc 0 T,
        let G := passive (of_solves h) g t
        let F := passive (of_solves h) f t
        θ t = (fun x => G x + F x - mean (g+f)) ∧
        u t = velocity α G + velocity α F ∧ u t 0 = 0 ∧
        Hyperbolic (ν^2*(c*r)) (fderiv ℝ (u t) 0) ∧
        (∀ x : Point, |x.2| ≤ ρ/4 → G x = g 0) ∧
        (∀ x : Point, |x.2| ≤ δ/4 → F x = f 0) ∧
        ∀ o : Point, dot o o = 1 →
          let V := trial α δ d o (jac α G) {0} (fun _ => G) F
          Realized α D d R V ∧ Causal.Exterior.Admissible α D C d R V := by
  obtain ⟨C,hC,hAdm⟩ := realized_admissible ha hu
  obtain ⟨e,μ₀,η,c,φ,he,hμ,hη,hc,hp,h⟩ := hyperbolic_cell ha hu
  refine ⟨C,e,μ₀,η,c,φ,hC,he,hμ,hη,hc,hp,?_⟩
  intro μ hm
  obtain ⟨k,w,hk,hw,hg⟩ := h μ hm
  refine ⟨k,w,hk,hw,?_⟩
  intro r hr D d R ν E hD hd hdR hn hν hE
  obtain ⟨ρ,hρ,g,hg₀,hg₁,hg₂,hg₃,hg₄,hg₅⟩ := hg r hr E hE
  obtain ⟨L,hL,hsize⟩ := inner_width hD hρ.1 (hd.trans_le hdR) hE α
  obtain ⟨δ,hδ,f,hf₀,hf₁,hf₂,hf₃,hf₄,hf₅⟩ := hg r hr L hL
  obtain ⟨hE',hbox,hs⟩ := hsize _ hδ
  let G := ρ^α • g
  let F := δ^α • f
  have hG : SmoothPeriodic G := GlobalEnergy.smul_reg hg₀ _
  have hF : SmoothPeriodic F := GlobalEnergy.smul_reg hf₀ _
  have hF' := GlobalEnergy.smul_reg hF ν
  have heG : Function.Even G := fun x => congrArg (ρ^α * ·) (hg₁ x)
  have heF : Function.Even F := fun x => congrArg (δ^α * ·) (hf₁ x)
  have heF' : Function.Even (ν • F) := fun x => congrArg (ν * ·) (heF x)
  have hsign := add_hyperbolic ha hu hG heG hF heF hn hg₅.1 hg₅.2.1 hf₅.1 hf₅.2.1 hf₅.2.2.1
  have hG₀ : ∀ x, |G x| ≤ ρ^α := by
    intro x
    have hρ' := Real.rpow_pos_of_pos hρ.1 α
    change |ρ^α*g x| ≤ _
    rw [abs_mul,abs_of_pos hρ',abs_of_nonneg (hg₂ x).1]
    exact mul_le_of_le_one_right hρ'.le (hg₂ x).2
  have hF₀ : ∀ x, |(ν • F) x| ≤ ν*δ^α := by
    intro x
    have hδ' := Real.rpow_pos_of_pos hδ.1 α
    change |ν*(δ^α*f x)| ≤ _
    rw [abs_mul,abs_mul,abs_of_pos hn,abs_of_pos hδ',abs_of_nonneg (hf₂ x).1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ'.le (hf₂ x).2) hn.le
  have hG₁ (x : Point) (hx : |x.2| ≤ ρ/2) : G x = G 0 :=
    congrArg (ρ^α * ·) ((hg₃ _ hx).trans (hg₃ 0 (by simpa using (half_pos hρ.1).le)).symm)
  have hF₁ (x : Point) (hx : |x.2| ≤ δ/2) : (ν • F) x = (ν • F) 0 :=
    congrArg (fun a => ν*(δ^α*a))
      ((hf₃ _ hx).trans (hf₃ 0 (by simpa using (half_pos hδ.1).le)).symm)
  obtain ⟨hdata,T,θ,u,hsol,hfinal⟩ := pair_interval ha hu hδ.1 hρ.1 hG heG hG₀ hG₁
    hF' heF' hF₀ hF₁ hbox hs hν hsign
  refine ⟨ρ,hρ,δ,⟨hδ.1,hE'⟩,G,ν • F,hG,hF',fun z hz => congrArg (ρ^α * ·) (hg₄ _ hz),
    fun z hz => congrArg (fun a => ν*(δ^α*a)) (hf₄ _ hz),hg₅.1,?_,hdata,T,θ,u,hsol,?_⟩
  · rw [jac_smul hu.le hF]
    exact mul_pos hn hf₅.2.1
  intro t ht X Y
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hfinal t ht
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,fun o ho => ⟨h₆ o ho,hAdm hD hd hdR (h₆ o ho)⟩⟩

end GsqgSingular.OldField
end
