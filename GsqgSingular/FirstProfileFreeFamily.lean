/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileUniformSeeds
public import GsqgSingular.FirstProfileNonempty
public import GsqgSingular.FirstProfileFreeJets

@[expose] public section

/-!
# A smooth sequence with quantitative flow growth

The scale can be taken arbitrarily large while keeping every initial
derivative and the first five derivatives at later times within fixed
polynomial budgets. The stretching of the horizontal column at the fixed
origin grows exponentially in the same parameter. The quantifiers do
not assert the existence of an individual blowup datum.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter TorusFlow Scales
open scoped Real Topology

variable {α : ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

theorem normalized_slab {q : Field} {θ : Path} {u : Velocity} {B : ℝ}
    (hu : α ≤ 2) (h : Solves α q 1 θ u) (hq : Datum q)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, θ t (0,π) < θ t 0 ∧
      ∀ x, |θ t x| + ‖fderiv ℝ (θ t) x‖ ≤ B) :
    ∀ t ∈ Icc (0:ℝ) 1, θ t (0,π) < θ t 0 ∧
      (∀ x, |θ t x| + ‖fderiv ℝ (θ t) x‖ ≤ B) ∧
      FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
      mean (fun x => θ t x ^ 2) = mean (fun x => q x ^ 2) ∧
      hamiltonian α (θ t) = hamiltonian α q := by
  intro t ht
  exact ⟨(hb t ht).1,(hb t ht).2,h.finite_energy ht,(h.mean_eq ht).trans hq.mean_zero,
    h.l2_eq ht,Hamiltonian.conserved hu h ht⟩

theorem free_family (ha : 1 < α) (hu : α < 2) :
    ∃ (c C H F : ℝ) (K : ℕ → ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < H ∧ 0 < F ∧
    (∀ i, 0 < K i) ∧ ∀ᶠ b : ℝ in atTop,
    ∃ (q : Field) (θ : Path) (u : Velocity) (h : Solves α q 1 θ u),
      Datum q ∧ Function.Even q ∧
      (∀ t ∈ Icc (0:ℝ) 1, θ t (0,π) < θ t 0 ∧
        (∀ x, |θ t x| + ‖fderiv ℝ (θ t) x‖ ≤ H / L b 0) ∧
        FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
        mean (fun x => θ t x ^ 2) = mean (fun x => q x ^ 2) ∧
        hamiltonian α (θ t) = hamiltonian α q) ∧
      (∃ δ : ℝ, FlatStrip δ θ ∧ δ⁻¹ ≤ L b 0 ^ FirstScale.countExponent α / F) ∧
      (∀ r t : Icc (0:ℝ) 1, TorusFlow.flow (of_solves h) r t 0 = 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ n : ℕ, t = 0 ∨ n ≤ 5 → ∀ x,
        ‖iteratedFDeriv ℝ n (θ t) x‖ ≤
          K n / L b 0 * (L b 0 ^ FirstScale.countExponent α)^n) ∧
      horizontalLength h ⟨1,right_mem_Icc.mpr zero_le_one⟩ ∈
        Icc (Real.exp (c*L b 0)) (Real.exp (C*L b 0)) := by
  obtain ⟨R,e,he,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,h⟩ := Band.bump_exists he
  have s : Band.Scales (α-1) R e := hs e he le_rfl
  have h₀ := bottom_pos s h
  have h₁ := h₀.trans_le (interval s h)
  obtain ⟨κ,D,c₁,C₁,M,_,_,hl,hh,hM,H⟩ :=
    uniform_seeds (lo := bottom α h) (hi := threshold α h) ha hu s h h₀ le_rfl le_rfl
  let v : FrameChain.WaveBounds := ⟨c₁,C₁,bottom α h,threshold α h,0⟩
  have hv : v.good := ⟨hl,hh,h₀,interval s h,le_rfl⟩
  obtain ⟨J,_,hsel⟩ := H v hv rfl rfl le_rfl le_rfl 1 zero_lt_one 1
  obtain ⟨c,C,hc,hC,hG⟩ := initial_growth ha hu hv
  refine ⟨c,C,threshold α h ^ (α-1) * (1+M), bottom α h,
    jetPrice α (bottom α h) (threshold α h) M J,hc,hC,by positivity,h₀,?_,?_⟩
  · intro i
    have hp := capOrder_pos M J i
    unfold jetPrice
    positivity
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hsel,hG,hL.eventually_ge_atTop 2] with b hb hgb hbig
  obtain ⟨f,hf,hδ,hd,HJ⟩ := hb
  let I := fun j => max 1 (J j)
  obtain ⟨x,g,hQ,_⟩ := seed_witness (I := I) HJ hδ hd le_rfl le_rfl
    (fun i => le_max_left 1 (J i)) 0 0
  rw [no_younger] at hQ
  obtain ⟨hq,hsym,hsol,hz,hstretch⟩ := hgb hδ hd hQ
  let δ := width α (L b 0) f
  let q := datum α δ g
  let θ := centeredPath α δ g
  have h' := to_unit hsol
  have he' : Function.Even (T b • q) := by
    intro x
    exact congrArg (fun z : ℝ => T b • z) (hsym x)
  have hq' := DatumScale.datum (T_pos b) hq
  refine ⟨_,_,_,h',hq',he',normalized_slab (B := threshold α h ^ (α-1) * (1+M) / L b 0) hu.le h' hq' ?_,
    ⟨δ,hQ.flat_unit hδ hd,width_lower ha hu hbig h₀ hf.1⟩,
    FlowReflection.origin_fixed ha hu.le h' he',?_,?_⟩
  · intro t ht
    have hpos : θ (T b*t) (0,π) < θ (T b*t) 0 := by
      apply sub_pos.mp
      rw [show θ (T b*t) 0 - θ (T b*t) (0,π) = δ^α from hz _ (unit_maps (T_pos b) ht)]
      exact Real.rpow_pos_of_pos hδ α
    exact ⟨mul_lt_mul_of_pos_left hpos (T_pos b),
      hQ.unit_small ha (h₀.trans_le hf.1) hf.2 hδ hd rfl (one_le_two.trans hbig) hM ht⟩
  · exact fun t ht n hn => hQ.unit_jets ha hu h₀ hf.1 hf.2 hδ hd rfl hbig ht hn
  · rw [terminal_stretch hsol]
    exact hstretch

end GsqgSingular.FirstProfile
