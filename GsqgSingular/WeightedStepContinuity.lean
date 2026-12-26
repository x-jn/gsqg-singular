/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSignLimit
public import GsqgSingular.WeightedStepMoments

@[expose] public section

/-!
# Finite lattice continuity with a moving initial time

The active set is independent of the schedule. The source convergence
required below is confined to that set. The conclusion includes the
full norm of the difference and all initial moments.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid)
open Band (Scales density)
open scoped Topology

variable {α ε R s δ k L f u D P Q H : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {I : Type*} {l : Filter I} {s' δ' : I → ℝ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (G : Grid) (K : ℝ) (F : Family ε M s) (F' : ∀ i, Family ε M (s' i))
    (N : ℤ → Course ε M s) (N' : ∀ i, ℤ → Course ε M (s' i))

def LatticeLimit (u : ℝ) (l : Filter I) : Prop :=
  ∀ j : ℤ, ModeLimit w u l (projected G K F N j) (fun i => projected G K (F' i) (N' i) j)

theorem projected_convergence [IsProbabilityMeasure (density φ)]
    {S : Schedule s 0 δ} (S' : ∀ i, Schedule (s' i) 0 (δ' i))
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
    (hs : s ∈ Icc u 0) (hs' : ∀ i, s' i ∈ Icc u 0)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc u 0))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc u 0))
    (hu : Tendsto s' l (𝓝 s))
    (hg : ∀ j ∈ labels G K,
      Tendsto (fun i => ∫ r in u..0, ‖extend (N j) r - extend (N' i j) r‖) l (𝓝 0))
    (h : SelectedAt w σ S U Y L f D F)
    (h' : ∀ i, SelectedAt w σ (S' i) U Y L f D (F' i)) :
    LatticeLimit w G K F F' N N' u l := by
  intro j
  by_cases hj : j ∈ labels G K
  · simp only [projected_in G K _ _ hj]
    exact ev_cont_signed w σ S' F F' hs hs' (G.freq j) hlam hshear hu (hg j hj) h h'
  · exact ModeLimit.zero (projected_out G K _ _ hj) (fun i => projected_out G K _ _ hj)

theorem ev_cont_lattice (P f S : ℝ) (b c : ℕ) (hL : 1 ≤ L) (hQ : 0 < Q) (hH : 0 ≤ H)
    (h : LatticeLimit w G K F F' N N' (-(Q^2)) l) :
    let X := latticePath G K F N (-(Q^2))
    let X' := fun i => latticePath G K (F' i) (N' i) (-(Q^2))
    (∀ i, Summable (fun j =>
      movingMass w σ L P f Q S H b c (G.freq j) (X' i j - X j))) ∧
      Tendsto (fun i => ∑' j,
        movingMass w σ L P f Q S H b c (G.freq j) (X' i j - X j)) l (𝓝 0) := by
  intro X X'
  obtain ⟨hv,hv₀,hj,hj₀⟩ := moving_weights α S b c hL hQ hH
  refine moving_continuity (energyMap w σ M) L G.freq (neg_nonpos.mpr (sq_nonneg Q))
    (movingRadius_continuous f P Q S).continuousOn (hv.monotoneOn _) (hv₀ _)
    (fun j _ => (hj j).monotoneOn _) (fun j _ => hj₀ j _)
    (X := fun i j => X' i j - X j) (labels_finite G K) ?_ ?_
  · intro i j h'
    change latticePath _ _ _ _ _ _ - latticePath _ _ _ _ _ _ = _
    rw [lattice_out _ _ _ _ h',lattice_out _ _ _ _ h',sub_zero]
  · intro j _
    dsimp only [X,X',latticePath]
    have hh := (h j).1.sub_const (common (-(Q^2)) (projected G K F N j))
    rw [sub_self] at hh
    exact hh

theorem ev_cont_initial (m : ℕ) (h : LatticeLimit w G K F F' N N' u l) :
    ∃ (x : ℤ → Jet (domain ε) m) (x' : I → ℤ → Jet (domain ε) m),
      (∀ j, w.embed m (x j) = w.embed M (extend (projected G K F N j) s)) ∧
      (∀ i j, w.embed m (x' i j) =
        w.embed M (extend (projected G K (F' i) (N' i) j) (s' i))) ∧
      (∀ j ∉ labels G K, x j = 0 ∧ ∀ i, x' i j = 0) ∧
      ∀ a : ℕ, (∀ i, Summable (fun j => (1 + |G.freq j|)^a * ‖x' i j - x j‖)) ∧
        Tendsto (fun i => ∑' j, (1 + |G.freq j|)^a * ‖x' i j - x j‖) l (𝓝 0) := by
  have hall (j : ℤ) : ∃ (x : Jet (domain ε) m) (x' : I → Jet (domain ε) m),
      w.embed m x = w.embed M (extend (projected G K F N j) s) ∧
      (∀ i, w.embed m (x' i) = w.embed M (extend (projected G K (F' i) (N' i) j) (s' i))) ∧
      (j ∉ labels G K → x = 0 ∧ ∀ i, x' i = 0) ∧ Tendsto x' l (𝓝 x) := by
    by_cases hj : j ∈ labels G K
    · obtain ⟨x,x',hx,hx',ht⟩ := (h j).2 m
      exact ⟨x,x',hx,hx',fun hn => (hn hj).elim,ht⟩
    · refine ⟨0,fun _ => 0,?_,fun i => ?_,fun _ => ⟨rfl,fun _ => rfl⟩,tendsto_const_nhds⟩
      · rw [projected_out G K _ _ hj,extend_zero,Pi.zero_apply,map_zero,map_zero]
      · rw [projected_out G K _ _ hj,extend_zero,Pi.zero_apply,map_zero,map_zero]
  choose x x' hx hx' h₀ ht using hall
  refine ⟨x,fun i j => x' j i,hx,fun i j => hx' j i,h₀,fun a => ?_⟩
  refine moving_trace_continuity G.freq a (X := fun i j => x' j i - x j)
    (labels_finite G K) ?_ ?_
  · intro i j hj
    rw [(h₀ j hj).2 i,(h₀ j hj).1,sub_zero]
  · intro j _
    simpa only [sub_self] using (ht j).sub_const (x j)

end GsqgSingular.WeightedStep

