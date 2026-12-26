/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileJoin
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# Symmetry, period and support of the iterates

The corrections need only be even and periodic on the vertical bands.
The mean of a primitive is retained until after the cutoff.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.LateProfile.Primitive
open GraphLevel LateGraph
open Horizontal.Capped (Grid)

variable {G : Grid} {I : Set ℝ} {η : ℕ → ℝ → ℝ}
    {Δ t e P : ℝ} {N : ℕ} {u v : ℕ → Event → ℝ} {b U : Event → ℝ}

def Reflected (e t : ℝ) (f : Event → ℝ) : Prop :=
  ∀ x, ∀ y ∈ bands e, f ((t,-x),-y) = f ((t,x),y)

theorem reflected_graph (h : Reflected e t U)
    (hb : ∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y)) :
    ∀ x, ∀ y ∈ bands e, graph b U ((t,-x),-y) = -graph b U ((t,x),y) := by
  intro x y hy
  have hd := deriv_comp_neg (fun z => U ((t,z),-y)) x
  rw [show (fun z => U ((t,-z),-y)) = fun z => U ((t,z),y) from
    funext (fun z => h z y hy)] at hd
  simp only [graph,hb x y hy,neg_eq_iff_eq_neg.mp hd.symm]
  abel

theorem reflected_seed (p : ℕ) (r : ℝ → ℝ) {L : Event → ℝ} {F : ℕ → Event → ℝ}
    (hη : Function.Even (η 0)) (hL : Reflected e t L)
    (hF : ∀ j ∈ Finset.Icc 2 p, Reflected e t (F j)) :
    Reflected e t (maskedSeed η p r L F) := by
  intro x y hy
  simp only [maskedSeed,hη x,hL x y hy]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [hF j hj x y hy])

theorem reflected_iteration (h₀ : Reflected e t (u 0))
    (hv : ∀ i < N, Reflected e t (v i)) (hη : ∀ i < N, Function.Even (η (i+1)))
    (hstep : ∀ i < N, ∀ x, ∀ y ∈ bands e, u (i+1) ((t,x),y) =
      u i ((t,x),y) + η (i+1) x * v i ((t,x),y)) :
    ∀ i ≤ N, Reflected e t (u i) := by
  intro i hi
  induction i with
  | zero => exact h₀
  | succ j ih =>
    intro x y hy
    have hy' : -y ∈ bands e := by
      rcases hy with h|h
      · exact Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩
      · exact Or.inl ⟨by linarith [h.2],by linarith [h.1]⟩
    rw [hstep j hi (-x) (-y) hy',hstep j hi x y hy,ih (Nat.le_of_succ_le hi) x y hy,
      hη j hi x,hv j hi x y hy]

theorem periodic_seed (p : ℕ) (r : ℝ → ℝ) {L : Event → ℝ} {F : ℕ → Event → ℝ}
    (hη : Function.Periodic (η 0) (2*P)) (hL : HorizontalPeriod P L t e)
    (hF : ∀ j ∈ Finset.Icc 2 p, HorizontalPeriod P (F j) t e) :
    HorizontalPeriod P (maskedSeed η p r L F) t e := by
  intro y hy x
  simp only [maskedSeed,hη x,show L ((t,x+2*P),y) = L ((t,x),y) from hL y hy x]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by
    rw [show F j ((t,x+2*P),y) = F j ((t,x),y) from hF j hj y hy x])

theorem periodic_iteration (h₀ : HorizontalPeriod P (u 0) t e)
    (hv : ∀ i < N, HorizontalPeriod P (v i) t e)
    (hη : ∀ i < N, Function.Periodic (η (i+1)) (2*P))
    (hstep : ∀ i < N, ∀ x, ∀ y ∈ bands e, u (i+1) ((t,x),y) =
      u i ((t,x),y) + η (i+1) x * v i ((t,x),y)) :
    ∀ i ≤ N, HorizontalPeriod P (u i) t e := by
  intro i hi
  induction i with
  | zero => exact h₀
  | succ j ih =>
    intro y hy x
    change u (j+1) ((t,x+2*P),y) = u (j+1) ((t,x),y)
    rw [hstep j hi (x+2*P) y hy,hstep j hi x y hy,hη j hi x,
      show u j ((t,x+2*P),y) = u j ((t,x),y) from ih (Nat.le_of_succ_le hi) y hy x,
      show v j ((t,x+2*P),y) = v j ((t,x),y) from hv j hi y hy x]

theorem packet_period (hP : P = G.period/2) (Δ : ℝ) (i : ℕ) :
    Function.Periodic (eta G Δ i) (2*P) := by
  rw [hP,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact eta_periodic G Δ i

theorem symmetry_support (hP : P = G.period/2) (hΔ : 0 < Δ)
    (hcell : edge Δ N < P)
    (h₀ : ∀ t ∈ I, Localized P (radius Δ 0) (slice (u 0) t) e)
    (h₁ : ∀ t ∈ I, Reflected e t (u 0))
    (h₂ : ∀ t ∈ I, HorizontalPeriod P (u 0) t e)
    (hv : ∀ i < N, ∀ t ∈ I, Reflected e t (v i))
    (hp : ∀ i < N, ∀ t ∈ I, HorizontalPeriod P (v i) t e)
    (hb : ∀ t ∈ I, ∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y))
    (hstep : ∀ i < N, ∀ t ∈ I, ∀ x, ∀ y ∈ bands e, u (i+1) ((t,x),y) =
      u i ((t,x),y) + eta G Δ (i+1) x * v i ((t,x),y)) :
    let Z := graph b (u N)
    (∀ i ≤ N, ∀ t ∈ I, HorizontalPeriod P (u i) t e) ∧
      Plane.Overlap e I (radius Δ N) P Z b ∧
      (∀ t ∈ I, ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) := by
  have hper (i : ℕ) (hi : i ≤ N) (s : ℝ) (hs : s ∈ I) :=
    periodic_iteration (η := eta G Δ) (N := N) (v := v)
      (h₂ _ hs) (fun j hj => hp j hj s hs) (fun j _ => packet_period hP Δ (j+1))
      (fun j hj => hstep j hj s hs) i hi
  have hz (i : ℕ) (_hi : i ≤ N) (x : ℝ) (hx : |x| ≤ P) (h : radius Δ i ≤ |x|) :
      eta G Δ i x = 0 := eta_zero hΔ (hx.trans_eq hP) h
  refine ⟨hper,packet_overlap b hΔ hcell hz h₀ (hper N le_rfl) hstep,fun s hs => ?_⟩
  exact reflected_graph (reflected_iteration (η := eta G Δ) (N := N) (v := v)
    (h₁ _ hs) (fun i hi => hv i hi s hs) (fun i _ => eta_even G Δ (i+1))
    (fun i hi => hstep i hi s hs) N le_rfl) (hb s hs)

end GsqgSingular.LateProfile.Primitive
