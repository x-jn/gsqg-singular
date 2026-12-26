/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeAssemble
public import GsqgSingular.GraphLevelLatticeIncrement

@[expose] public section

/-!
# Adding the selected part directly to the physical slow solution

The slow graph only has to solve its physical equation. In particular
there is no assumption that its primitive potential has the much smaller
time allowance of the moving correction. Only the subtracted potential
needs a representation in that space.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open Propagator (StripProfile signedProfile)
open Hyperplane (Schedule)
open WeightedStep (IsResponse)

variable {a ε α d Q : ℝ} {m n : ℕ} {G : Grid} {K : ℝ≥0∞}
    {W : Weights (Window a)} {φ p : ℝ → ℝ}
    {u z H F D : Space G K W (domain ε) m} {I : Set ℤ}
    {s : Window a} {T : Set ℝ} {σ lam : ℝ → ℝ} {t ν β : ℝ}
    {κ : ℝ → ℝ → ℝ} {Ψ Ψb : Field} {b : Event → ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

theorem read_scaled_difference (ha : a ≤ 0) {l : ℝ}
    (hc : ∀ i, coeff H i s = (↑(l / W.ω s) : ℂ) • coeff (D - (F - selected I F)) i s)
    (y : domain ε) :
    (fun x => graph ha H ((s,x),y)) =
      fun x => l / W.ω s * (graph ha D ((s,x),y) - graph ha (F - selected I F) ((s,x),y)) := by
  funext x
  have he (i : ℤ) : coeff H i s =
      coeff ((↑(l / W.ω s) : ℂ) • (D - (F - selected I F))) i s := by
    rw [coeff_smul,smul_apply,hc i]
  rw [graph_congr ha he,graph_smul,← read_eq ha,read_sub ha,read_eq ha,read_eq ha]

theorem Evolves.add_slow (ha : a ≤ 0) {hn : n+1 ≤ m} (h : Evolves u (dx hn H))
    (hσ : MapsTo σ T (Window a))
    (hd : HasDerivWithinAt σ ν T t) (hs : σ t = s.val) (hν : ν ≠ 0)
    (hslow : GraphEquation T ε κ p lam b t ν β Ψb)
    (hB : ∀ y ∈ bands ε, Differentiable ℝ (bracket κ p (lam t) ν β (slice b t) Ψb y))
    (hc : ∀ i, coeff H i s = (↑(lam t / W.ω s) : ℂ) • coeff (D - (F - selected I F)) i s)
    (hi : ∀ x, ∀ y ∈ bands ε, Capped.field D s (x,y) =
      ν⁻¹ * (bracket κ p (lam t) ν β (slice (b + physical ha σ u) t) Ψ y x -
        bracket κ p (lam t) ν β (slice b t) Ψb y x)) :
    ResidualEquation T ε κ p lam (b + physical ha σ u) t ν β Ψ
      (error ha I F ν (lam t) s) := by
  intro x y hy
  have he : bracket κ p (lam t) ν β (slice (b + physical ha σ u) t) Ψ y =
      fun r => bracket κ p (lam t) ν β (slice b t) Ψb y r + ν * graph ha D ((s,r),y) := by
    funext r
    rw [← read_eq ha,hi r y hy,mul_inv_cancel_left₀ hν,
      add_comm (bracket κ p (lam t) ν β (slice b t) Ψb y r),sub_add_cancel]
  have h₁ := horizontal ha hn D s x hy
  have h₂ := horizontal ha hn (F - selected I F) s x hy
  have h₃ : HasDerivAt (bracket κ p (lam t) ν β (slice (b + physical ha σ u) t) Ψ y)
      (deriv (bracket κ p (lam t) ν β (slice b t) Ψb y) x +
        ν * (graph ha (dx hn D) ((s,x),y) / W.ω s)) x := by
    rw [he]
    exact (hB y hy x).hasDerivAt.add (h₁.const_mul ν)
  have h₄ := h.potential ha s x hy
  have hx : HasDerivAt (fun r => graph ha H ((s,r),y))
      (lam t / W.ω s * (graph ha (dx hn D) ((s,x),y) / W.ω s -
        graph ha (dx hn (F - selected I F)) ((s,x),y) / W.ω s)) x := by
    rw [read_scaled_difference ha hc ⟨y,bands_eq_domain ε ▸ hy⟩]
    exact (h₁.sub h₂).const_mul (lam t / W.ω s)
  rw [hx.deriv,← mul_assoc,mul_div_cancel₀ _ (W.ω_pos s).ne'] at h₄
  have hv := h₄.comp_of_eq t hd hσ hs.symm
  rw [h₃.deriv,error,projectionError,h₂.deriv]
  convert (hslow x y hy).add hv using 1 <;> first | rfl | ring

variable (w : StripProfile α ε φ) (S : Schedule a 0 d)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)

theorem incremental_balance (C : Space G K W (domain ε) m)
    (hF : F = D - C - linear w S hp z) (s : Window a) (I : Set ℤ) (i : ℤ) :
    coeff ((clock G K W (domain ε) m (ratio S W)).map C +
        scaledSource w S hp z (selected I F)) i s =
      (↑(S.lam s / W.ω s) : ℂ) • coeff (D - (F - selected I F)) i s := by
  have h (j : ℤ) : mode w m (S.lam s*G.freq j) (S.shear s) (coeff z j s) =
      coeff (linear w S hp z) j s := (linear_coeff w S hp z j s).symm
  rw [coeff_add,add_apply,clock_coeff,scaledSource_coeff,h i]
  change (↑(S.lam s / W.ω s) : ℂ) • coeff C i s + _ = _
  rw [← smul_add]
  congr 1
  rw [coeff_sub,sub_apply,coeff_sub,sub_apply,hF,coeff_sub,sub_apply,coeff_sub,sub_apply]
  abel

/-- The full increment D is read before projecting. The background
carrier contributes C and only the difference D − C − Lz is selected. -/
theorem selected_increment (ha : a ≤ 0) (C : Space G K W (domain ε) m)
    (hσ : MapsTo σ T (Window a))
    (hd : HasDerivWithinAt σ ν T t) (hs : σ t = s.val)
    (hlam : S.lam s = lam t) (hν : ν ≠ 0)
    (hslow : GraphEquation T ε κ p lam b t ν β Ψb)
    (hB : ∀ y ∈ bands ε, Differentiable ℝ (bracket κ p (lam t) ν β (slice b t) Ψb y))
    {hn : n+1 ≤ m}
    (hu : Evolves u (dx hn ((clock G K W (domain ε) m (ratio S W)).map C)))
    (hz : ∀ i, IsResponse w S (G.freq i) (coeff (selected I F) i) (coeff z i))
    (hF : F = D - C - linear w S hp z)
    (hi : ∀ x, ∀ y ∈ bands ε, Capped.field D s (x,y) =
      ν⁻¹ * (bracket κ p (lam t) ν β (slice (b + physical ha σ (u+z)) t) Ψ y x -
        bracket κ p (lam t) ν β (slice b t) Ψb y x)) :
    ResidualEquation T ε κ p lam (b + physical ha σ (u+z)) t ν β Ψ
      (error ha I F ν (lam t) s) := by
  have hsum := assemble w S hp hu hz
  refine hsum.add_slow ha hσ hd hs hν hslow hB ?_ hi
  intro i
  rw [← hlam]
  exact incremental_balance w S hp C hF s I i

end GsqgSingular.GraphLevel.Lattice
