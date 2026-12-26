/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldLift
public import GsqgSingular.BareTangentChord
public import GsqgSingular.BareTangentHigher

@[expose] public section

/-!
# Derivatives on the periodic support and its short chords

The input jets are on the central convex tube alone. The support can
have infinitely many translates in the lifted plane.
-/

noncomputable section
open Set
namespace GsqgSingular.OldField
open TorusFlow BareTangent MovingFrame

variable {T w h C ρ : ℝ} {g : ℝ → ℝ} {S : Set Point} {P : ℝ → Set Point}
  {D : ℝ → Set Mat} {U : Velocity} {M : ℕ}

theorem jets_copy {V : Point → Point} {z : Point} {k : Mode} {δ : ℝ}
    (hp : Periodic V) (hj : ScaledJets V (z-lattice k) δ C ρ M) :
    ScaledJets V z δ C ρ M := by
  intro r hr hm
  rw [periodic_jet hp k]
  exact hj r hr hm

theorem jet_second {V : Point → Point} {z : Point} {δ : ℝ}
    (hm : 2 ≤ M) (hj : ScaledJets V z δ C ρ M) :
    δ * ‖iteratedFDeriv ℝ 2 V z‖ ≤ 4*C^2*ρ := by
  have hh := hj 2 le_rfl hm
  norm_num [Nat.factorial] at hh
  exact hh.trans_eq (by ring)

theorem probe_chords (u : Regular T U) (hm : 2 ≤ M)
    (hsmall : ∀ q : Icc 0 T, (w/g q)*h ≤ 1)
    (hconv : ∀ p : Icc 0 T, Convex ℝ (P p))
    (hs : ∀ p : Icc 0 T, transported u S p ⊆ P p)
    (hsize : ∀ p : Icc 0 T, ∀ x ∈ transported u S p, ‖x‖ ≤ 1)
    (hd : ∀ p : Icc 0 T, ∀ z ∈ P p,
      fderiv ℝ (U p) z ∈ D p ∧ traceless (fderiv ℝ (U p) z))
    (hj : ∀ p : Icc 0 T, ∀ z ∈ P p, ScaledJets (U p) z (w/g p) C ρ M) :
    Chords u (copies S) D g w h (4*C^2*ρ) ∧
      ∀ s ∈ Icc 0 T, ∀ z ∈ transported u (copies S) s, ScaledJets (U s) z (w/g s) C ρ M := by
  constructor
  · intro q x hx y hy hxy
    have hh := (PV.norm_le_radius _).trans (hxy.trans (show 2*((w/g q)*h) ≤ 2 by
      linarith only [hsmall q]))
    obtain ⟨k,hk⟩ := short_chord u hconv hs hsize q hx hy hh
    intro p z hz
    have hp := u.periodic p p.property
    rw [periodic_deriv hp k,periodic_jet hp k]
    exact ⟨(hd p _ (hk p z hz)).1,(hd p _ (hk p z hz)).2,
      jet_second hm (hj p _ (hk p z hz))⟩
  · intro s hst z hz
    let p : Icc 0 T := ⟨s,hst⟩
    obtain ⟨k,hk⟩ := (transported_copies u p z).mp hz
    exact jets_copy (u.periodic s hst) (hj p _ (hs p hk))

end GsqgSingular.OldField
end
