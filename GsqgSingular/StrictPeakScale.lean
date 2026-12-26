module

public import GsqgSingular.StrictPeak
public import GsqgSingular.ScaleTrace

@[expose] public section

/-! # Prescribing the lifetime with the strict maximum and the entire closed trace -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StrictPeak
open StripLimit SmoothStability

variable {α S P : ℝ} {f : Field} {χ : Path} {v : Velocity}
  {z : Field} {M : ℝ} {A B : ℝ → ℝ}

theorem Outcome.toPrescribed (o : Outcome α S f χ v z M A B) :
    Prescribed α S f χ v M :=
  ⟨o.blowup,o.even,o.peak,o.maximal,o.diverges,o.strict,o.flat,o.value,fun t ht =>
    ⟨(o.symmetry t ht).2,o.velocity.2.2.2.2.1 t ht,o.velocity.2.2.1 t ht⟩⟩

theorem Outcome.toTrace (o : Outcome α S f χ v z M A B) :
    ScaleTrace.Trace α S f χ v z M A B :=
  ⟨o.blowup,o.even,o.maximal,o.diverges,o.symmetry,o.velocity,o.regular,o.periodic,
    o.trace,o.derivative,o.holder,o.seminorm,o.terminal_max,o.critical,o.law,
    o.terminal_transport,o.nonlip,o.local_divergence,o.orders,o.physical,o.flat,
    o.value,o.terminal_value,o.matrix⟩

theorem Outcome.ofTrace (h : ScaleTrace.Trace α S f χ v z M A B)
    (hpeak : Peak f) (hstrict : During S χ) : Outcome α S f χ v z M A B := by
  obtain ⟨hbl,he,hm,hd,hs,hv,hz,pz,h₀,h₁,hh,hsem,hmax,hcrit,hl,ht,hn,hlocal,
    ho,hphys,hflat,hvalue,hz',hmat⟩ := h
  exact ⟨hbl,he,hpeak,hm,hd,hs,hstrict,hv,hz,pz,h₀,h₁,hh,hsem,hmax,hcrit,hl,
    ht,hn,hlocal,ho,hphys,hflat,hvalue,hz',hmat⟩

theorem Outcome.prescribe_all (o : Outcome α S f χ v z M A B)
    (ha : 1 < α) (hu : α < 2) (hp : 0 < P) :
    Outcome α P ((S/P) • f) (fun t => (S/P) • χ (S/P * t))
      (fun t => (S/P) • v (S/P * t)) ((S/P) • z) (S/P * M)
      (fun β => S/P * A β) (fun β => S/P * B β) := by
  have ha' := div_pos o.blowup.2.1 hp
  exact Outcome.ofTrace (o.toTrace.prescribe ha hu hp) (o.peak.smul ha')
    (o.strict.scale ha' (div_mul_cancel₀ _ hp.ne'))

theorem Outcome.rescale (o : Outcome α S f χ v z M A B)
    (ha : 1 < α) (hu : α < 2) {a : ℝ} (ha' : 0 < a) (he : a*P = S) (hp : 0 < P) :
    Outcome α P (a • f) (fun t => a • χ (a*t)) (fun t => a • v (a*t)) (a • z) (a*M)
      (fun β => a*A β) (fun β => a*B β) := by
  have h := o.toTrace.prescribe ha hu hp
  rw [show S/P = a from (div_eq_iff hp.ne').mpr he.symm] at h
  exact Outcome.ofTrace h (o.peak.smul ha') (o.strict.scale ha' he)

theorem Singularity.prescribe_all (h : Singularity α S)
    (ha : 1 < α) (hu : α < 2) (hp : 0 < P) : Singularity α P := by
  obtain ⟨_,_,_,_,_,_,_,o⟩ := h
  exact ⟨_,_,_,_,_,_,_,o.prescribe_all ha hu hp⟩

/-- The subsequence comes first. All prescribed lifetimes use the same
initial limit, scalar trajectory, terminal trace and velocity. -/
theorem Limit.prescribe_all {g : ℕ → Smooth} {θ : ℕ → Path}
    (h : Limit α S g θ) (ha : 1 < α) (hu : α < 2) :
    ∃ (p : Smooth) (φ : ℕ → ℕ) (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
      StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 p) ∧
      TendstoUniformly (fun n x => θ (φ n) S x - mean p.val) z atTop ∧
      Outcome α S (center p.val) χ v z M A B ∧ TorusPeak S χ ∧
      ∀ P : ℝ, 0 < P →
        let a := S / P
        let ψ : Path := fun t => a • χ (a*t)
        let u : Velocity := fun t => a • v (a*t)
        Outcome α P (a • center p.val) ψ u (a • z) (a*M)
          (fun β => a*A β) (fun β => a*B β) ∧ TorusPeak P ψ ∧
        ∃ E, Witness α P (a • center p.val) ψ u E (a*M) := by
  obtain ⟨p,φ,χ,v,z,M,A,B,hφ,hg,hθ,o⟩ := h
  refine ⟨p,φ,χ,v,z,M,A,B,hφ,hg,hθ,o,o.torus,?_⟩
  intro P hP
  have h' := o.prescribe_all ha hu hP
  exact ⟨h',h'.torus,h'.toPrescribed.witness ha hu⟩

end GsqgSingular.StrictPeak
