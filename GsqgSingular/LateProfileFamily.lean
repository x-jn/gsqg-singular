/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSlab
public import GsqgSingular.EarlyProfileContinuity

@[expose] public section

/-!
# Continuity of the pasted profile with moving parameters

For a family of closed intervals the sample time may vary. This
includes sampling at the joining point or at a fixed normalized
time. The sharp cut only uses equality on the overlap.
-/

noncomputable section
open Set
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates
open EarlyProfile (CJets LocallyUniform)

variable {X : Type*} [TopologicalSpace X]
    {e P r B : ℝ} {φ : ℝ → ℝ} {I : X → Set ℝ}
    {Z b : X → Event → ℝ} {lam : X → ℝ → ℝ} {s : X → ℝ}

theorem density_bound (h : Band.Bump e φ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ y, |signedDensity φ y| ≤ Q := by
  have hk : IsCompact (bands e) := isCompact_Icc.union isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (signedDensity_smooth h).continuous.continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro y
  by_cases hy : y ∈ bands e
  · exact (show |signedDensity φ y| ≤ C from hC y hy).trans (le_max_right _ _)
  · have hm : interior (plus e) ∪ interior (minus e) ⊆ bands e :=
      union_subset_union interior_subset interior_subset
    rw [signedDensity_support h y (fun hy' => hy (hm hy')),abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

def Samples (e : ℝ) (lam : X → ℝ → ℝ) (s : X → ℝ) (Z : X → Event → ℝ) : Prop :=
  Continuous fun v : (X × Point) × bands e =>
    Z v.1.1 ((s v.1.1,lam v.1.1 (s v.1.1)*v.1.2.1),v.2.val)

theorem assignment (h : Band.Bump e φ)
    (A : ∀ x, Admissible e (I x) (signedDensity φ) (Z x))
    (Ab : ∀ x, Admissible e (I x) (signedDensity φ) (b x))
    (ho : ∀ x, Overlap e (I x) r P (Z x) (b x)) (hr : r < P)
    (hs : ∀ x, s x ∈ I x) (hl : Continuous fun x => lam x (s x))
    (hZ : Samples e lam s Z) (hb : Samples e lam s b) :
    Continuous (fun v : X × Point =>
      scalarPath (signedDensity φ) (lam v.1) (copy P (Z v.1) (b v.1)) (s v.1) v.2) := by
  obtain ⟨Q,hQ,hbnd⟩ := density_bound h
  refine LateProfile.continuous (F := fun x => copy P (Z x) (b x)) (L := lam)
    (fun x => admissible (ho x) hr (A x) (Ab x)) hs hQ hbnd ?_
  have hf : Continuous fun v : (X × Point) × bands e =>
      |lam v.1.1 (s v.1.1)*v.1.2.1| :=
    ((hl.comp continuous_fst.fst).mul continuous_fst.snd.fst).abs
  refine Continuous.if_le hZ hb hf (continuous_const (y := P)) ?_
  intro v hv
  exact ho v.1.1 _ (hs v.1.1) _ (hr.trans_eq hv.symm) hv.le _ v.2.property


theorem assignment_jets (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (A : ∀ x, Admissible e (I x) (signedDensity φ) (Z x))
    (Ab : ∀ x, Admissible e (I x) (signedDensity φ) (b x))
    (ho : ∀ x, Overlap e (I x) r P (Z x) (b x)) (hr : r < P)
    (hs : ∀ x, s x ∈ I x) (hl : Continuous fun x => lam x (s x))
    (hZ : Samples e lam s Z) (hb : Samples e lam s b)
    {m : ℕ} (hB : 0 ≤ B)
    (hu : ∀ x, Bounded (domain e) (m+1) B (rescale (Z x) (s x) (lam x (s x))))
    (hv : ∀ x, Bounded (domain e) (m+1) B (rescale (b x) (s x) (lam x (s x)))) :
    CJets m (fun x => scalarPath (signedDensity φ) (lam x) (copy P (Z x) (b x)) (s x)) := by
  obtain ⟨C,hC,hg⟩ := spatial_estimate h he he' m hB
  have h₁ (x : X) := hg (I x) (copy P (Z x) (b x)) (lam x) (s x)
    (admissible (ho x) hr (A x) (Ab x)) (hs x)
    (rescaled_bound (ho x) hr (hs x) (hu x) (hv x))
  exact uniform_jets (assignment h A Ab ho hr hs hl hZ hb)
    (fun x => (h₁ x).1) hC (fun x => (h₁ x).2)

set_option maxHeartbeats 900000 in
/-- The normalized time is measured from the left endpoint. -/
theorem uniform {a τ : X → ℝ}
    (h : Band.Bump e φ)
    (A : ∀ x, Admissible e (I x) (signedDensity φ) (Z x))
    (Ab : ∀ x, Admissible e (I x) (signedDensity φ) (b x))
    (ho : ∀ x, Overlap e (I x) r P (Z x) (b x)) (hr : r < P)
    (hs : ∀ x, ∀ u ∈ Icc (0:ℝ) 1, a x + τ x * u ∈ I x)
    (hl : Continuous fun x : X × Icc (0:ℝ) 1 => lam x.1 (a x.1+τ x.1*x.2))
    (hZ : Samples e (fun x : X × Icc (0:ℝ) 1 => lam x.1)
      (fun x => a x.1+τ x.1*x.2) (fun x => Z x.1))
    (hb : Samples e (fun x : X × Icc (0:ℝ) 1 => lam x.1)
      (fun x => a x.1+τ x.1*x.2) (fun x => b x.1)) :
    LocallyUniform τ (fun x t =>
      scalarPath (signedDensity φ) (lam x) (copy P (Z x) (b x)) (a x+t)) :=
  EarlyProfile.locallyUniform_of_continuous (τ := τ) (W := fun x t =>
    scalarPath (signedDensity φ) (lam x) (copy P (Z x) (b x)) (a x+t)) <|
    assignment (lam := fun x : X × Icc (0:ℝ) 1 => lam x.1)
      (s := fun x => a x.1+τ x.1*x.2) (Z := fun x => Z x.1) (b := fun x => b x.1)
       (I := fun x : X × Icc (0:ℝ) 1 => I x.1)
      h (fun x => A x.1) (fun x => Ab x.1) (fun x => ho x.1)
      hr (fun x => hs x.1 x.2 x.2.property) hl hZ hb

end GsqgSingular.LateProfile.Plane
