/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentDuhamel

@[expose] public section

/-!
# Support, symmetry and spatial estimates for the retarded source
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open PV.Convolution (component)

variable {T t A M ε : ℝ} {U : Velocity} {G : Path}
variable {m : ℕ} {S : ℝ → Set Point} {V : ℝ → Point → Set Point} {σ : ℝ → ℝ}

def transported (h : Regular T U) (D : Set Point) : ℝ → Set Point :=
  fun t => if ht : t ∈ Icc 0 T then (flow h ⟨t,ht⟩ (start h)) ⁻¹' D else ∅

theorem transported_mem (h : Regular T U) (D : Set Point) (q : Icc 0 T) (x : Point) :
    x ∈ transported h D q ↔ flow h q (start h) x ∈ D := by
  rw [transported, dite_eq_left q.property]
  rfl

theorem transported_flow (h : Regular T U) (D : Set Point) (p q : Icc 0 T) (x : Point) :
    flow h p q x ∈ transported h D q ↔ x ∈ transported h D p := by
  rw [transported_mem, transported_mem, flow_trans]

theorem transported_closed (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    {D : Set Point} (hd : IsClosed D) (q : Icc 0 T) :
    IsClosed (transported h D q) := by
  rw [transported, dite_eq_left q.property]
  exact hd.preimage (flow_spatial h hu _ _).1.continuous

theorem transported_open (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    {D : Set Point} (hd : IsOpen D) (q : Icc 0 T) :
    IsOpen (transported h D q) := by
  rw [transported, dite_eq_left q.property]
  exact hd.preimage (flow_spatial h hu _ _).1.continuous

theorem duhamel_periodic (h : Regular T U) (hp : ∀ s ∈ Icc 0 T, Periodic (G s))
    (q : Icc 0 T) : Periodic (duhamel h G q) := by
  intro x k
  rw [duhamel_eq h G q]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans q.property.2⟩
  change G s (flow h q ⟨s,hs'⟩ (x + lattice k)) = G s (flow h q ⟨s,hs'⟩ x)
  rw [flow_lattice, hp s hs' _ k]

theorem duhamel_even (h : Regular T U)
    (ho : ∀ s ∈ Icc 0 T, ∀ x, U s (-x) = -U s x)
    (he : ∀ s ∈ Icc 0 T, ∀ x, G s (-x) = G s x)
    (q : Icc 0 T) (x : Point) : duhamel h G q (-x) = duhamel h G q x := by
  rw [duhamel_eq h G q]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans q.property.2⟩
  change G s (flow h q ⟨s,hs'⟩ (-x)) = G s (flow h q ⟨s,hs'⟩ x)
  rw [flow_odd h q ⟨s,hs'⟩ ho, he s hs']

theorem duhamel_vanish (h : Regular T U) {D : Set Point}
    (he : ∀ q : Icc 0 T, ∀ x ∈ transported h D q, G q x = 0)
    (q : Icc 0 T) {x : Point} (hx : x ∈ transported h D q) : duhamel h G q x = 0 := by
  rw [duhamel_eq h G q]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  let p : Icc 0 T := ⟨s,hs.1,hs.2.trans q.property.2⟩
  exact he p _ ((transported_flow h D q p x).mpr hx)

theorem duhamel_support (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    {D : Set Point} (hd : IsClosed D)
    (hs : ∀ q : Icc 0 T, tsupport (G q) ⊆ transported h D q) (q : Icc 0 T) :
    tsupport (duhamel h G q) ⊆ transported h D q := by
  apply closure_minimal _ (transported_closed h hu hd q)
  intro x hx
  by_contra hn
  apply hx
  refine duhamel_vanish h (D := Dᶜ) ?_ q ((transported_mem h Dᶜ q x).mpr
    (fun he => hn ((transported_mem h D q x).mpr he)))
  intro p y hy
  by_contra he
  exact (transported_mem h Dᶜ p y).mp hy
    ((transported_mem h D p y).mp (hs p (subset_closure he)))

theorem duhamel_bound (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (hA : 1 ≤ A) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hsmall : T * (4 * (m:ℝ)^2 * ε * (1+ε)^m) ≤ 1)
    (hg : Family (fun s : Icc 0 T => G s)) (hbase : ∀ q : Icc 0 T, Bound (S q) (V q) A m (G q) M)
    (hσ : ∀ s ∈ Icc 0 T, 0 < σ s)
    (hin : ∀ s ∈ Icc 0 T, ∀ z ∈ S s, ∀ u, PV.radius u ≤ σ s → u ∈ V s z)
    (hhigh : ∀ s ∈ Icc 0 T, ∀ z ∈ S s, ∀ i : Bool,
      Higher (V s z) z m (fun y => component i (U s y)) (σ s) ε)
    (hgeo : ∀ t s : Icc 0 T, s ≤ t → ∀ z ∈ S t,
      flow h t s z ∈ S s ∧ ∀ v ∈ V t z, fderiv ℝ (flow h t s) z v ∈ V s (flow h t s z))
    (q : Icc 0 T) :
    Bound (S q) (V q) A m (duhamel h G q) (2*T*M) := by
  have hf : Family (fun s : Icc 0 q.val => (G s) ∘ track h q s) :=
    family_restrict (F := fun s => (G s) ∘ track h q s) (hg.comp (track_family h hu q))
      (Icc_subset_Icc_right q.property.2)
  intro k hk z hz v hv
  rw [duhamel_eq h G q]
  refine (time_estimate (F := fun s => (G s) ∘ track h q s) (M := 2*M*weight A k)
    q.property.1 hf z v ?_).trans ?_
  swap
  · rw [sub_zero]
    have hw := weight_nonneg (zero_le_one.trans hA) k
    exact (mul_le_mul_of_nonneg_right q.property.2
      (show 0 ≤ 2*M*weight A k by positivity)).trans_eq (by ring)
  intro s hs
  let p : Icc 0 T := ⟨s,hs.1,hs.2.trans q.property.2⟩
  exact pull_bound h hu p q hs.2 hA hM he hsmall (hg.slice p) (hbase p)
    hσ hin hhigh hgeo k hk z hz v hv

end GsqgSingular.BareTangent
