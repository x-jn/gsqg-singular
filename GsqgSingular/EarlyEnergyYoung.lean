/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPhysical
public import GsqgSingular.PreparedYoungVector

@[expose] public section

/-!
# The true young exterior field on the comparison bands

The input is the physical L¹ history used by the late preparation. Its
localized vector has compact support in both directions. One extra
power of Q pays for the finitely many derivative constants.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.EarlyEnergy.Young
open StripTimes (q q_pos q_ge_one tendsto_q)
open PacketBudget (radius)
open EarlyProfile (Spatial)
open PreparedYoung (Source vector charge sourceMass)
open EarlyKernel (Kd)

def field (p : Tuning) (l : ℝ) (θ : Path) : Velocity :=
  fun t => vector p.α (p.d l) (θ t)

def actual (p : Tuning) (l : ℝ) (θ : Path) : Velocity :=
  fun t => Kd p.α (p.d l) (θ t)

def unmasked (p : Tuning) (l : ℝ) (θ : Path) : Velocity :=
  fun t => PreparedYoung.velocity p.α (p.d l) (θ t)

structure Data (p : Tuning) (l S : ℝ) (θ : Path) : Prop where
  physical : Stream.Young p l S (field p l θ)
  comparison : ∀ t ∈ Icc 0 S, ∀ x, band x → field p l θ t x = actual p l θ t x
  smooth : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (unmasked p l θ t)
  core : ∀ t ∈ Icc 0 S, ∀ x, 1/2 ≤ |x.2| → unmasked p l θ t x = actual p l θ t x
  integrable : ∀ t ∈ Icc 0 S, ∀ x, band x → ∀ i,
    Integrable (fun w => EarlyKernel.kdComp p.α (p.d l) i w * (θ t (x-w) - θ t x))

variable {p : Tuning} {c₁ l S T : ℝ}

theorem budget (p : Tuning) (hc : p.c ≤ c₁) (hV : 3 ≤ p.V) :
    ∀ᶠ l : ℝ in atTop, ∀ n ≤ p.m, charge p.lower n * sourceMass c₁ l ≤ p.Y l := by
  have h : ∀ᶠ l : ℝ in atTop, ∀ n ∈ Finset.range (p.m+1), charge p.lower n ≤ q l :=
    (eventually_all_finset _).mpr fun n _ => tendsto_q.eventually_ge_atTop _
  filter_upwards [h,eventually_ge_atTop 0] with l hh hl n hn

  have hs : sourceMass c₁ l = traceRate c₁ 2 l := by
    rw [sourceMass,traceRate,Real.rpow_two]
  rw [hs,mul_comm]
  exact (mul_le_mul_of_nonneg_left (hh n (Finset.mem_range.mpr (by omega)))
    (traceRate_pos _ _ _).le).trans ((trace_succ _ _ _).symm.le.trans
      (trace_enlarge hc (by linarith only [hV]) hl))

variable {X : Type*} [TopologicalSpace X] {a : X → Path}

theorem of_source (hs : Source c₁ l T a) (hd : 1 ≤ p.d l) (hV : 3 ≤ p.V)
    (hcost : ∀ n ≤ p.m, charge p.lower n * sourceMass c₁ l ≤ p.Y l)
    (x : X) (hST : S ≤ T) : Data p l S (a x) := by
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have h₀ := hs.1.1 x
  have h₁ := hs.2 x
  have hr : (q l)^2 ≤ q l ^ p.V := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (q_ge_one l) (by linarith)
  have hK (t : ℝ) (ht : t ∈ Icc 0 S) :=
    PreparedYoung.vector_support p.α hd (h₁ _ (sub ht)).2.2.1
  refine ⟨⟨PreparedYoung.spatial p.lower hd hs.1 x (p.m+1) hST,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro t ht j
    have hi := h₀ _ (sub ht)
    have hb := (h₁ _ (sub ht)).2.2.2
    have hc : ContDiff ℝ p.m (field p l (a x) t) :=
      (PreparedYoung.vector_smooth p.lower hd hi).of_le (by simp)
    refine (Cb.of_field hc ?_ j).bound
    intro n hn z
    exact (PreparedYoung.vector_bound p.lower hd hi n z).trans
      ((mul_le_mul_of_nonneg_left hb (PreparedYoung.charge_nonneg p.lower n)).trans
        (hcost n hn))

  · intro t ht
    exact PreparedYoung.vector_odd p.α hd (h₀ _ (sub ht)) (h₁ _ (sub ht)).1
  · intro t ht z hz
    by_contra hv
    have h := hK t ht (subset_tsupport _ hv)
    rw [Icc_prod_eq] at h
    exact not_le.mpr hz ((abs_le.mpr h.1).trans (add_le_add le_rfl hr))
  · intro t ht z hz
    by_contra hv
    have h := hK t ht (subset_tsupport _ hv)
    rw [Icc_prod_eq] at h
    exact not_le.mpr hz ((abs_le.mpr h.2).trans (by norm_num))
  · intro t ht z hz
    exact PreparedYoung.vector_exact p.lower hd (h₀ _ (sub ht)) (h₁ _ (sub ht)).2.1
      (by linarith only [hz.1]) (by linarith only [hz.2])
  · intro t ht
    exact PreparedYoung.velocity_smooth p.lower hd (h₀ _ (sub ht))
  · intro t ht z hz
    exact (PreparedYoung.velocity_exact p.lower hd (h₀ _ (sub ht)) (h₁ _ (sub ht)).2.1 hz).2
  intro t ht z hz
  exact (PreparedYoung.velocity_exact p.lower hd (h₀ _ (sub ht)) (h₁ _ (sub ht)).2.1
    (z := z) (by linarith only [hz.1])).1

theorem data (p : Tuning) (hc : p.c ≤ c₁) (hV : 3 ≤ p.V) :
    ∀ᶠ l : ℝ in atTop, ∀ {T S : ℝ} {a : X → Path}, Source c₁ l T a →
      ∀ x : X, S ≤ T → Data p l S (a x) := by
  filter_upwards [p.ready,budget p hc hV] with l hr hb
  intro T S a hs x hST
  exact of_source hs hr.d₁ hV hb x hST

end GsqgSingular.EarlyEnergy.Young
