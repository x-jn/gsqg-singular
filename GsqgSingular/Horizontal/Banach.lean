/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Path

@[expose] public section

/-!
# Completeness of the strip coefficient space

Embed the coefficient into the product of its scaled continuous jet path
and its weighted derivative array. The first component is bounded by the
second in the maximum norm. It retains a continuous inverse even when the
weight grows arbitrarily fast in frequency. The image is a closed subspace
of a Banach-valued L¹, with exactly the norm (nl:mass).
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace GsqgSingular.Horizontal
open VerticalJet

namespace Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {μ : Measure ℝ} (W : Weights T)

abbrev PairSpace (T : Type*) [TopologicalSpace T] (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  C(T, Jet E m) × C(T, ArraySpace E m)

def encode (k : ℝ) (u : C(T, Jet E m)) : PairSpace T E m :=
  ((↑W.bound : ℂ)⁻¹ • u, W.pack k u)

def decode (p : PairSpace T E m) : C(T, Jet E m) := (W.bound : ℂ) • p.1

@[simp] theorem decode_encode (k : ℝ) (u : C(T, Jet E m)) :
    W.decode (W.encode k u) = u := by
  have nz : (W.bound : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr W.bound_pos.ne'
  exact smul_inv_smul₀ nz u

theorem norm_encode (k : ℝ) (u : C(T, Jet E m)) :
    ‖W.encode k u‖ = W.envelope k u := by
  rw [encode, Prod.norm_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg W.bound_pos.le]
  exact max_eq_right ((inv_mul_le_iff₀ W.bound_pos).mpr (W.norm_le_envelope k u))

theorem encode_continuous (k : ℝ) :
    Continuous (fun u : C(T, Jet E m) => W.encode k u) :=
  ((continuous_const (y := (W.bound : ℂ)⁻¹)).smul
    (continuous_id' (X := C(T, Jet E m)))).prodMk
    (W.pack_continuous.comp ((continuous_const (y := k)).prodMk continuous_id))

theorem decode_continuous : Continuous (fun p : PairSpace T E m => W.decode p) :=
  (continuous_const (y := (W.bound : ℂ))).smul continuous_fst

theorem encode_add (k : ℝ) (u v : C(T, Jet E m)) :
    W.encode k (u+v) = W.encode k u + W.encode k v :=
  Prod.ext (smul_add ((W.bound : ℂ)⁻¹) u v) (W.pack_add k u v)

theorem encode_smul (k : ℝ) (c : ℂ) (u : C(T, Jet E m)) :
    W.encode k (c • u) = c • W.encode k u :=
  Prod.ext (smul_comm ((W.bound : ℂ)⁻¹) c u) (W.pack_smul k c u)

theorem decode_add (u v : PairSpace T E m) :
    W.decode (u+v) = W.decode u + W.decode v := smul_add (W.bound : ℂ) u.1 v.1

theorem decode_smul (c : ℂ) (u : PairSpace T E m) :
    W.decode (c • u) = c • W.decode u := smul_comm (W.bound : ℂ) c u.1

/-- The relation on a representative is imposed almost everywhere
including all of the atomic frequencies. -/
def compatible (μ : Measure ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Submodule ℂ (ℝ →₁[μ] PairSpace T E m) where
  carrier := {f | ∀ᵐ k ∂μ, W.encode k (W.decode (f k)) = f k}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (PairSpace T E m) 1 μ] with k hk
    rw [hk, Pi.zero_apply]
    simp [decode, encode]
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with k hk hl ha
    rw [ha, Pi.add_apply, decode_add, encode_add, hk, hl]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf, Lp.coeFn_smul c f] with k hk hs
    rw [hs]
    change W.encode k (W.decode (c • f k)) = c • f k
    rw [decode_smul, encode_smul, hk]

private theorem closed_graph_ae {X : Type*} [NormedAddCommGroup X] (μ : Measure ℝ)
    (R : ℝ → X → X) (hr : ∀ k, Continuous (R k)) :
    IsClosed {f : ℝ →₁[μ] X | ∀ᵐ k ∂μ, R k (f k) = f k} := by
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  obtain ⟨φ, -, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ k ∂μ, ∀ n, R k (f n k) = f n k :=
    ae_all_iff.mpr hf
  filter_upwards [hall, ht] with k hk htk
  exact tendsto_nhds_unique (((hr k).tendsto _).comp htk)
    (htk.congr' (Eventually.of_forall fun n => (hk (φ n)).symm))

theorem closed_compatible (μ : Measure ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    IsClosed (W.compatible μ E m : Set (ℝ →₁[μ] PairSpace T E m)) :=
  closed_graph_ae μ (fun k p => W.encode k (W.decode p))
    (fun k => (W.encode_continuous k).comp W.decode_continuous)

/-- Fourier density classes for (nl:mass). -/
abbrev Space (μ : Measure ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  ↥(W.compatible μ E m)

instance : CompleteSpace (W.Space μ E m) := by
  have := W.closed_compatible μ E m
  exact IsClosed.completeSpace_coe

variable {W} {f : ℝ → C(T, Jet E m)}

theorem Finite.encoded (hf : W.Finite μ f) :
    Integrable (fun k => W.encode k (f k)) μ :=
  (hf.integrable.smul (↑W.bound : ℂ)⁻¹).prodMk hf.pack

def Finite.toSpace (hf : W.Finite μ f) : W.Space μ E m :=
  ⟨hf.encoded.toL1 _, by
    filter_upwards [hf.encoded.coeFn_toL1] with k hk
    rw [hk, decode_encode]⟩

/-- The unweighted coefficient is recovered directly from a representative. -/
def coeff (u : W.Space μ E m) (k : ℝ) : C(T, Jet E m) := W.decode (u.val k)

theorem coeff_toSpace (hf : W.Finite μ f) : coeff hf.toSpace =ᵐ[μ] f := by
  filter_upwards [hf.encoded.coeFn_toL1] with k hk
  change W.decode (hf.encoded.toL1 _ k) = f k
  rw [hk, decode_encode]

theorem encode_coeff (u : W.Space μ E m) :
    (fun k => W.encode k (coeff u k)) =ᵐ[μ] u.val := u.property

theorem mass_coeff (u : W.Space μ E m) :
    W.mass μ (coeff u) = ENNReal.ofReal ‖u‖ := by
  change _ = ENNReal.ofReal ‖u.val‖
  rw [L1.ofReal_norm_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [encode_coeff u] with k hk
  rw [← hk, ← ofReal_norm, norm_encode]

theorem finite_coeff (u : W.Space μ E m) : W.Finite μ (coeff u) :=
  ⟨W.decode_continuous.comp_aestronglyMeasurable (L1.integrable_coeFn u.val).1,
    (mass_coeff u).trans_lt ENNReal.ofReal_lt_top⟩

theorem eq_of_coeff_ae {u v : W.Space μ E m} (h : coeff u =ᵐ[μ] coeff v) : u = v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h, encode_coeff u, encode_coeff v] with k he hu hv
  rw [← hu, ← hv, he]

theorem norm_toSpace (hf : W.Finite μ f) :
    ENNReal.ofReal ‖hf.toSpace‖ = W.mass μ f := by
  rw [← mass_coeff]
  exact lintegral_congr_ae ((coeff_toSpace hf).mono fun k hk => by dsimp only; rw [hk])

theorem mass_eq_integral (u : W.Space μ E m) :
    ‖u‖ = ∫ k, ⨆ t, Real.exp (W.ρ t * |k|) / W.w t *
      A (W.ω t) k (coeff u k t) ∂μ := by
  change ‖u.val‖ = _
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [encode_coeff u] with k hk
  rw [← hk, norm_encode, envelope_eq]

end Weights
end GsqgSingular.Horizontal
