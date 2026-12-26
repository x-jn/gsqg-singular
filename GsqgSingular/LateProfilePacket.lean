/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSheet
public import GsqgSingular.LateProfileCarrier
public import GsqgSingular.PreparedYoungPacket

@[expose] public section

/-!
# Exact initial primitive of the localized packet

The amplitude evaluated at the left endpoint is retained in the
identity. Replacing it by its upper bound is only allowed later in
an inequality.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph
open YoungStrip (eval)
open GraphLevel (bands slice)
open PreparedYoung.Packet (primitive series eval_series win)

variable {P : Moving} {G : Grid} {K Δ e B c t : ℝ} {m p : ℕ}
    {σ : ℝ → ℝ} {u : P.Paths G K (domain e) m}
    {U : ℕ → P.Paths G K (domain e) m}

theorem seed_sum (hK : 0 ≤ K) (hs : σ t ∈ Icc P.a 0)
    (hb : CutBound G Δ 0 m K P.base B c)
    (u : P.Paths G K (domain e) m) (p : ℕ) (U : ℕ → P.Paths G K (domain e) m)
    (x : ℝ) (y : domain e) :
    let s : P.Time := ⟨σ t,hs⟩
    sheet σ (primitive (P.admissible hK) Δ p u U) ((t,x),y) =
      eta G Δ 0 x * field u s (x,y) +
      (∑ j ∈ Finset.Icc 2 p, (eta G Δ 0 x:ℂ)^j *
        eval G (ENNReal.ofReal K) P.W m x s y (U j)).re := by
  intro s
  rw [sheet_eq _ hs,primitive,field_add,win,field_mask hK hb,
    atom_field (series _ _ _ _) s x y,eval_series _ hb]

theorem seed (hK : 0 ≤ K) (hs : σ t ∈ Icc P.a 0)
    (hb : CutBound G Δ 0 m K P.base B c) (V : Carrier.Coeff) (a : ℝ)
    (hP : ∀ j ∈ Finset.Icc 2 p, ∀ x, ∀ y : domain e,
      eval G (ENNReal.ofReal K) P.W m x ⟨σ t,hs⟩ y (U j) =
        (a:ℂ)^j * Carrier.synth V j x y)
    (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    sheet σ (primitive (P.admissible hK) Δ p u U) ((t,x),y) =
      eta G Δ 0 x * field u ⟨σ t,hs⟩ (x,y) +
        Carrier.traceValue 2 p 0 V (eta G Δ 0) a (x,y) := by
  rw [bands_eq_domain] at hy
  rw [seed_sum hK hs hb u p U x ⟨y,hy⟩,← Initial.tail_eval]
  apply congrArg (eta G Δ 0 x * field u ⟨σ t,hs⟩ (x,y) + ·)
  apply congrArg Complex.re
  exact Finset.sum_congr rfl (fun j hj => by rw [hP j hj])

theorem seed_localized (hK : 0 ≤ K) (hs : σ t ∈ Icc P.a 0)
    (hb : CutBound G Δ 0 m K P.base B c) (hΔ : 0 < Δ)
    (u : P.Paths G K (domain e) m) (p : ℕ) (U : ℕ → P.Paths G K (domain e) m) :
    Primitive.Localized (G.period/2) (Primitive.radius Δ 0)
      (slice (sheet σ (primitive (P.admissible hK) Δ p u U)) t) e := by
  intro x hx hx' y hy
  have hz := eta_zero (i := 0) hΔ hx' hx.le
  rw [bands_eq_domain] at hy
  change sheet σ _ ((t,x),y) = _
  rw [seed_sum hK hs hb u p U x ⟨y,hy⟩,hz,zero_mul,zero_add,Complex.ofReal_zero]
  rw [Finset.sum_eq_zero,Complex.zero_re]
  intro j hj
  rw [zero_pow (by have h := (Finset.mem_Icc.mp hj).1; omega),zero_mul]

end GsqgSingular.LateProfile.Lattice
