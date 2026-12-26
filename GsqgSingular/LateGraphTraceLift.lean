/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphInverse
public import GsqgSingular.LateGraphObserve

@[expose] public section

/-!
# Higher vertical lifts of both initial traces

The primitive and differentiated graph use the same lifting of the
Hilbert-space coefficient. Division by ik is done after lifting, and
the trace estimate pays for that division at arbitrary horizontal
mesh. The primitive has zero initial value at k = 0.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
namespace GsqgSingular.LateGraph.Moving
open Horizontal VerticalJet Capped Propagator Hyperplane
open Band (density Scales)

variable {α ε R K T V C D₀ B : ℝ} {φ : ℝ → ℝ}
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
  {m n : ℕ} {P : Moving} {G : Grid} {N U X D : P.Paths G K (domain ε) m}

def divide (G : Grid) (x : ℤ → Jet (domain ε) n) (j : ℤ) :=
  (symbol (G.freq j))⁻¹ • x j

def startAt (X : P.Paths G K (domain ε) m) (j : ℤ) := coeff X j P.left

def moments (G : Grid) (p : ℕ) (x : ℤ → Jet (domain ε) n) (j : ℤ) :=
  (1+|G.freq j|)^p * ‖x j‖

theorem divide_norm (x : ℤ → Jet (domain ε) n) (j : ℤ) :
    ‖divide G x j‖ = ‖x j‖ / |G.freq j| := by
  rw [divide,norm_smul,norm_inv,norm_symbol,inv_mul_eq_div]

namespace Inverse

variable (h : P.Inverse (observation w σ m) N U X D C D₀ T V)

include h

theorem initial_eq (j : ℤ) :
    startAt U j = divide G (startAt X) j := by
  rw [startAt,h.formula,P.primitive_left]
  rfl

theorem initial_lift {x : ℤ → Jet (domain ε) n}
    (hx : ∀ j, w.embed n (x j) = w.embed m (startAt X j)) (j : ℤ) :
    w.embed n (divide G x j) = w.embed m (startAt U j) := by
  rw [h.initial_eq,divide,divide,map_smul,map_smul,hx]

theorem initial_symbol {x : ℤ → Jet (domain ε) n}
    (hx : ∀ j, w.embed n (x j) = w.embed m (startAt X j)) (j : ℤ) :
    symbol (G.freq j) • divide G x j = x j := by
  apply w.embed_injective n
  rw [map_smul,h.initial_lift hx,hx]
  have he : symbol (G.freq j) • startAt U j = startAt X j :=
    congrArg (fun f => f P.left) (h.horizontal j)
  rw [← he,map_smul]

theorem initial_support {x : ℤ → Jet (domain ε) n}
    (hx : ∀ j, w.embed n (x j) = w.embed m (startAt X j))
    (j : ℤ) (hj : 7/2 < |G.freq j|) :
    x j = 0 ∧ divide G x j = 0 := by
  have hi : x j = 0 := by
    apply w.embed_injective n
    rw [hx,startAt,h.initial.high j hj,map_zero,map_zero]
  exact ⟨hi,by rw [divide,hi,smul_zero]⟩

theorem moment_identity {x : ℤ → Jet (domain ε) n}
    (hx : ∀ j, w.embed n (x j) = w.embed m (startAt X j)) (p : ℕ) (j : ℤ) :
    moments G p (divide G x) j + moments G p x j =
      moments G (p+1) (divide G x) j := by
  have he : ‖x j‖ = |G.freq j| * ‖divide G x j‖ := by
    simpa only [norm_smul,norm_symbol] using (congrArg norm (h.initial_symbol hx j)).symm
  rw [moments,moments,moments,he,pow_succ]
  ring

theorem moments_bound {x : ℤ → Jet (domain ε) n}
    (hx : ∀ j, w.embed n (x j) = w.embed m (startAt X j)) (hB : 0 ≤ B)
    (hb : ∀ j, ‖x j‖ ≤ B * ‖w.embed m (startAt X j)‖) (p : ℕ) :
    Summable (moments G p (divide G x)) ∧ Summable (moments G p x) ∧
    (∑' j, moments G p (divide G x) j) + (∑' j, moments G p x j) ≤
      ((9/2)^(p+1) * B * P.tracePrice T 1 C) * P.re * P.Y (observation w σ m) N := by
  obtain ⟨hs,ht⟩ := P.trace_sum (observation w σ m)
    (t := fun j => ‖divide G x j‖) (p+1) N X h.initial.tiny_nonneg hB
    (fun _ => norm_nonneg _) (fun j hj => by rw [(h.initial_support hx j hj).2,norm_zero])
    (fun j _ => by
      rw [divide_norm]
      exact div_le_div_of_nonneg_right (hb j) (abs_nonneg _)) h.initial.tiny
  have hn (z : ℤ → Jet (domain ε) n) (j : ℤ) : 0 ≤ moments G p z j := by
    unfold moments
    positivity
  have h₁ := Summable.of_nonneg_of_le (hn (divide G x)) (fun j =>
    (le_add_of_nonneg_right (hn x j)).trans_eq (h.moment_identity hx p j)) hs
  have h₂ := Summable.of_nonneg_of_le (hn x) (fun j =>
    (le_add_of_nonneg_left (hn (divide G x) j)).trans_eq (h.moment_identity hx p j)) hs
  refine ⟨h₁,h₂,?_⟩
  rw [← h₁.tsum_add h₂]
  have hi := P.tracePrice_bound (observation w σ m) T N X h.graph
  have hr := P.re_pos
  exact (tsum_congr (h.moment_identity hx p)).trans_le
    (ht.trans ((mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ (9/2:ℝ)^(p+1) * B * P.re)).trans_eq (by ring)))

end Inverse
end GsqgSingular.LateGraph.Moving
