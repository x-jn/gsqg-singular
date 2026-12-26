/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergySystem

@[expose] public section

/-!
# Closing the backward bootstrap

This estimate applies to the difference on the full plane. The C bounds
are used only after deriving them from the weighted energy. In particular
the hypothesis on the later first derivatives in the drift lemma is
discharged inside the bootstrap.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget
open GlobalEnergy (Word jet step SupBound)

variable {m n : ℕ} {f : Field} {B : ℝ}

theorem Cb.restrict (hf : Cb m f B) (hn : n ≤ m) : Cb n f B :=
  ⟨hf.reg.of_le (by exact_mod_cast hn),hf.nonneg,fun w hw => hf.bound w (hw.trans hn)⟩

namespace Stream

variable {s : Stream} {p : Tuning} {l : ℝ} {W : Path} {k : Clock} {t : ℝ}

theorem WithTrace.square (h : s.WithTrace p l W k.T) (hr : p.Ready l)
    (hc : s.Calibrated p l k) (he : s.Regular p l W k.T) :
    ∀ t ∈ Icc 0 k.T, √(k.square (4*p.R l) (p.d l) p.m (W-s.Wb) t) < 2*p.δ l := by
  have e := he.evolution hr hc
  have htrace : Localized p.m (p.R l) (p.Y₁ l) ((W-s.Wb) k.T) :=
    ⟨h.trace.toCb.enlarge (p.Y_le _),h.trace.width,h.trace.support⟩
  have htime := hc.time.trans hr.time
  have hterm := e.terminal htrace (by linarith only [htrace.width]) hr.trace
  refine e.propagate (p.linear₀ l) (p.quadratic₀ l) (p.forcing₀ l) (threshold_pos _ _)
    hr.cap (hr.timeLin _ hc.time) (hr.timeQuad _ htime) (hr.timeSrc _ htime) hterm ?_
  intro t ht hs
  have h' := Ioo_subset_Icc_self ht
  have hn : 0 ≤ s.ν t := (h.data _ h').nu
  refine ⟨(s.sample p l t).coeffs,costs p l k t,h.good hr hc he h',?_,?_,?_,
    h.horizontal (k := k) hr he h' hs,hc.linear hr h' hn (h.shear _ h'),
    hc.quadratic hr h' hn,le_rfl⟩
  · exact congrFun hc.chi.symm t
  · exact (s.src_eq p l W t).trans ((s.sample p l t).source_eq
      (zero_lt_one.trans_le hr.d₁) (he.spatial.1 _ h').continuous)
  · exact pow_nonneg (q_pos l).le _

structure Control (s : Stream) (p : Tuning) (l : ℝ) (W : Path) (S : ℝ) : Prop where
  small : ∀ t ∈ Icc 0 S, ∀ i ≤ p.m,
    sobolev i ((W-s.Wb) t) ≤ exp (-(p.c/2)*nextScale l)
  uniform : ∀ t ∈ Icc 0 S, ∀ i, i+2 ≤ p.m → Cb i ((W-s.Wb) t) 1
  tail : ∀ t ∈ Icc 0 S, ∀ w : Word, w.length+2 ≤ p.m → ∀ y : Point,
    edgeRadius p.α l-p.d l ≤ |y.1| → |jet 1 w ((W-s.Wb) t) y| ≤ exp (-90000*p.M l)

theorem WithTrace.control (h : s.WithTrace p l W k.T) (hr : p.Ready l)
    (hc : s.Calibrated p l k) (he : s.Regular p l W k.T) :
    s.Control p l W k.T := by
  have e := he.evolution hr hc
  have hs := h.square hr hc he
  refine ⟨fun t ht i hi => (e.ordinary ht hi (hs t ht)).trans hr.ordinary,?_,?_⟩
  · intro t ht i hi
    refine ⟨(he.spatial.1 _ ht).of_le (by
      exact_mod_cast (show i ≤ p.m+1 by omega)), zero_le_one,?_⟩
    intro w hw x
    have hw' : w.length + 2 ≤ (e.slice ht).m :=
      (Nat.add_le_add_right hw 2).trans hi
    have hE : (e.slice ht).E ≤ 2*p.δ l := (hs t ht).le
    have hA : 0 < p.A l := exp_pos _
    refine ((e.slice ht).sup hw' x).trans ?_
    change 2*(p.A l * (e.slice ht).E) ≤ 1
    linarith only [hr.cap,mul_le_mul_of_nonneg_left hE hA.le]
  · intro t ht w hw y hy
    exact e.boundary (R := edgeRadius p.α l) ht (zero_le_one.trans (p.M₁ l)) hr.cap (hs _ ht)
      (by rw [hc.max]; exact hr.edge) w hw y hy

theorem Control.step {S : ℝ} (h : s.Control p l W S) (ht : t ∈ Icc 0 S) (j : Bool)
    (y : Point) : |step 1 j ((W-s.Wb) t) y| ≤ 1 := by
  have hm := p.order
  exact (h.uniform t ht 1 (by omega)).one le_rfl j y

theorem Control.local_tail {S : ℝ} (h : s.Control p l W S) (ht : t ∈ Icc 0 S)
    {i : ℕ} (hi : i+3 ≤ p.m) (w : Word) (hw : w.length ≤ i+1)
    (y : Point) (hy : edgeRadius p.α l - p.d l ≤ |y.1|) :
    |jet 1 w ((W-s.Wb) t) y| ≤ exp (-90000*p.M l) :=
  h.tail t ht w (by omega) y hy

end Stream

end GsqgSingular.EarlyEnergy
