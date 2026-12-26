/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetOrders

@[expose] public section

/-!
# The physical extraction error over all ordered words

At fixed time and space the normalized physical error on each word
is an integral of the masked product minus its extracted counterpart.
The sum represents the synthesized output of the absolute commutator
series on the grid.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (Tuple strip)

variable {I : Type*} {m a : ℕ} {K ρ u : ℝ} {G : Grid} {C : ℤ → ℂ}

def wordError (T : Tuple I m) (G : Grid) (C : ℤ → ℂ) (k : I → ℤ)
    (j : I → ℕ) (u x : ℝ) (y : domain T.ε) (w : ModeWord I) : ℂ :=
  let U := restrictModes T w.2
  let p := wordPitch k w
  let L := coordCLM (domain T.ε) m 0 y
  let E := expansion G C
  ((u⁻¹:ℝ):ℂ) * ((∫ z, maskedDensity U E (j ∘ w.2) x y z ∂strip) -
    (GraphKernel.phase (G.freq p*x) * E x ^ (∑ i, j (w.2 i))) * L U.output)

def commWave (T : Tuple I m) (G : Grid) (C : ℤ → ℂ) (k : I → ℤ)
    (j : I → ℕ) (u x : ℝ) (n : ℤ) :=
  GraphKernel.phase (G.freq n*x) • pushValue (commPitch k) (commTerm T G C j u) n

theorem word_summable (T : Tuple I m) (j : I → ℕ)
    (hu : 0 < u) (hs : Summable fun z => ‖commTerm T G C j u z‖) (w : ModeWord I) :
    Summable (fun v => ‖tupleDifference (restrictModes T w.2) G C (j ∘ w.2) v‖) := by
  refine ((hs.sigma_factor w).mul_left u).congr fun v => ?_
  simp only [commTerm,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hu).le]
  rw [← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]

theorem word_series (T : Tuple I m) (k : I → ℤ) (hk : ∀ i, T.k i = G.freq (k i))
    (j : I → ℕ) (hu : 0 < u) (hm : m ≤ a) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (hs : Summable fun z => ‖commTerm T G C j u z‖)
    (x : ℝ) (y : domain T.ε) (w : ModeWord I) :
    let L := coordCLM (domain T.ε) m 0 y
    let U := restrictModes T w.2
    Integrable (maskedDensity U (expansion G C) (j ∘ w.2) x y) strip ∧
    HasSum (fun v => L (GraphKernel.phase (G.freq (commPitch k ⟨w,v⟩)*x) •
        commTerm T G C j u ⟨w,v⟩)) (wordError T G C k j u x y w) := by
  intro L U
  have hw := word_summable T j hu hs w
  let p := wordPitch k w
  obtain ⟨hi,_,he⟩ := physical_extract U hm hK hρ hc p (word_pitch T k hk w) (j ∘ w.2) x y hw
  obtain ⟨ha,hb⟩ := push_series G (totalShift p) hw x
  have h := (L.hasSum ha.hasSum).mul_left ((u⁻¹:ℝ):ℂ)
  rw [← hb.tsum_eq] at h
  refine ⟨hi,?_⟩
  have hh : wordError T G C k j u x y w =
      ((u⁻¹:ℝ):ℂ) * L (∑' n, physicalOutput U G C p (j ∘ w.2) x n) :=
    congrArg (fun z : ℂ => ((u⁻¹:ℝ):ℂ) * z) he.symm
  rw [hh]
  refine h.congr_fun fun v => ?_
  simp only [commPitch,commTerm,map_smul,smul_eq_mul,p]
  ring

theorem extracted_all (T : Tuple I m) (k : I → ℤ) (hk : ∀ i, T.k i = G.freq (k i))
    (j : I → ℕ) (hu : 0 < u) (hm : m ≤ a) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (hs : Summable fun z => ‖commTerm T G C j u z‖)
    (x : ℝ) (y : domain T.ε) :
    let L := coordCLM (domain T.ε) m 0 y
    let F := commWave T G C k j u x
    (∀ w : ModeWord I, Integrable
      (maskedDensity (restrictModes T w.2) (expansion G C) (j ∘ w.2) x y) strip) ∧
    Summable F ∧ HasSum (wordError T G C k j u x y) (L (∑' n, F n)) := by
  intro L F
  have h (w) := word_series T k hk j hu hm hK hρ hc hs x y w
  obtain ⟨ha,hb⟩ := push_series G (commPitch k) hs x
  refine ⟨fun w => (h w).1,hb.summable,?_⟩
  rw [show (∑' n, F n) = _ from hb.tsum_eq]
  exact (L.hasSum ha.hasSum).sigma (fun w => (h w).2)

end GsqgSingular.PacketBudget
