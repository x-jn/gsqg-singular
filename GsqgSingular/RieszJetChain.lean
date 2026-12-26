/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFlexible
public import GsqgSingular.BandSmoothJetInverse

@[expose] public section

/-!
# Regularity from a finite expansion with variable multipliers

The forcings are controlled on the closed pair of strips. The last term of
the expansion is smoothed using the full Fourier gain of the line kernel.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Riesz
open Band Horizontal Horizontal.VerticalJet Hyperplane

variable {q R ε k : ℝ} {φ : ℝ → ℝ} {a f u v : ℝ → ℂ}

def lineStep (φ : ℝ → ℝ) (q k : ℝ) (a f : ℝ → ℂ) (z : ℝ) : ℂ :=
  a z * ∫ t, graphRow q k f z t ∂both (density φ)

def lineChain (φ : ℝ → ℝ) (q k : ℝ) (a f : ℝ → ℂ) : ℕ → ℝ → ℂ :=
  graphChain φ (fun _ : Unit => a) q (fun _ => ()) (fun _ => k) f

theorem lineStep_eq (s : Scales q R ε) (p : Bump ε φ) (k : ℝ) (a u : ℝ → ℂ) :
    lineStep φ q k a u = fun z => a z * Band.potential q k (scalarWave φ u) z := by
  funext z
  rw [lineStep,p.graph_integral s.thin]
  exact congrArg (a z * ·) (integral_congr_ae
    (Eventually.of_forall (p.row_identity s.thin q k u z)))

theorem lineStep_split (s : Scales q R ε) (p : Bump ε φ) (a : ℝ → ℂ)
    (hu : ContinuousOn u (domain ε)) (hf : f =ᵐ[both (density φ)] fun z => u z + v z)
    (hv : ∀ᵐ z, Integrable (graphRow q k v z) (both (density φ))) :
    lineStep φ q k a f =ᵐ[both (density φ)]
      fun z => lineStep φ q k a u z + lineStep φ q k a v z := by
  have h := (graph_row_continuous s p hu k).1
  filter_upwards [(p.graph_ae s.thin).mpr (hv.mono fun _ hz _ => hz)] with z hz
  have he : graphRow q k f z =ᵐ[both (density φ)]
      fun t => graphRow q k u z t + graphRow q k v z t := by
    filter_upwards [hf] with t ht
    simp only [graphRow,ht,mul_add]
  rw [lineStep,lineStep,lineStep,integral_congr_ae he,integral_add (h z) hz,mul_add]

theorem expand_jet (s : Scales q R ε) (p : Bump ε φ) (A : ℕ → ℝ) (m n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : ℝ → ℂ), UniformJets ε A a → ∀ k > 0,
      ∀ (f g : ℝ → ℂ) (B : ℝ), JetBound ε g m B →
      f =ᵐ[both (density φ)] (fun z => g z + lineStep φ q k a f z) →
      (∀ i < n, ∀ᵐ z, Integrable (graphRow q k (lineChain φ q k a f i) z)
        (both (density φ))) →
      ∃ u : ℝ → ℂ, JetBound ε u m (D*B) ∧
        f =ᵐ[both (density φ)] fun z => u z + lineChain φ q k a f n z := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro a _ k _ f g B _ _ _
    exact ⟨0,Band.Smooth.jet_zero _ _ (by rw [zero_mul]),
      Eventually.of_forall fun z => by simp [lineChain,graphChain]⟩
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨C,hC,hc⟩ := Band.Smooth.potential_jet s p m
    have h₂ : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    refine ⟨1+(2^(m+1)-1)*|A m| * C*D,by positivity,?_⟩
    intro a ha k hk f g B hg he hi
    obtain ⟨u,hu,hf⟩ := hd a ha k hk f g B hg he (fun i h => hi i (Nat.lt_succ_of_lt h))
    have huc : ContinuousOn u (domain ε) := by
      obtain ⟨w,_,hw⟩ := hu
      exact (continuousOn_rep _ _).congr hw.symm
    have hs := lineStep_split s p a huc hf (hi n (Nat.lt_succ_self _))
    refine ⟨fun z => g z + lineStep φ q k a u z,?_,?_⟩
    · rw [lineStep_eq s p]
      refine (hg.add (((ha m).weaken (le_abs_self _)).mul (hc k hk u _ hu))).weaken ?_
      exact le_of_eq (by ring)
    filter_upwards [he,hs] with z hz hz'
    exact hz.trans ((congrArg (g z + ·) hz').trans (add_assoc _ _ _).symm)

theorem regular_jet (s : Scales q R ε) (p : Bump ε φ) (A : ℕ → ℝ) (m : ℕ) :
    ∃ C > 0, ∀ (a : ℝ → ℂ), UniformJets ε A a → ∀ k > 0,
      ∀ (f : FullGraph (density φ)) (g : ℝ → ℂ) (B : ℝ), JetBound ε g m B →
      (f : ℝ → ℂ) =ᵐ[both (density φ)] (fun z => g z + lineStep φ q k a f z) →
        ∃ v : Jet (domain ε) m, value 0 v =ᵐ[both (density φ)] f ∧
          ‖v‖ ≤ C*(B+‖f‖) := by
  have hq := sub_pos.mpr s.exponent.2
  obtain ⟨n,hn⟩ := exists_nat_gt (((m:ℝ)+1/2)/(1-q))
  obtain ⟨D,hD,hd⟩ := sharp_graph_jets (P := Unit) s p A (m := m) ((div_lt_iff₀ hq).mp hn)
  obtain ⟨C,hC,hc⟩ := expand_jet s p A m n
  refine ⟨C+D,by positivity,?_⟩
  intro a ha k hk f g B hg he
  obtain ⟨hi,w,hw,hw'⟩ := hd (fun _ => a) (fun _ => ()) (fun _ => k)
    (fun _ _ => ha) (fun _ _ => hk.le) f
  obtain ⟨u,hu,hf⟩ := hc a ha k hk f g B hg he hi
  have hw'' : JetBound ε (value 0 w) m (D*‖f‖) := ⟨w,hw,fun _ _ => rfl⟩
  obtain ⟨v,hv,hv'⟩ := hu.add hw''
  refine ⟨v,?_,hv.trans ?_⟩
  · have hi' : lineChain φ q k a f n =ᵐ[both (density φ)] value 0 w := hw'
    filter_upwards [hf,hi',p.profile.both_domain] with z hz hz' hmem
    rw [hv' hmem,hz,hz']
  have hB := hg.nonneg
  nlinarith [mul_nonneg hC (norm_nonneg f),mul_nonneg hD.le hB]

end GsqgSingular.Riesz
