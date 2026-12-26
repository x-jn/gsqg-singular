/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFamilyJet

@[expose] public section

/-!
# Splitting the forced equation into a regular part and a remainder

One substitution preserves the requested number of derivatives of
the regular part. The remainder improves by the positive order 1-q
in weighted Fourier supremum. These estimates have the same linear
dependence on the size of the data.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band.Smooth

variable {ε q R k r B : ℝ} {φ : ℝ → ℝ} {m : ℕ}
variable {p : ℝ × ℝ} {f g u x : ℝ → ℂ}

def Fixed (s : Scales q R ε) (φ : ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) (g f : ℝ → ℂ) : Prop :=
  f =ᵐ[both (density φ)] fun z =>
    localInverse s φ p z * g z + regularFactor s φ p z * potential q k (scalarWave φ f) z

def Approx (ε : ℝ) (φ : ℝ → ℝ) (m : ℕ) (r B : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ u x : ℝ → ℂ, JetBound ε u m B ∧ Integrable x ∧ Decays x r B ∧
    scalarWave φ f =ᵐ[volume] fun z => scalarWave φ u z + x z

def Split (ε : ℝ) (φ : ℝ → ℝ) (m : ℕ) (r B : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ u y : ℝ → ℂ, JetBound ε u m B ∧ Integrable y ∧ Decays y r B ∧
    Integrable (scalarWave φ y) ∧ Decays (scalarWave φ y) r B ∧
      f =ᵐ[both (density φ)] fun z => u z + y z

theorem Split.next (h : Bump ε φ) (hε : ε ≤ 1/10) (hs : Split ε φ m r B f) :
    Approx ε φ m r B f := by
  obtain ⟨u,y,hu,_,_,hi,hd,he⟩ := hs
  refine ⟨u,_,hu,hi,hd,?_⟩
  filter_upwards [(h.graph_ae hε).mp he] with z hz
  by_cases ht : evenBump φ z = 0
  · simp [scalarWave,(h.b_sign hε z).deriv,ht]
  rw [scalarWave,scalarWave,scalarWave,hz ht,smul_add]

theorem potential_add (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (hu : Integrable u) (hx : Integrable x) (he : f =ᵐ[volume] fun z => u z + x z) :
    potential q k f =ᵐ[volume] fun z => potential q k u z + potential q k x z := by
  filter_upwards [(potential_integrable hq hk hu).2,(potential_integrable hq hk hx).2]
    with z hu' hx'
  rw [potential,potential,potential,← integral_add hu' hx']
  refine integral_congr_ae (he.mono fun y hy => ?_)
  dsimp only at hy ⊢
  rw [hy,add_mul]

theorem Fixed.expand {s : Scales q R ε} (h : Bump ε φ) (hk : 0 < k)
    (he : Fixed s φ k p g f) (hu : JetBound ε u m B) (hi : Integrable x)
    (hx : scalarWave φ f =ᵐ[volume] fun z => scalarWave φ u z + x z) :
    f =ᵐ[both (density φ)] fun z => (localInverse s φ p z * g z +
      regularFactor s φ p z * potential q k (scalarWave φ u) z) +
      regularFactor s φ p z * potential q k x z := by
  have h₁ := potential_add s.exponent hk (jet_integrable s h hu) hi hx
  have h₂ : potential q k (scalarWave φ f) =ᵐ[both (density φ)] fun z =>
      potential q k (scalarWave φ u) z + potential q k x z :=
    (h.graph_ae s.thin).mpr (h₁.mono fun _ hz _ => hz)
  unfold Fixed at he
  filter_upwards [he,h₂] with z hz hz'
  rw [hz,hz',mul_add,add_assoc]

theorem advance (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) (hr : 0 ≤ r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ p ∈ box, ∀ k > 0, ∀ (B : ℝ) (g f : ℝ → ℂ),
      JetBound ε g m B → Fixed s φ k p g f → Approx ε φ m r B f →
        Split ε φ m (r+(1-q)) (T*B) f := by
  have ha := regularFactor_family s h
  obtain ⟨C,hC,hc⟩ := (localInverse_family s h).jet compact_box s m
  obtain ⟨D,hD,hd⟩ := ha.jet compact_box s m
  obtain ⟨P,hP,hp⟩ := potential_jet s h m
  obtain ⟨M,hM,hm⟩ := ha.potential_gain compact_box s.exponent hr
  obtain ⟨N,hN,hn⟩ := (ha.scalar h).potential_gain compact_box s.exponent hr
  let J := (2:ℝ)^(m+1)-1
  let T := 1 + M + N + J*C + J*D*P
  have hJ : 0 ≤ J := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h₀ : 0 ≤ J*C := by positivity
  have h₁ : 0 ≤ J*D*P := by positivity
  refine ⟨T,by unfold T; linarith,?_⟩
  rintro p he k hk B g f hg hf ⟨u,x,hu,hi,hb,hx⟩
  have hB := hg.nonneg
  obtain ⟨hy,hy'⟩ := hm p he k hk x B hi hb
  obtain ⟨hz,hz'⟩ := hn p he k hk x B hi hb
  let y := fun z => regularFactor s φ p z * potential q k x z
  have hid : (fun z => scalarWave φ (regularFactor s φ p) z * potential q k x z) =
      scalarWave φ y := by
    funext z
    rw [scalarWave,scalarWave,smul_mul_assoc]
  rw [hid] at hz hz'
  have hup := ((hc p he).mul hg).add ((hd p he).mul (hp k hk u B hu))
  refine ⟨_,y,hup.weaken ?_,hy,hy'.weaken le_rfl ?_,hz,hz'.weaken le_rfl ?_,
    hf.expand h hk hu hi hx⟩
  · change J*C*B + J*D*(P*B) ≤ T*B
    rw [← mul_assoc (J*D),← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold T; linarith) hB
  · exact mul_le_mul_of_nonneg_right (by unfold T; linarith) hB
  exact mul_le_mul_of_nonneg_right (by unfold T; linarith) hB

end GsqgSingular.Band.Smooth
