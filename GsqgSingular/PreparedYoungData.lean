/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungCell
public import GsqgSingular.PreparedYoungAE

@[expose] public section

/-!
# Prepared potential for the full L¹ hypothesis on the younger input

Here P is an arbitrary fixed real exponent, unrelated to the spatial
derivative order or the inverse clock speed. The threshold is chosen
uniformly over all compact clock parameters and all input paths.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff

namespace GsqgSingular.PreparedYoung
open PacketBudget (radius radius_large radius_gap cap boxSize forcing)
open StripTimes (q q_pos nextScale)
open PV.Convolution (green component)
open EarlyKernel (outer kdComp)

variable {α P C A c l lo ρ J T : ℝ} {m : ℕ}

def dataCost (P A c l : ℝ) := q l ^ (A+A+P) * exp (-c * nextScale l)

def DataRoom (α lo C P A c l : ℝ) (m : ℕ) : Prop :=
  32 ≤ l ∧ 8 ≤ radius α 20 l ∧ q l ^ P ≤ radius α 20 l ∧
  radius α 20 l + q l ^ P < radius α 25 l ∧
  (∀ ρ ∈ Icc 0 (q l), 4*ρ^2*cap C l ≤ c₀^2*radius α 20 l*lo) ∧
  dataCost P A c l * totalCost α lo m ≤ forcing c l

theorem data_room (ha : 1 < α) (hb : α < 2) (hl : 0 < lo) (hc : 0 < c)
    (C P A : ℝ) (m : ℕ) : ∀ᶠ l : ℝ in atTop, DataRoom α lo C P A c l m := by
  filter_upwards [room ha hb hl hc C A m,
    radius_large (zero_lt_one.trans ha) hb (by norm_num : (1:ℝ) ≤ 20) zero_lt_one P,
    radius_gap ha (by norm_num : (0:ℝ) < 20) (show (20:ℝ) < 25 by norm_num)
      (by norm_num : (0:ℝ) < 1/4) 0,
    PacketBudget.forcing_absorb hc (A+A+P) (totalCost α lo m)] with l hr hs hg hu
  rw [one_mul] at hs
  rw [Real.rpow_zero,one_mul] at hg
  exact ⟨hr.1,hr.2.1,hs,by linarith only [hg,hs,PacketBudget.radius_pos α 25 l],
    hr.2.2.2.2.1,hu⟩


variable {X Y : Type*} [TopologicalSpace X] {a : X → Path} {τ : X → Y → Icc 0 T}
    {L U : X → Y → ℝ}

theorem DataPath.physical (h : DataPath P c l T a)
    (ha : 1 < α) (hr : DataRoom α lo C P A c l m)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let d := radius α 20 l
    let f := a x t
    (∀ z : Point, 1/2 ≤ |z.2| →
      Integrable (fun q => f q * (outer d * green α) (z-q)) ∧
      potential α d f z = (∫ q, f q * (outer d * green α) (z-q)) ∧
      ∀ i, Integrable (fun q => f q * kdComp α d i (z-q)) ∧
        component i (velocity α d f z) = (∫ q, f q * kdComp α d i (z-q))) ∧
    (∀ z : Point, radius α 25 l ≤ |z.1| → potential α d f z = 0 ∧ velocity α d f z = 0) ∧
    (∀ z, potential α d f (-z) = potential α d f z) ∧
    (∀ (i : Bool) (n : ℕ),
      let D := iteratedFDeriv ℝ n (localized α d f i)
      (∀ z, ‖D z‖ ≤ charge ha n * dataMass P c l) ∧
      Integrable (fun z => ‖D z‖ ^ 2) ∧
      (∫ z, ‖D z‖ ^ 2) ≤ (charge ha n * dataMass P c l)^2) := by
  have hd : 1 ≤ radius α 20 l := le_trans (by norm_num) hr.2.1
  have hi := h.1.1 x t ht
  have he := h.concrete_eq x ht
  obtain ⟨hs,hm⟩ := h.2 x _ ht
  obtain ⟨hev,_,hf,_⟩ := h.bounds hr.1 x ht
  dsimp only
  refine ⟨?_,?_,?_,?_⟩

  · intro z hz
    obtain ⟨h₁,h₂⟩ := hs.potential (thin hr.1) α hd hi hz
    exact ⟨h₁,h₂,hs.velocity (thin hr.1) ha hd hi hz⟩
  · intro z hz
    rw [← potential_ae he,← velocity_ae he]
    have hv := hr.2.2.2.1.trans_le hz
    exact ⟨potential_zero α hd hf hv.le,velocity_zero α hd hf hv⟩
  · intro z
    rw [← potential_ae he]
    exact potential_even _ _ hev z
  · intro i n
    have hh := mul_le_mul_of_nonneg_left hm (charge_nonneg ha n)
    obtain ⟨h₁,h₂,h₃⟩ := PreparedYoung.physical ha hd hi i n
    exact ⟨fun z => (h₁ z).trans hh,h₂,h₃.trans (pow_le_pow_left₀
      (mul_nonneg (charge_nonneg ha n) (size_nonneg _)) hh _)⟩

theorem DataPath.cell (h : DataPath P c l T a) (ha : 1 < α) (hb : α < 2)
    (hr : DataRoom α lo C P A c l m) {freqX : ℝ} (hp : 0 < freqX)
    (hh : 4*boxSize α l < 2*π/mesh (packetGrid J l) freqX)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    SingleCell α J l freqX (a x t) := by
  have hi := h.uniform.1 x _ ht
  obtain ⟨he,hn,hf,_⟩ := h.bounds hr.1 x ht
  have hv := mesh_pos (packetGrid J l) hp
  have hd := hr.2.1
  dsimp only [SingleCell]
  rw [← mode_ae (h.concrete_eq x ht),← potential_ae (h.concrete_eq x ht)]
  refine ⟨hv,hh,fun n Y => mode_even _ _ _ hn he Y n,?_⟩
  intro y hy hy'
  refine ⟨mode_conj ha hb hd hn hy hy' _,?_,?_⟩
  · intro X₁
    simp_rw [phase_change]
    exact mode_periodization ha hb hd hi hn hf hy hy' hv _
  · intro X₁ hX
    simp_rw [phase_change]
    exact mode_inversion ha hb hd hi hn hf hy hy' hv
      (by linarith only [hr.2.2.1,PacketBudget.box_large ha l]) hh hX


theorem dataCost_bound {f : Field} {v u : ℝ} (hs : size f ≤ dataMass P c l)
    (hv : v ∈ Icc 0 (q l^A)) (hu : u ∈ Icc 0 (q l^A)) :
    u * size f * v ≤ dataCost P A c l := by
  have hq := q_pos l
  rw [dataCost,Real.rpow_add hq,Real.rpow_add hq]
  calc
    _ ≤ q l ^ A * (q l ^ P * exp (-c * nextScale l)) * q l ^ A :=
      mul_le_mul (mul_le_mul hu.2 hs (size_nonneg _) (Real.rpow_pos_of_pos hq _).le)
        hv.2 hv.1 (by positivity)
    _ = _ := by ring

theorem DataPath.lattice [Nonempty Y] (h : DataPath P c l T a)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < lo)
    (hr : DataRoom α lo C P A c l m) (hρ : ρ ∈ Icc 0 (q l))
    (hu : ∀ x y, LateAt lo ρ A l (L x y) (U x y)) (J : ℝ) (x : X) :
    estimate α C c J l ρ m (viewed a τ x) (L x) (U x) := by
  have hd : 1 ≤ radius α 20 l := le_trans (by norm_num) hr.2.1
  have hp := hr.2.2.2.2.1 ρ hρ
  have hi (y : Y) : Integrable (viewed a τ x y) := h.1.1 x _ (τ x y).property
  have hcost (y : Y) : U x y * size (viewed a τ x y) * L x y ≤ dataCost P A c l :=
    dataCost_bound (h.2 x _ (τ x y).property).2
      ⟨hl.le.trans (hu x y).1,(hu x y).2.2.1⟩ (hu x y).2.2.2
  obtain ⟨h₁,h₂,h₃⟩ := weighted_sum ha hb hd hl hρ.1 (sq_nonneg _) hp hi
    (fun t => (hu x t).1) (fun t => (hu x t).2.1) (fun t => (hu x t).2.2.2.1)
    hcost (packetGrid J l) m
  exact ⟨h₁,h₂,h₃.trans hr.2.2.2.2.2⟩


theorem coeff_ae {f g : Field} (h : f =ᵐ[volume] g) (α d j b : ℝ) :
    coeff α d j b f = coeff α d j b g := by
  funext n Y
  rw [coeff,coeff,mode_ae h]

theorem distance_ae {f g f' g' : Y → Field} (h : ∀ t, f t =ᵐ[volume] f' t)
    (h' : ∀ t, g t =ᵐ[volume] g' t) (α d K ρ : ℝ)
    (G : Horizontal.Capped.Grid) (m : ℕ) (a b a' b' : Y → ℝ) :
    distance α d K ρ G m f g a b a' b' = distance α d K ρ G m f' g' a b a' b' := by
  funext n
  unfold distance
  refine iSup_congr fun t => ?_
  rw [difference,difference,gap,gap,coeff_ae (h t.1),coeff_ae (h' t.1)]

theorem DataPath.continuity [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (h : DataPath P c l T a)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < lo)
    (hr : DataRoom α lo C P A c l m) (hρ : ρ ∈ Icc 0 (q l))
    (ht : Continuous (Function.uncurry τ))
    (hL : Continuous (Function.uncurry L)) (hU : Continuous (Function.uncurry U))
    (hu : ∀ x y, LateAt lo ρ A l (L x y) (U x y)) (J : ℝ) :
    stable α C J l ρ m a τ L U := by
  have hd : 1 ≤ radius α 20 l := le_trans (by norm_num) hr.2.1
  have hp := hr.2.2.2.2.1 ρ hρ
  have hm := q_pos l
  have hx : 0 ≤ dataMass P c l := by unfold dataMass; positivity
  have hq := Real.rpow_pos_of_pos hm A
  have hM : q l ^ A ≤ dataMass P c l + q l ^ A := le_add_of_nonneg_left hx

  have hh (v : X) (y : Y) :
      DataBound (q l ^ P) lo ρ (dataMass P c l + q l ^ A)
        (viewed (concrete P l a) τ v y) (L v y) (U v y) := by
    obtain ⟨_,_,hs₁,hs₂⟩ := h.bounds hr.1 v (τ v y).property
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu v y
    exact ⟨h.uniform.1 v _ (τ v y).property,hs₁,hs₂.trans (le_add_of_nonneg_right hq.le),
      h₁,h₂,h₃.trans hM,h₄,h₅.trans hM⟩
  have he (v : X) (y : Y) :
      viewed (concrete P l a) τ v y =ᵐ[volume] viewed a τ v y :=
    h.concrete_eq v (τ v y).property
  intro x
  refine (clock_continuity ha hb hd hl (Real.rpow_pos_of_pos hm P).le hρ.1
    (sq_nonneg _) hp h.uniform ht hL hU hh (packetGrid J l) m x).congr' ?_
  filter_upwards with v
  exact congrArg (fun D : ℤ → ℝ => ∑' n, D n)
    (distance_ae (he v) (he x) _ _ _ _ _ _ _ _ _ _)

end GsqgSingular.PreparedYoung

