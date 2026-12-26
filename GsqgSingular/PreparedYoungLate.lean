/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungTrial
public import GsqgSingular.ClockContinuity

@[expose] public section

/-!
# Instantiation of the inverse time and constant left extension

The scalar is pulled back by the physical inverse with its argument
clipped at the actual joining time. On the common late interval the
frequency, velocity and inverse time are computed from the same frame.
-/

noncomputable section
open Set Filter Real
open scoped Topology

namespace GsqgSingular.PreparedYoung
open MovingFrame (Frame Mat)
open StripTimes (q nextScale exponent)
open ClockContinuity (oldTime pull vel lam)
open TimeChange (Late span clock transverse)

variable {α T l f S J c H lo C A : ℝ}

/-- Positivity and the sharp endpoint frequency bounds on the full late
interval. The inverse velocity uses the actual clock. -/
theorem late_bounds {a : ℝ} {g b bstar v : ℝ → ℝ}
    (hf : lo ≤ f) (hjoin : TimeChange.freq f T g a = q l ^ A)
    (h : Late a T α J l (q l) S f g b bstar v A)
    {s : ℝ} (hs : s ∈ span a T v) :
    let t := TimeChange.physical a T v s
    LateAt lo (f/16) A l (TimeChange.freq f T g t) (v t)⁻¹ := by
  have h₁ := h.coefficients.monotone.1 hs h.rescale.zero_mem hs.2
  have h₂ := h.coefficients.monotone.1 h.rescale.start_mem hs hs.1
  rw [h.coefficients.final] at h₁
  simp only [Function.comp_apply] at h₁ h₂
  rw [h.rescale.left (left_mem_Icc.mpr h.rescale.start),hjoin] at h₂
  exact ⟨hf.trans h₁,by simpa only [mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)] using h₁,
    h₂,(inv_pos.mpr (h.rescale.pos _ (h.rescale.back hs))).le,(h.control _ hs).2⟩


variable {X : Type*} [TopologicalSpace X] {M : X → ℝ → Mat}
  {F : ∀ x, Frame T (M x)} {b : X → ℝ → ℝ} {t : X → ℝ} {a : X → Path}
  {m : ℕ}

/-- In particular this interval is nonempty, even when the chosen joining
time is the right endpoint. -/
abbrev spanBox (l : ℝ) := Icc (-(q l ^ 2)) (0 : ℝ)

def rate (α H f l : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ)
    (x : X) (s : spanBox l) : ℝ :=
  pull α H F t (lam f F) x s

def lapse (α H l : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ)
    (x : X) (s : spanBox l) : ℝ :=
  (pull α H F t (vel α H F) x s)⁻¹

def pullSource (α H l : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ)
    (a : X → Path) (x : X) (s : spanBox l) : Field :=
  a x (oldTime α H F t x s)

omit [TopologicalSpace X] in
theorem extended_bounds (hf : lo ≤ f)
    (hjoin : ∀ x, lam f F x (t x) = q l ^ A)
    (h : ∀ x, Late (t x) T α J l (q l) S f (F x).g (b x)
      (transverse (F x)) (vel α H F x) A)
    (x : X) (s : spanBox l) :
    LateAt lo (f/16) A l (rate α H f l F t x s) (lapse α H l F t x s) := by
  have hs : ClockContinuity.extend T (vel α H F) t x s ∈
      span (t x) T (vel α H F x) :=
    ⟨le_max_right _ _,max_le s.property.2 (h x).rescale.zero_mem.1⟩
  exact late_bounds hf (hjoin x) (h x) hs


/-- A joint time map into the physical interval and its two scalar factors.
The lower frequency here is the terminal frequency itself. -/
def ClockCertificate (α H f l A : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ) : Prop :=
  ∃ σ : X → spanBox l → Icc 0 T,
    (∀ x s, (σ x s : ℝ) = oldTime α H F t x s) ∧
    Continuous (Function.uncurry σ) ∧
    Continuous (Function.uncurry (rate α H f l F t)) ∧
    Continuous (Function.uncurry (lapse α H l F t)) ∧
    ∀ x s, LateAt f (f/16) A l (rate α H f l F t x s) (lapse α H l F t x s)

theorem certificate (ht : ∀ x, 0 ≤ t x)
    (hjoin : ∀ x, lam f F x (t x) = q l ^ A)
    (h : ∀ x, Late (t x) T α J l (q l) S f (F x).g (b x)
      (transverse (F x)) (vel α H F x) A)
    (hw : ClockContinuity.Coefficients α H f (q l) F b t) :
    ClockCertificate α H f l A F t := by
  have htime (x : X) (s : spanBox l) : oldTime α H F t x s ∈ Icc 0 T :=
    Icc_subset_Icc_left (ht x) (hw.change.range x _ s.property.2)
  let σ : X → spanBox l → Icc 0 T := fun x s => ⟨_,htime x s⟩
  have hct : Continuous (Function.uncurry σ) :=
    hw.change.back.subtype_mk (fun z => htime z.1 z.2)
  exact ⟨σ,fun _ _ => rfl,hct,hw.frequency,hw.reciprocal,extended_bounds le_rfl hjoin h⟩

def FullEstimate (α H f C J l : ℝ) (m : ℕ) (c : ℝ)
    (F : ∀ x, Frame T (M x)) (t : X → ℝ) (a : X → Path) : Prop :=
  let U := pullSource α H l F t a
  let L := rate α H f l F t
  let V := lapse α H l F t
  (∀ x, estimate α C c J l (f/16) m (U x) (L x) (V x)) ∧
  (∀ x, Tendsto (fun z => ∑' n, distance α (PacketBudget.radius α 20 l)
    (PacketBudget.cap C l) (f/16) (packetGrid J l) m (U z) (U x) (L z) (L x)
      (V z) (V x) n) (𝓝 x) (𝓝 0))

theorem Source.extended (hs : Source c l T a)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < lo) (hf : lo ≤ f) (hf' : f ≤ q l)
    (hr : Room α lo C A c l m) (ht : ∀ x, 0 ≤ t x)
    (hjoin : ∀ x, lam f F x (t x) = q l ^ A)
    (h : ∀ x, Late (t x) T α J l (q l) S f (F x).g (b x)
      (transverse (F x)) (vel α H F x) A)
    (hw : ClockContinuity.Coefficients α H f (q l) F b t) :
    FullEstimate α H f C J l m c F t a := by
  have hρ : f/16 ∈ Icc 0 (q l) := ⟨by linarith,by linarith⟩
  have hu := extended_bounds hf hjoin h
  have htime (x : X) (s : spanBox l) : oldTime α H F t x s ∈ Icc 0 T :=
    Icc_subset_Icc_left (ht x) (hw.change.range x _ s.property.2)
  let τ : X → spanBox l → Icc 0 T := fun x s => ⟨_,htime x s⟩
  have hct : Continuous (Function.uncurry τ) :=
    hw.change.back.subtype_mk (fun z => htime z.1 z.2)
  let _ : Nonempty (spanBox l) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  exact ⟨hs.lattice (τ:=τ) ha hb hl hr hρ hu J,
    hs.continuity (L:=rate α H f l F t) (U:=lapse α H l F t)
      ha hb hl hr hρ hct hw.frequency hw.reciprocal hu J⟩


theorem Source.of_estimates {cH τ P hi : ℝ}
    (hs : Source c l T a)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < lo) (hf : lo ≤ f) (hf' : f ≤ q l)
    (hr : Room α lo C (exponent α) c l m) (ht : 0 ≤ T-τ*l^40/P)
    (hT : 0 ≤ T)
    (hM : Continuous fun z : X × Icc 0 T => M z.1 z.2)
    (hB : Continuous fun z : X × Icc (T-τ*l^40/P) T => b z.1 z.2)
    (h : ∀ x, TimeChange.Estimates T P α cH J τ l (q l) S lo hi f (F x) (b x)) :
    ∃ t : X → ℝ,
      (∀ x, t x ∈ Ioo (T-τ*l^40/P) T ∧ lam f F x (t x) = q l ^ exponent α ∧
        ∀ r ∈ Icc (T-τ*l^40/P) T, lam f F x r = q l ^ exponent α → r = t x) ∧
      ClockContinuity.Coefficients α (q l*P) f (q l) F b t ∧
      FullEstimate α (q l*P) f C J l m c F t a ∧
      ClockCertificate α (q l*P) f l (exponent α) F t := by
  obtain ⟨t,ht₀,hw⟩ := ClockContinuity.of_estimates ht hT hM hB h
  exact ⟨t,fun x => ⟨(ht₀ x).1,(ht₀ x).2.1,(ht₀ x).2.2.1⟩,hw,
    hs.extended ha hb hl hf hf' hr (fun x => ht.trans (ht₀ x).1.1.le)
      (fun x => (ht₀ x).2.1) (fun x => (ht₀ x).2.2.2) hw,
    certificate (fun x => ht.trans (ht₀ x).1.1.le)
      (fun x => (ht₀ x).2.1) (fun x => (ht₀ x).2.2.2) hw⟩

end GsqgSingular.PreparedYoung

