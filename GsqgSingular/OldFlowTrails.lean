/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPair

@[expose] public section

/-!
# Aligning two independent partitions

A prefix bound is enough to pair two charged paths. The two paths may
have different jump times. At a cut both the budgets and the selector
are split, with no rounding of the charge.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory TorusFlow
set_option maxRecDepth 4096

variable {U V W : Velocity} {k d e η : ℝ → ℝ} {P : ℝ → Set Point}
    {a b c m n S : ℝ} {x y z p q : Point} {X Y F G : ℝ → Point}

theorem normE_neg (x : Point) : normE (-x) = normE x := by
  simp [normE,Stretch.length]

theorem normE_sub (x y : Point) : normE (x-y) ≤ normE x + normE y := by
  rw [sub_eq_add_neg]
  exact (normE_add _ _).trans_eq (by rw [normE_neg])

theorem normE_sub_swap (x y : Point) : normE (x-y) = normE (y-x) := by
  rw [← neg_sub y,normE_neg]

def Occupies (W : Velocity) (k : ℝ → ℝ) (P : ℝ → Set Point)
    (a : ℝ) (x : Point) (b m : ℝ) : Prop :=
  ∀ ⦃t z u⦄, Reach W k a x t z u → t ≤ b → u ≤ m → z ∈ P t

theorem Occupies.left (h : Occupies W k P a x c (m+n)) (hb : b ≤ c) (hn : 0 ≤ n) :
    Occupies W k P a x b m :=
  fun _ _ _ hr ht hm => h hr (ht.trans hb) (hm.trans (le_add_of_nonneg_right hn))

theorem Occupies.right (h : Occupies W k P a x c (m+n)) (hp : Reach W k a x b y m) :
    Occupies W k P b y c n :=
  fun _ _ _ hr ht hn => h (.trans hp hr) ht (add_le_add le_rfl hn)

theorem Occupies.arc (h : Occupies W k P a (X a) b (∫ t in a..b, d t))
    (hp : Piece W k a b X F d) (hc : c ∈ Icc a b) : X c ∈ P c :=
  h (.arc (hp.restrict le_rfl hc.1 hc.2)) hc.2 (hp.partial hc)

theorem Reach.instant (h : Reach W k a x b y m) (ht : b ≤ a) : normE (y-x) ≤ k a*m := by
  induction h with
  | @arc a b X F d p =>
    rw [le_antisymm ht p.time]
    simp [normE,Stretch.length]
  | jump _ hj => exact hj
  | @trans a b c x y z m n p q l r =>
    have hba := q.time.trans ht
    have hcb := ht.trans p.time
    have h₁ := l hba
    have h₂ := r hcb
    rw [le_antisymm hba p.time] at h₂
    rw [show z-x = (z-y)+(y-x) by abel,mul_add,add_comm (k a*m)]
    exact (normE_add _ _).trans (add_le_add h₂ h₁)

def ChordDomain (U V : Velocity) (P : ℝ → Set Point) (S : ℝ) : Prop :=
  Regular S U ∧ Regular S V ∧ (∀ t ∈ Icc 0 S, Convex ℝ (P t)) ∧
    ∀ t ∈ Icc 0 S, (0:Point) ∈ P t

theorem Piece.paired (h : Piece (blend U V η) k a b X F d)
    (h' : Piece (blend U V η) k a b Y G e)
    (hp : ChordDomain U V P S) (hs : Icc a b ⊆ Icc 0 S) (hη : Measurable η)
    (hw : ∀ᵐ t, t ∈ Icc 0 S → η t ∈ Icc 0 1)
    (hx : Occupies (blend U V η) k P a (X a) b (∫ t in a..b, d t))
    (hy : Occupies (blend U V η) k P a (Y a) b (∫ t in a..b, e t)) :
    Paired (samples U V P) S k a (X a-Y a) b (X b-Y b)
      ((∫ t in a..b, d t)+(∫ t in a..b, e t)) := by
  rw [← intervalIntegral.integral_add h.density h'.density]
  refine Paired.arc (E := F-G) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hη hw hs h.time h.path h'.path
    (fun _ hr => ⟨hx.arc h hr,hy.arc h' hr⟩) ?_ (h.density.add h'.density) ?_ ?_
  · filter_upwards [h.deriv,h'.deriv] with t htt htt' ht
    exact ((htt ht).sub (htt' ht)).congr_deriv (by rw [Pi.sub_apply]; abel)
  · filter_upwards [h.nonneg,h'.nonneg] with t ht ht' hr
    exact add_nonneg (ht hr) (ht' hr)
  · filter_upwards [h.force,h'.force] with t ht ht' hr
    rw [Pi.sub_apply,mul_add]
    exact (normE_sub _ _).trans (add_le_add (ht hr) (ht' hr))

theorem Reach.pair_piece (hY : Reach (blend U V η) k a p b q n)
    (hX : Piece (blend U V η) k a b X F d)
    (hp : ChordDomain U V P S) (hs : Icc a b ⊆ Icc 0 S) (hη : Measurable η)
    (hw : ∀ᵐ t, t ∈ Icc 0 S → η t ∈ Icc 0 1)
    (hx : Occupies (blend U V η) k P a (X a) b (∫ t in a..b, d t))
    (hy : Occupies (blend U V η) k P a p b n) :
    Paired (samples U V P) S k a (X a-p) b (X b-q) ((∫ t in a..b, d t)+n) := by
  induction hY with
  | arc h => exact hX.paired h hp hs hη hw hx hy
  | @jump a p q n hn he =>
    rw [intervalIntegral.integral_same,zero_add]
    refine .jump hp.1 V hp.2.2.2 hn ?_
    rw [show (X a-q)-(X a-p) = p-q by abel,normE_sub_swap]
    exact he
  | @trans a b c p r q m n h₁ h₂ l r' =>
    have hleft := hX.restrict le_rfl h₁.time h₂.time
    have hright := hX.restrict h₁.time h₂.time le_rfl
    have he := intervalIntegral.integral_add_adjacent_intervals hleft.density hright.density
    rw [← he] at hx ⊢
    rw [add_add_add_comm]
    exact (l hleft ((Icc_subset_Icc_right h₂.time).trans hs)
      (hx.left h₂.time hright.mass) (hy.left h₂.time h₂.nonneg)).trans
      (r' hright ((Icc_subset_Icc_left h₁.time).trans hs)
        (hx.right (.arc hleft)) (hy.right h₁))

theorem Reach.paired (hX : Reach (blend U V η) k a x b y m)
    (hY : Reach (blend U V η) k a p b q n)
    (hp : ChordDomain U V P S) (hs : Icc a b ⊆ Icc 0 S) (hη : Measurable η)
    (hw : ∀ᵐ t, t ∈ Icc 0 S → η t ∈ Icc 0 1)
    (hx : Occupies (blend U V η) k P a x b m)
    (hy : Occupies (blend U V η) k P a p b n) :
    Paired (samples U V P) S k a (x-p) b (y-q) (m+n) := by
  induction hX generalizing p q n with
  | arc h => exact hY.pair_piece h hp hs hη hw hx hy
  | @jump a x y m hm he =>
    refine .jump hp.1 V hp.2.2.2 (add_nonneg hm hY.nonneg) ?_
    rw [show (y-q)-(x-p) = (y-x)-(q-p) by abel,mul_add]
    exact (normE_sub _ _).trans (add_le_add he (hY.instant le_rfl))
  | @trans a b c x z y m n' h₁ h₂ l r =>
    obtain ⟨u,k₁,k₂,left,right,rfl⟩ := hY.split ⟨h₁.time,h₂.time⟩
    rw [add_add_add_comm]
    exact (l left ((Icc_subset_Icc_right h₂.time).trans hs)
      (hx.left h₂.time h₂.nonneg) (hy.left h₂.time right.nonneg)).trans
      (r right ((Icc_subset_Icc_left h₁.time).trans hs)
        (hx.right h₁) (hy.right left))

end GsqgSingular.OldFlow
end
