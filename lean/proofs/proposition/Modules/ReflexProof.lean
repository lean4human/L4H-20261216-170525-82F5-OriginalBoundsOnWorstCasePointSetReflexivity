import Target
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The alternating chain adapts the two-layer construction of Arkin et al.,
   arXiv:cs/0210003v2, Lemma 3.2. The peeling argument follows the
   splitting approach of Ackerman, Aichholzer and Keszegh and ElonSG's
   boundary-edge reduction (Lean4Human 82F7, issue 2, comment 7780742904). -/

namespace ReflexChain

noncomputable def liftY (t : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then t else if i % 2 = 1 then 3 else 0

noncomputable def pt (t : ℝ) (i : ℕ) : Pt66 :=
  (i, 2 * (i : ℝ)^2 + liftY t i)

def dent (i j k : ℕ) : Prop := j = i + 1 ∧ k = j + 1 ∧ j % 2 = 1

theorem height {t : ℝ} (ht : 0 < t) (ht' : t < 1) (i : ℕ) :
    0 ≤ liftY t i ∧ liftY t i ≤ 3 := by
  unfold liftY
  split_ifs <;> constructor <;> linarith

theorem formula (t : ℝ) (i j k : ℕ) :
    turn66 (pt t i) (pt t j) (pt t k) =
      ((k : ℝ) - i) * (2 * (j - (i : ℝ)) * (k - (j : ℝ)) - liftY t j) +
      (k - (j : ℝ)) * liftY t i + (j - (i : ℝ)) * liftY t k := by
  simp only [pt, turn66]
  ring

theorem orient {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {i j k : ℕ} (h : i < j) (g : j < k) :
    (dent i j k ∧ turn66 (pt t i) (pt t j) (pt t k) < 0) ∨
    (¬ dent i j k ∧ 0 < turn66 (pt t i) (pt t j) (pt t k)) := by
  rw [formula]
  have hi := height ht ht' i
  have hj := height ht ht' j
  have hk := height ht ht' k
  have u : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have v : (j : ℝ) + 1 ≤ k := by exact_mod_cast g
  by_cases hd : dent i j k
  · left
    refine ⟨hd, ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hd
    have lj : liftY t j = 3 := by simp [liftY, h₃, show j ≠ 0 by omega]
    have lk : liftY t k = 0 := by
      simp [liftY, show k ≠ 0 by omega, show k % 2 = 0 by omega]
    have li : liftY t i < 1 := by
      simp only [liftY, show i % 2 = 0 by omega]
      split_ifs <;> first | contradiction | assumption | norm_num
    rw [lj, lk, h₂, h₁]
    push_cast
    linarith
  right
  refine ⟨hd, ?_⟩
  have pos : 0 < 2 * ((j : ℝ) - i) * (k - (j : ℝ)) - liftY t j := by
    by_cases hh : j % 2 = 1
    · have gaps : i + 2 ≤ j ∨ j + 2 ≤ k := by unfold dent at hd; omega
      rcases gaps with ha | ha
      · have a : (i : ℝ) + 2 ≤ j := by exact_mod_cast ha
        nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr v)]
      · have a : (j : ℝ) + 2 ≤ k := by exact_mod_cast ha
        nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr a)]
    · rw [show liftY t j = 0 by simp [liftY, hh, show j ≠ 0 by omega]]
      nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (by linarith) pos) (mul_nonneg (by linarith) hi.1))
    (mul_nonneg (by linarith) hk.1)

theorem cycle (a b c : Pt66) : turn66 a b c = turn66 b c a := by
  unfold turn66
  ring

theorem flip (a b c : Pt66) : turn66 a b c = -turn66 c b a := by
  unfold turn66
  ring

theorem general {t : ℝ} (ht : 0 < t) (ht' : t < 1) (n : ℕ) :
    general66 (fun i : Fin n => pt t i.val) := by
  have inc : ∀ i j k : ℕ, i < j → j < k → turn66 (pt t i) (pt t j) (pt t k) ≠ 0 := by
    intro i j k h g
    rcases orient ht ht' h g with w | w
    · exact w.2.ne
    · exact w.2.ne'
  have dec : ∀ i j k : ℕ, k < j → j < i → turn66 (pt t i) (pt t j) (pt t k) ≠ 0 := by
    intro i j k h g
    rw [flip]
    exact neg_ne_zero.mpr (inc _ _ _ h g)
  constructor
  · intro i j h
    apply Fin.ext
    simpa only [pt, Nat.cast_inj] using congrArg Prod.fst h
  intro i j k hij hik hjk
  change turn66 (pt t i.val) (pt t j.val) (pt t k.val) ≠ 0
  by_cases hj : i.val < j.val ∧ j.val < k.val ∨ k.val < j.val ∧ j.val < i.val
  · rcases hj with h | h
    · exact inc _ _ _ h.1 h.2
    · exact dec _ _ _ h.1 h.2
  rw [cycle]
  by_cases hk : j.val < k.val ∧ k.val < i.val ∨ i.val < k.val ∧ k.val < j.val
  · rcases hk with h | h
    · exact inc _ _ _ h.1 h.2
    · exact dec _ _ _ h.1 h.2
  rw [cycle]
  rcases lt_or_gt_of_ne hik with h | h
  · exact dec _ _ _ (by omega) (by omega)
  · exact inc _ _ _ (by omega) (by omega)

end ReflexChain

namespace ReflexChain

theorem next_val {n : ℕ} (i : Fin n) :
    (next66 i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  change (i.val + 1) % n = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

theorem next_inj {n : ℕ} : Function.Injective (@next66 n) := by
  intro i j h
  have hh := congrArg Fin.val h
  rw [next_val, next_val] at hh
  split_ifs at hh <;> omega

theorem next_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    next66 (next66 i) ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  rw [next_val, next_val] at hh
  split_ifs at hh <;> omega

noncomputable def shape {n : ℕ} (t : ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  pt t (π i).val

theorem area_diff {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (s t : ℝ) (he : twiceArea66 (shape s π) = twiceArea66 (shape t π)) : s = t := by
  obtain ⟨j, hj⟩ := π.surjective ⟨0, by omega⟩
  obtain ⟨i, hi⟩ := (Finite.surjective_of_injective next_inj) j
  have hv (k : Fin n) : (π k).val = 0 ↔ k = j := by
    rw [← π.injective.eq_iff, hj]
    exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  have delta (k : Fin n) :
      liftY s (π k).val - liftY t (π k).val = if k = j then s-t else 0 := by
    unfold liftY
    simp only [hv]
    split <;> simp
  have term (k : Fin n) :
      turn66 (0,0) (shape s π k) (shape s π (next66 k)) -
      turn66 (0,0) (shape t π k) (shape t π (next66 k)) =
      (if k = i then (π i).val * (s-t) else 0) -
      (if k = j then (π (next66 j)).val * (s-t) else 0) := by
    simp only [shape, pt, turn66, sub_zero]
    calc
      _ = (π k).val * (liftY s (π (next66 k)).val - liftY t (π (next66 k)).val) -
          (π (next66 k)).val * (liftY s (π k).val - liftY t (π k).val) := by ring
      _ = _ := by
        simp only [delta, show next66 k = j ↔ k = i by rw [← hi, next_inj.eq_iff]]
        rw [mul_ite, mul_ite, mul_zero, mul_zero]
        congr 1
        · split <;> grind
        · split <;> grind
  unfold twiceArea66 at he
  have hh := sub_eq_zero.mpr he
  rw [← Finset.sum_sub_distrib] at hh
  simp_rw [term] at hh
  rw [Finset.sum_sub_distrib] at hh
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  rw [← sub_mul, mul_eq_zero] at hh
  rcases hh with h | h
  · have eq : i = next66 j := π.injective (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h)))
    exact (next_two hn i (by rw [hi, ← eq])).elim
  exact sub_eq_zero.mp h

theorem choose_height {n : ℕ} (hn : 3 ≤ n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ π : Equiv.Perm (Fin n), twiceArea66 (shape t π) ≠ 0 := by
  classical
  have aux (S : Finset (Equiv.Perm (Fin n))) :
      ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < u →
        ∀ π ∈ S, twiceArea66 (shape t π) ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
    | @insert π S _ ih =>
      obtain ⟨u, hu, hu', good⟩ := ih
      by_cases bad : ∃ w : ℝ, 0 < w ∧ w < u ∧ twiceArea66 (shape w π) = 0
      · obtain ⟨w, hw, hw', hw0⟩ := bad
        refine ⟨w, hw, hw'.le.trans hu', ?_⟩
        intro t ht ht' σ hσ
        rcases Finset.mem_insert.mp hσ with rfl | hσ
        · intro e
          exact ht'.ne (area_diff hn _ _ _ (e.trans hw0.symm))
        exact good t ht (ht'.trans hw') σ hσ
      · refine ⟨u, hu, hu', ?_⟩
        intro t ht ht' σ hσ
        rcases Finset.mem_insert.mp hσ with rfl | hσ
        · exact fun e => bad ⟨t, ht, ht', e⟩
        exact good t ht ht' σ hσ
  obtain ⟨u, hu, hu', good⟩ := aux Finset.univ
  exact ⟨u/2, by linarith, by linarith, fun π =>
    good _ (by linarith) (by linarith) π (Finset.mem_univ _)⟩

end ReflexChain

namespace ReflexChain

theorem cross_of_turns {a b c d : Pt66}
    (abc : 0 < turn66 a b c) (abd : 0 < turn66 a b d)
    (acd : 0 < turn66 a c d) (bcd : 0 < turn66 b c d) :
    ¬ Disjoint (openSegment ℝ a c) (openSegment ℝ b d) := by
  let s := turn66 b c d + turn66 a b d
  have hs : 0 < s := add_pos bcd abd
  have he : turn66 a c d + turn66 a b c = s := by
    unfold s turn66
    ring
  -- The two pairs of opposite triangle areas have the same sum.
  let z := (turn66 b c d / s) • a + (turn66 a b d / s) • c
  have hz : z ∈ openSegment ℝ a c :=
    ⟨_, _, div_pos bcd hs, div_pos abd hs, by rw [← add_div]; exact div_self hs.ne', rfl⟩
  have hw : z ∈ openSegment ℝ b d := by
    refine ⟨_, _, div_pos acd hs, div_pos abc hs, ?_, ?_⟩
    · rw [← add_div, he, div_self hs.ne']
    · apply Prod.ext
      · change turn66 a c d / s * b.1 + turn66 a b c / s * d.1 =
          turn66 b c d / s * a.1 + turn66 a b d / s * c.1
        unfold turn66
        ring
      · change turn66 a c d / s * b.2 + turn66 a b c / s * d.2 =
          turn66 b c d / s * a.2 + turn66 a b d / s * c.2
        unfold turn66
        ring
  exact fun hd => Set.disjoint_left.mp hd hz hw

theorem cross {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hijk : ¬ dent i j k) (hjkl : ¬ dent j k l) :
    ¬ Disjoint (openSegment ℝ (pt t i) (pt t k)) (openSegment ℝ (pt t j) (pt t l)) := by
  have pos {a b c : ℕ} (hab : a < b) (hbc : b < c) (hd : ¬ dent a b c) :
      0 < turn66 (pt t a) (pt t b) (pt t c) :=
    ((orient ht ht' hab hbc).resolve_left fun h => hd h.1).2
  exact cross_of_turns (pos hij hjk hijk)
    (pos hij (hjk.trans hkl) (by unfold dent; omega))
    (pos (hij.trans hjk) hkl (by unfold dent; omega))
    (pos hjk hkl hjkl)

end ReflexChain

namespace ReflexChain

def C (a b c : ℕ) : Prop :=
  a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b

def X (i j k l : ℕ) : Prop := C i k j ↔ ¬ C i l j

theorem C_cycle (a b c : ℕ) : C a b c ↔ C b c a := by
  unfold C
  omega

theorem X_swap {i j k l : ℕ} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    X i j k l ↔ X k l i j := by
  unfold X C
  omega

private theorem change_edge (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b)
    (h : P a ↔ ¬ P b) : ∃ i, a ≤ i ∧ i < b ∧ (P i ↔ ¬ P (i + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd h (by tauto)
  | succ b hab ih =>
    by_cases h' : P b ↔ ¬ P (b + 1)
    · exact ⟨b, hab, Nat.lt_succ_self b, h'⟩
    obtain ⟨i, hai, hib, hi⟩ := ih (by tauto)
    exact ⟨i, hai, hib.trans (Nat.lt_succ_self b), hi⟩

/-- Alternating endpoints of vertex-disjoint paths force alternating edges. -/
theorem cross_paths {v w : ℕ → ℕ} {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (hne : ∀ i j, a ≤ i → i ≤ b → c ≤ j → j ≤ d → v i ≠ w j)
    (h : X (v a) (v b) (w c) (w d)) :
    ∃ i j, a ≤ i ∧ i < b ∧ c ≤ j ∧ j < d ∧ X (v i) (v (i+1)) (w j) (w (j+1)) := by
  obtain ⟨j, hj, hj', he⟩ := change_edge (fun j => C (v a) (w j) (v b)) hcd h
  have hswap (i : ℕ) (hi : a ≤ i) (hi' : i ≤ b) :
      v i ≠ w j ∧ v i ≠ w (j + 1) :=
    ⟨hne i j hi hi' hj hj'.le, hne i (j+1) hi hi' (by omega) hj'⟩
  have hs := X_swap (hswap a le_rfl hab).1 (hswap a le_rfl hab).2
    (hswap b hab le_rfl).1 (hswap b hab le_rfl).2
  obtain ⟨i, hi, hi', hx⟩ :=
    change_edge (fun i => C (w j) (v i) (w (j+1))) hab (hs.mp he)
  have h₁ := hswap i hi hi'.le
  have h₂ := hswap (i+1) (by omega) hi'
  exact ⟨i, j, hi, hi', hj, hj', (X_swap h₁.1 h₁.2 h₂.1 h₂.2).mpr hx⟩

def NoCross (v : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i → i+1 < j → j < b → ¬ X (v i) (v (i+1)) (v j) (v (j+1))

theorem no_cross_subpaths {v : ℕ → ℕ} {a b i j k l : ℕ}
    (hinj : Set.InjOn v (Set.Icc a b)) (hnc : NoCross v a b)
    (hai : a ≤ i) (hij : i ≤ j) (hjk : j < k) (hkl : k ≤ l) (hlb : l ≤ b) :
    ¬ X (v i) (v j) (v k) (v l) := by
  have hne : ∀ r s, i ≤ r → r ≤ j → k ≤ s → s ≤ l → v r ≠ v s := by
    intro r s hir hrj hks hsl hrs
    have : r = s := hinj (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Set.mem_Icc.mpr ⟨by omega, by omega⟩) hrs
    omega
  intro h
  obtain ⟨r, s, hr, hr', hs, hs', hx⟩ := cross_paths hij hkl hne h
  exact hnc r s (by omega) (by omega) (by omega) hx

private theorem same_side {i j k l : ℕ} (hij : i ≠ j)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h : ¬ X i j k l) : C k i j ↔ C l i j := by
  have hk : C k i j ↔ ¬ C i k j := by unfold C; omega
  have hl : C l i j ↔ ¬ C i l j := by unfold C; omega
  unfold X at h
  rw [hk, hl]
  tauto

theorem path_turn {v : ℕ → ℕ} {a y b : ℕ}
    (hinj : Set.InjOn v (Set.Icc a b)) (hnc : NoCross v a b)
    (hay : a < y) (hyb : y < b) :
    C (v a) (v y) (v b) ↔ C (v (y-1)) (v y) (v (y+1)) := by
  have ne (i j : ℕ) (hi : a ≤ i) (h : i < j) (hj : j ≤ b) : v i ≠ v j :=
    fun he => h.ne (hinj (Set.mem_Icc.mpr ⟨hi, h.le.trans hj⟩)
      (Set.mem_Icc.mpr ⟨hi.trans h.le, hj⟩) he)
  have h₁ := no_cross_subpaths (i := a) (j := y-1) (k := y) (l := b)
    hinj hnc le_rfl (by omega) (by omega) hyb.le le_rfl
  have h₂ := no_cross_subpaths (i := y-1) (j := y) (k := y+1) (l := b)
    hinj hnc (by omega) (by omega) (by omega) hyb le_rfl
  have hay' := ne a y le_rfl hay hyb.le
  have hab' := ne a b le_rfl (hay.trans hyb) le_rfl
  have hpy := ne (y-1) y (by omega) (by omega) hyb.le
  have hpb := ne (y-1) b (by omega) (by omega) le_rfl
  have hyb' := ne y b hay.le hyb le_rfl
  have hs := mt (X_swap hay' hab' hpy hpb).mpr h₁
  have hleft := same_side hyb' hay'.symm hpy.symm hab'.symm hpb.symm hs
  have hright := same_side hpy (ne (y-1) (y+1) (by omega) (by omega) hyb)
    hpb (ne y (y+1) hay.le (by omega) hyb) hyb' h₂
  exact hleft.trans ((C_cycle _ _ _).symm.trans (hright.symm.trans (C_cycle _ _ _)))

end ReflexChain

namespace ReflexChain

def Outer (n a : ℕ) : Prop := a % 2 = 0 ∨ a+1=n

def Ahead (n x y : ℕ) : Prop :=
  ∀ z, z < n → Outer n z → ¬ C x z y

def Bridge (a b : ℕ) : Prop := (a%2=0 ∧ a+2=b) ∨ (b%2=0 ∧ b+2=a)

structure Loop (n : ℕ) (v : ℕ → ℕ) : Prop where
  size : 4 ≤ n
  lt : ∀ i, v i < n
  periodic : ∀ i, v (i+n) = v i
  inj : ∀ i j, i < j → j < i+n → v i ≠ v j
  onto : ∀ i x, x < n → ∃ j, i ≤ j ∧ j < i+n ∧ v j = x
  edge : ∀ i j, i+1 < j → j+1 < i+n → X (v i) (v (i+1)) (v j) (v (j+1)) →
    Bridge (v i) (v (i+1)) ∨ Bridge (v j) (v (j+1))

structure Gap (n : ℕ) (v : ℕ → ℕ) (a b : ℕ) : Prop where
  lt : a < b
  short : b < a+n
  left : Outer n (v a)
  right : Outer n (v b)
  inner : ∀ i, a < i → i < b → ¬ Outer n (v i)

end ReflexChain

namespace Peel
open Finset

noncomputable def wedge (a b : Pt66) := turn66 (0,0) a b

structure Walk (S : Finset Pt66) (p q : Pt66) (m : ℕ) where
  v : ℕ → Pt66
  bad : Finset ℕ
  start : v 0 = p
  stop : v m = q
  inside : ∀ i, i ≤ m → v i ∈ S
  inj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j
  apart : ∀ i j, i < m → j < m → i ≠ j →
    Disjoint (openSegment ℝ (v i) (v (i+1))) (openSegment ℝ (v j) (v (j+1)))
  area : (∑ i ∈ range m, wedge (v i) (v (i+1))) + wedge q p ≤ 0
  count : 2 * bad.card + 1 ≤ m
  good : ∀ i, i+2 ≤ m → i ∉ bad → turn66 (v i) (v (i+1)) (v (i+2)) ≤ 0

theorem lin_turn (p q a b : Pt66) (r s : ℝ) (hrs : r+s=1) :
    turn66 p q (r • a + s • b) = r * turn66 p q a + s * turn66 p q b := by
  simp only [turn66, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show r = 1 - s by linarith]
  ring

theorem side_pos {L : Pt66 → ℝ}
    (lin : ∀ a b : Pt66, ∀ r s : ℝ, r+s=1 → L (r • a + s • b) = r * L a + s * L b)
    {a b z : Pt66} (h : z ∈ openSegment ℝ a b)
    (ha : 0 ≤ L a) (hb : 0 ≤ L b) (hs : 0 < L a ∨ 0 < L b) :
    0 < L z := by
  obtain ⟨r,s,hr,hs',hrs,rfl⟩ := h
  rw [lin _ _ _ _ hrs]
  rcases hs with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos hr h) (mul_nonneg hs'.le hb)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le ha) (mul_pos hs' h)

variable {S : Finset Pt66} {p q : Pt66} {m : ℕ}

theorem Walk.edge (W : Walk S p q m) (hm : 2 ≤ m)
    (hs : ∀ x ∈ S, x ≠ p → x ≠ q → 0 < turn66 p q x)
    (i : ℕ) (hi : i < m) :
    Disjoint (openSegment ℝ (W.v i) (W.v (i+1))) (openSegment ℝ q p) := by
  have pos (j : ℕ) (hj : j ≠ 0) (hj' : j < m) : 0 < turn66 p q (W.v j) :=
    hs _ (W.inside _ hj'.le)
      (fun e => hj (W.inj j 0 hj'.le (by omega) (e.trans W.start.symm)))
      (fun e => hj'.ne (W.inj j m hj'.le le_rfl (e.trans W.stop.symm)))
  have nn (j : ℕ) (hj : j ≤ m) : 0 ≤ turn66 p q (W.v j) := by
    by_cases h : j = 0
    · rw [h, W.start]
      simp [turn66]
    by_cases h' : j = m
    · rw [h', W.stop]
      simp [turn66, mul_comm]
    exact (pos j h (by omega)).le
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hp := side_pos (lin_turn p q) hz (nn i hi.le) (nn (i+1) hi)
    (by by_cases h : i = 0
        · exact Or.inr (pos _ (by omega) (by omega))
        · exact Or.inl (pos _ h hi))
  obtain ⟨r,s,_,_,h,rfl⟩ := hz'
  rw [lin_turn _ _ _ _ _ _ h] at hp
  simp [turn66, mul_comm] at hp

theorem Walk.closedArea (W : Walk S p q m) :
    twiceArea66 (fun i : Fin (m+1) => W.v i.val) ≤ 0 := by
  let f (i : ℕ) := wedge (W.v i) (W.v (if i < m then i+1 else 0))
  have he : twiceArea66 (fun i : Fin (m+1) => W.v i.val) =
      ∑ i : Fin (m+1), f i.val := by
    apply sum_congr rfl
    intro i _
    dsimp [f, wedge]
    simp only [ReflexChain.next_val, Nat.add_lt_add_iff_right]
  rw [he, Fin.sum_univ_eq_sum_range, sum_range_succ]
  have e : ∑ i ∈ range m, f i = ∑ i ∈ range m, wedge (W.v i) (W.v (i+1)) := by
    apply sum_congr rfl
    intro i hi
    simp [f, mem_range.mp hi]
  rw [e, show f m = wedge q p by simp [f, W.start, W.stop]]
  exact W.area

end Peel

namespace Peel

open Finset ReflexChain

variable {S : Finset Pt66} {p q : Pt66} {m : ℕ}

theorem Walk.closedSimple (W : Walk S p q m) (hm : 2 ≤ m)
    (hs : ∀ x ∈ S, x ≠ p → x ≠ q → 0 < turn66 p q x) :
    simple66 (fun i : Fin (m+1) => W.v i.val) := by
  intro i j hn
  dsimp only
  simp only [next_val, Nat.add_lt_add_iff_right]
  by_cases a : i.val < m
  · rw [ite_eq_left a]
    by_cases b : j.val < m
    · rw [ite_eq_left b]
      exact W.apart _ _ a b (fun h => hn (Fin.ext h))
    rw [ite_eq_right b, show j.val = m by omega, W.start, W.stop]
    exact W.edge hm hs _ a
  have b : j.val < m := by omega
  rw [ite_eq_right a, ite_eq_left b, show i.val = m by omega, W.start, W.stop]
  exact (W.edge hm hs _ b).symm

theorem Walk.closedCount (W : Walk S p q m) (hm : 2 ≤ m)
    (hs : ∀ x ∈ S, x ≠ p → x ≠ q → 0 < turn66 p q x) :
    2 * reflex66 (fun i : Fin (m+1) => W.v i.val) + 1 ≤ m := by
  classical
  have pos (i : ℕ) (hi : 0 < i) (hi' : i < m) : 0 < turn66 p q (W.v i) :=
    hs _ (W.inside _ hi'.le)
      (fun e => hi.ne' (W.inj i 0 hi'.le (by omega) (e.trans W.start.symm)))
      (fun e => hi'.ne (W.inj i m hi'.le le_rfl (e.trans W.stop.symm)))
  suffices h : reflex66 (fun i : Fin (m+1) => W.v i.val) ≤ W.bad.card by
    have := W.count
    omega
  unfold reflex66
  apply card_le_card_of_injOn Fin.val
  · intro i hi
    have h := (mem_filter.mp hi).2
    change i.val ∈ W.bad
    by_contra e
    apply not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos _ W.closedArea) h
    dsimp only
    simp only [next_val, Nat.add_lt_add_iff_right]
    by_cases a : i.val < m
    · rw [ite_eq_left a]
      by_cases b : i.val + 1 < m
      · rw [ite_eq_left b]
        exact W.good _ b e
      rw [ite_eq_right b, show i.val + 1 = m by omega, W.start, W.stop, ReflexChain.flip]
      exact neg_nonpos.mpr (pos _ (by omega) a).le
    rw [ite_eq_right a, ite_eq_left (show 0 < m by omega), show i.val = m by omega, W.start, W.stop]
    rw [ReflexChain.flip, cycle]
    exact neg_nonpos.mpr (pos 1 (by omega) (by omega)).le
  exact Fin.val_injective.injOn

theorem Walk.order {x : Fin (m+1) → Pt66}
    (W : Walk (univ.image x) p q m) :
    ∃ σ : Equiv.Perm (Fin (m+1)), x ∘ σ = fun i => W.v i.val := by
  classical
  have hh (i : Fin (m+1)) : ∃ j, x j = W.v i.val := by
    obtain ⟨j,_,h⟩ := mem_image.mp (W.inside i.val (by omega))
    exact ⟨j,h⟩
  choose f hf using hh
  have hinj : Function.Injective f := by
    intro i j e
    exact Fin.ext (W.inj _ _ (by omega : i.val ≤ m) (by omega : j.val ≤ m)
      ((hf i).symm.trans ((congrArg x e).trans (hf j))))
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, funext hf⟩

end Peel

namespace Peel
open Finset

theorem base {S : Finset Pt66} {p q : Pt66} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hs : ∀ x ∈ S, x ≠ p → x ≠ q → 0 < turn66 p q x) (hn : S.card ≤ 3) :
    Nonempty (Walk S p q (S.card - 1)) := by
  classical
  have hq' : q ∈ S.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
  have hsize := card_pos.mpr (show (S.erase p).Nonempty from ⟨q, hq'⟩)
  rw [card_erase_of_mem hp] at hsize
  by_cases htwo : S.card = 2
  · rw [show S.card - 1 = 1 by omega]
    let v : ℕ → Pt66 := fun i => if i = 0 then p else q
    refine ⟨⟨v, ∅, rfl, rfl, ?_, ?_, ?_, ?_, by simp, ?_⟩⟩
    · intro i hi
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · exact hp
      · exact hq
    · intro i j hi hj
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
        rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;>
          simp [v, hpq, hpq.symm]
    · intro i j hi hj hij
      omega
    · rw [sum_range_succ, sum_range_zero, zero_add]
      change wedge p q + wedge q p ≤ 0
      exact le_of_eq (by unfold wedge turn66; ring)
    · intro i hi
      omega
  have hne : ((S.erase p).erase q).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hq', card_erase_of_mem hp]
    omega
  obtain ⟨r, hr⟩ := hne
  obtain ⟨hrq, hr'⟩ := mem_erase.mp hr
  obtain ⟨hrp, hrS⟩ := mem_erase.mp hr'
  have ht := hs r hrS hrp hrq
  have hturn : turn66 p r q ≤ 0 := by
    rw [show turn66 p r q = -turn66 p q r by unfold turn66; ring]
    exact neg_nonpos.mpr ht.le
  have hdis : Disjoint (openSegment ℝ p r) (openSegment ℝ r q) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hc : 0 < turn66 q r p := by
      rw [show turn66 q r p = turn66 p q r by unfold turn66; ring]
      exact ht
    have hh := side_pos (lin_turn q r) hz hc.le (by simp [turn66, mul_comm]) (Or.inl hc)
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz'
    rw [lin_turn _ _ _ _ _ _ hab] at hh
    simp [turn66, mul_comm] at hh
  rw [show S.card - 1 = 2 by omega]
  let v : ℕ → Pt66 := fun i => if i = 0 then p else if i = 1 then r else q
  refine ⟨⟨v, ∅, rfl, rfl, ?_, ?_, ?_, ?_, by simp, ?_⟩⟩
  · intro i hi
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact hp
    · exact hrS
    · exact hq
  · intro i j hi hj
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;>
      rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;>
        simp [v, hpq, hpq.symm, hrq, hrq.symm, hrp, hrp.symm]
  · intro i j hi hj hij
    rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdis
    · exact hdis.symm
  · rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    change wedge p r + wedge r q + wedge q p ≤ 0
    rw [show wedge p r + wedge r q + wedge q p = turn66 p r q by
      unfold wedge turn66
      ring]
    exact hturn
  · intro i hi _
    obtain rfl : i = 0 := by omega
    exact hturn

end Peel

namespace Peel

noncomputable def line (p q t : Pt66) (c : ℝ) (x : Pt66) : ℝ :=
  turn66 p t x - c * turn66 t q x

private lemma cyclic (x y z : Pt66) : turn66 x y z = turn66 y z x := by
  unfold turn66
  ring

private lemma swap (x y z : Pt66) : turn66 x y z = -turn66 y x z := by
  unfold turn66
  ring

private lemma wedge_identity (o a b x y : Pt66) :
    turn66 o a x * turn66 o b y - turn66 o a y * turn66 o b x =
      turn66 o a b * turn66 o x y := by
  unfold turn66
  ring

private lemma radial {T : Finset Pt66} (hT : T.Nonempty)
    (o : Pt66) (D N : Pt66 → ℝ) {w : ℝ} (hw : 0 < w)
    (hd : ∀ x ∈ T, 0 < D x)
    (hdet : ∀ x y, N x * D y - N y * D x = -(w * turn66 o x y))
    (hg : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → turn66 o x y ≠ 0) :
    ∃ x ∈ T, ∀ y ∈ T, y ≠ x → 0 < turn66 o x y := by
  obtain ⟨x, hx, hmin⟩ := T.exists_min_image (fun x => N x / D x) hT
  refine ⟨x, hx, fun y hy hne => ?_⟩
  have hle := (div_le_div_iff₀ (hd x hx) (hd y hy)).mp (hmin y hy)
  have hnon := sub_nonpos.mpr hle
  rw [hdet, neg_nonpos] at hnon
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hnon hw) (hg x hx y hy hne.symm).symm

private lemma gap (T : Finset Pt66) (f : Pt66 → ℝ) (a : ℝ)
    (ha : ∀ x ∈ T, a < f x) :
    ∃ c : ℝ, a < c ∧ ∀ x ∈ T, c < f x := by
  by_cases h : T.Nonempty
  · obtain ⟨y, hy, hmin⟩ := T.exists_min_image f h
    obtain ⟨c, h1, h2⟩ := exists_between (ha y hy)
    exact ⟨c, h1, fun x hx => lt_of_lt_of_le h2 (hmin x hx)⟩
  · exact ⟨a + 1, lt_add_one a, fun x hx => (h ⟨x, hx⟩).elim⟩

private lemma separate {T : Finset Pt66} (U V : Pt66 → ℝ)
    (hV : ∃ x ∈ T, 0 < V x)
    (hone : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U x ≤ 0 → 0 < U y)
    (hside : ∀ x ∈ T, U x ≤ 0 → 0 < V x)
    (huniq : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U x * V y - U y * V x ≠ 0) :
    ∃ r ∈ T, 0 < V r ∧ (∀ x ∈ T, x ≠ r → 0 < U x) ∧
      ∃ c : ℝ, 0 < c ∧ U r - c * V r < 0 ∧
        ∀ x ∈ T, x ≠ r → 0 < U x - c * V x := by
  classical
  let B := T.filter (fun x => 0 < V x)
  let f := fun x => U x / V x
  obtain ⟨z, hz, hzv⟩ := hV
  have hB : B.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hzv⟩⟩
  obtain ⟨r, hr, hmin⟩ := B.exists_min_image f hB
  obtain ⟨hrt, hrv⟩ := Finset.mem_filter.mp hr
  have hstrict (x) (hx : x ∈ B) (hne : x ≠ r) : f r < f x := by
    obtain ⟨hxt, hxv⟩ := Finset.mem_filter.mp hx
    refine lt_of_le_of_ne (hmin x hx) (fun he => ?_)
    exact huniq r hrt x hxt hne.symm (sub_eq_zero.mpr ((div_eq_div_iff hrv.ne' hxv.ne').mp he))
  have hu (x) (hx : x ∈ T) (hne : x ≠ r) : 0 < U x := by
    by_contra! h
    have hxv := hside x hx h
    have hru := hone x hx r hrt hne h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h hxv.le))
      (lt_trans (div_pos hru hrv) (hstrict x (Finset.mem_filter.mpr ⟨hx, hxv⟩) hne))
  have hgap (x) (hx : x ∈ B.erase r) : max 0 (f r) < f x := by
    obtain ⟨hne, hxb⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxt, hxv⟩ := Finset.mem_filter.mp hxb
    exact max_lt (div_pos (hu x hxt hne) hxv) (hstrict x hxb hne)
  obtain ⟨c, hlow, hhigh⟩ := gap (B.erase r) f _ hgap
  obtain ⟨hc, hrc⟩ := max_lt_iff.mp hlow
  refine ⟨r, hrt, hrv, hu, c, hc, sub_neg.mpr ((div_lt_iff₀ hrv).mp hrc), ?_⟩
  intro x hx hne
  apply sub_pos.mpr
  by_cases h : 0 < V x
  · exact (lt_div_iff₀ h).mp (hhigh x (Finset.mem_erase.mpr
      ⟨hne, Finset.mem_filter.mpr ⟨hx, h⟩⟩))
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt h)) (hu x hx hne)

-- The two radial minima leave at most one point on the wrong side of pt.
-- The ratio selection above chooses exactly one point beyond the separator.
theorem split {S : Finset Pt66} {p q : Pt66}
    (hg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → turn66 x y z ≠ 0)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hs : ∀ x ∈ S, x ≠ p → x ≠ q → 0 < turn66 p q x)
    (hn : 4 ≤ S.card) :
    ∃ t r : Pt66, t ∈ S ∧ r ∈ S ∧ t ≠ p ∧ t ≠ q ∧ r ≠ p ∧ r ≠ q ∧ t ≠ r ∧
      0 < turn66 t q r ∧
      (∀ x ∈ S, x ≠ r → x ≠ q → x ≠ p → x ≠ t → 0 < turn66 p t x) ∧
      ∃ c : ℝ, 0 < c ∧ line p q t c t = 0 ∧ line p q t c q < 0 ∧
        line p q t c r < 0 ∧ ∀ x ∈ S, x ≠ r → x ≠ q → x ≠ t → 0 < line p q t c x := by
  classical
  let A := (S.erase p).erase q
  have ma (x) : x ∈ A ↔ x ≠ q ∧ x ≠ p ∧ x ∈ S := by
    simp only [A, Finset.mem_erase]
  have hA : 2 ≤ A.card := by
    dsimp [A]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hd (x) (hx : x ∈ A) : 0 < turn66 p q x := by
    obtain ⟨hxq, hxp, hxs⟩ := (ma x).mp hx
    exact hs x hxs hxp hxq
  obtain ⟨a, ha⟩ := hne
  have detq (x y : Pt66) :
      turn66 q a x * turn66 p q y - turn66 q a y * turn66 p q x =
        -(turn66 p q a * turn66 q x y) := by
    rw [swap p q y, swap p q x, cyclic p q a]
    linear_combination -wedge_identity q a p x y
  have gq (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hne' : x ≠ y) :
      turn66 q x y ≠ 0 := by
    obtain ⟨hxq, _, hxs⟩ := (ma x).mp hx
    obtain ⟨hyq, _, hys⟩ := (ma y).mp hy
    exact hg q hq x hxs y hys hxq.symm hyq.symm hne'
  obtain ⟨b, hb, hbmin⟩ := radial (T := A) ⟨a, ha⟩ q (turn66 p q) (turn66 q a)
    (hd a ha) hd detq gq
  have hB : (A.erase b).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hb]
    omega
  have detp (x y : Pt66) :
      turn66 p a x * turn66 p q y - turn66 p a y * turn66 p q x =
        -(turn66 p q a * turn66 p x y) := by
    rw [wedge_identity, ← cyclic q p a, swap q p, neg_mul]
  have gp (x) (hx : x ∈ A.erase b) (y) (hy : y ∈ A.erase b) (hne' : x ≠ y) :
      turn66 p x y ≠ 0 := by
    obtain ⟨_, hxp, hxs⟩ := (ma x).mp (Finset.mem_erase.mp hx).2
    obtain ⟨_, hyp, hys⟩ := (ma y).mp (Finset.mem_erase.mp hy).2
    exact hg p hp x hxs y hys hxp.symm hyp.symm hne'
  obtain ⟨t, ht, htmin⟩ := radial hB p (turn66 p q) (turn66 p a) (hd a ha)
    (fun x hx => hd x (Finset.mem_erase.mp hx).2) detp gp
  obtain ⟨htb, hta⟩ := Finset.mem_erase.mp ht
  obtain ⟨htq, htp, hts⟩ := (ma t).mp hta
  have hvb : 0 < turn66 t q b := by
    rw [cyclic]
    exact hbmin t hta htb
  let T := A.erase t
  have bad (x) (hx : x ∈ T) (h : turn66 p t x ≤ 0) : x = b := by
    obtain ⟨hxt, hxa⟩ := Finset.mem_erase.mp hx
    exact of_not_not (fun hxb => not_lt_of_ge h
      (htmin x (Finset.mem_erase.mpr ⟨hxb, hxa⟩) hxt))
  have hdet (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hxy : x ≠ y) :
      turn66 p t x * turn66 t q y - turn66 p t y * turn66 t q x ≠ 0 := by
    obtain ⟨hxt, hxa⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyt, hya⟩ := Finset.mem_erase.mp hy
    have h := hg t hts x ((ma x).mp hxa).2.2 y ((ma y).mp hya).2.2 hxt.symm hyt.symm hxy
    rw [swap p t x, swap p t y, neg_mul, neg_mul, neg_sub_neg, ← neg_sub, wedge_identity, cyclic t p q]
    exact neg_ne_zero.mpr (mul_ne_zero (hd t hta).ne' h)
  obtain ⟨r, hr, hrv, hru, c, hc, hcr, hpos⟩ := separate (T := T)
    (turn66 p t) (turn66 t q) ⟨b, Finset.mem_erase.mpr ⟨htb.symm, hb⟩, hvb⟩
    (fun x hx y hy hxy h => lt_of_not_ge (fun h' => hxy ((bad x hx h).trans (bad y hy h').symm)))
    (fun x hx h => (bad x hx h).symm ▸ hvb) hdet
  obtain ⟨hrt, hra⟩ := Finset.mem_erase.mp hr
  obtain ⟨hrq, hrp, hrs⟩ := (ma r).mp hra
  refine ⟨t, r, hts, hrs, htp, htq, hrp, hrq, hrt.symm, hrv, ?_, c, hc, ?_, ?_, hcr, ?_⟩
  · exact fun x hx hxr hxq hxp hxt =>
      hru x (Finset.mem_erase.mpr ⟨hxt, (ma x).mpr ⟨hxq, hxp, hx⟩⟩) hxr
  · unfold line turn66
    ring
  · have he : line p q t c q = -turn66 p q t := by unfold line turn66; ring
    rw [he]
    exact neg_neg_of_pos (hd t hta)
  · intro x hx hxr hxq hxt
    by_cases hxp : x = p
    · subst x
      have he : line p q t c p = c * turn66 p q t := by unfold line turn66; ring
      rw [he]
      exact mul_pos hc (hd t hta)
    exact hpos x (Finset.mem_erase.mpr ⟨hxt, (ma x).mpr ⟨hxq, hxp, hx⟩⟩) hxr

end Peel

namespace Peel
open Finset
open scoped Classical

private theorem lastEdges {t q r : Pt66} (h : 0 < turn66 t q r) :
    Disjoint (openSegment ℝ t r) (openSegment ℝ r q) := by
  have ht : 0 < turn66 q r t := by
    rwa [show turn66 q r t = turn66 t q r by unfold turn66; ring]
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hp := side_pos (lin_turn q r) hz ht.le (by simp [turn66, mul_comm]) (Or.inl ht)
  obtain ⟨a,b,_,_,hab,rfl⟩ := hz'
  rw [lin_turn _ _ _ _ _ _ hab] at hp
  simp [turn66, mul_comm] at hp

private theorem areaStep {p q t r : Pt66} {a : ℝ}
    (h : a + wedge t p ≤ 0) (hr : 0 < turn66 t q r) (ht : 0 < turn66 p q t) :
    a + wedge t r + wedge r q + wedge q p ≤ 0 := by
  have he : wedge t r + wedge r q + wedge q p =
      wedge t p - turn66 t q r - turn66 p q t := by
    unfold wedge turn66
    ring
  linarith only [h, hr, ht, he]

private theorem line_lin (p q t : Pt66) (c : ℝ) (a b : Pt66) (r s : ℝ) (hrs : r + s = 1) :
    line p q t c (r • a + s • b) = r * line p q t c a + s * line p q t c b := by
  simp only [line, lin_turn _ _ _ _ _ _ hrs]
  ring

private theorem side_neg {p q t a b z : Pt66} {c : ℝ}
    (h : z ∈ openSegment ℝ a b)
    (ha : line p q t c a ≤ 0) (hb : line p q t c b < 0) :
    line p q t c z < 0 := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := h
  rw [line_lin _ _ _ _ _ _ _ _ hrs]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hr.le ha) (mul_neg_of_pos_of_neg hs hb)

theorem join {S : Finset Pt66} {p q t r : Pt66} {m : ℕ}
    (hm : 1 ≤ m) (hq : q ∈ S) (hr : r ∈ S) (hrq : r ≠ q)
    (hturn : 0 < turn66 t q r) (htp : 0 < turn66 p q t)
    (sep : ∃ c : ℝ, 0 < c ∧ line p q t c t = 0 ∧ line p q t c q < 0 ∧
      line p q t c r < 0 ∧ ∀ x ∈ S, x ≠ r → x ≠ q → x ≠ t → 0 < line p q t c x)
    (W : Walk ((S.erase r).erase q) p t m) : Nonempty (Walk S p q (m+2)) := by
  obtain ⟨c, _, hct, hcq, hcr, hpos⟩ := sep
  let v (i : ℕ) := if i ≤ m then W.v i else if i = m+1 then r else q
  have old (i) (hi : i ≤ m) : v i = W.v i := ite_eq_left hi
  have vt : v m = t := (old m le_rfl).trans W.stop
  have vr : v (m+1) = r := by simp [v]
  have vq : v (m+2) = q := by simp [v]
  have inside (i) (hi : i ≤ m) : v i ≠ q ∧ v i ≠ r ∧ v i ∈ S := by
    rw [old i hi]
    simpa only [mem_erase] using W.inside i hi
  have inj (i j) (hi : i < j) (hj : j ≤ m + 2) : v i ≠ v j := by
    by_cases h : j ≤ m
    · rw [old i (by omega), old j h]
      exact fun he => hi.ne (W.inj i j (by omega) h he)
    by_cases h' : i ≤ m
    · rcases (show j = m+1 ∨ j = m+2 by omega) with rfl | rfl
      · rw [vr]
        exact (inside i h').2.1
      · rw [vq]
        exact (inside i h').1
    rw [show i = m+1 by omega, show j = m+2 by omega, vr, vq]
    exact hrq
  have pos (i) (hi : i < m) : 0 < line p q t c (v i) := by
    obtain ⟨hiq, hir, his⟩ := inside i hi.le
    exact hpos _ his hir hiq (fun he => inj i m hi (by omega) (he.trans vt.symm))
  have nn (i) (hi : i ≤ m) : 0 ≤ line p q t c (v i) := by
    rcases hi.eq_or_lt with rfl | h
    · exact le_of_eq (by rw [vt, hct])
    exact (pos i h).le
  have apart (i j) (hi : i < j) (hj : j < m+2) :
      Disjoint (openSegment ℝ (v i) (v (i+1))) (openSegment ℝ (v j) (v (j+1))) := by
    by_cases h : j < m
    · rw [old i (by omega), old (i+1) (by omega), old j h.le, old (j+1) h]
      exact W.apart i j (by omega) h hi.ne
    by_cases h' : i < m
    · apply Set.disjoint_left.mpr
      intro z hz hz'
      have hzpos := side_pos (line_lin p q t c) hz (nn i h'.le) (nn (i+1) h') (Or.inl (pos i h'))
      have hzneg : line p q t c z < 0 := by
        rcases (show j = m ∨ j = m+1 by omega) with rfl | rfl
        · rw [vt, vr] at hz'
          exact side_neg hz' hct.le hcr
        · rw [vr, vq] at hz'
          exact side_neg hz' hcr.le hcq
      exact hzneg.not_ge hzpos.le
    rw [show i = m by omega, show j = m+1 by omega, vt, vr, vq]
    exact lastEdges hturn
  refine ⟨⟨v, insert (m-1) W.bad, (old 0 (by omega)).trans W.start, vq,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    by_cases h : i ≤ m
    · exact (inside i h).2.2
    rcases (show i = m+1 ∨ i = m+2 by omega) with rfl | rfl
    · exact vr.symm ▸ hr
    · exact vq.symm ▸ hq
  · intro i j hi hj he
    exact le_antisymm (le_of_not_gt (fun h => inj j i h hi he.symm))
      (le_of_not_gt (fun h => inj i j h hj he))
  · intro i j hi hj hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact apart i j h hj
    exact (apart j i h hi).symm
  · rw [sum_range_succ, sum_range_succ, vt, vr, vq]
    have he : (∑ i ∈ range m, wedge (v i) (v (i+1))) =
        ∑ i ∈ range m, wedge (W.v i) (W.v (i+1)) := by
      apply sum_congr rfl
      intro i hi
      rw [old i (mem_range.mp hi).le, old (i+1) (mem_range.mp hi)]
    rw [he]
    exact areaStep W.area hturn htp
  · have := W.count
    have := card_insert_le (m-1) W.bad
    omega
  · intro i hi hgood
    have hne : i ≠ m-1 := fun h => hgood (mem_insert.mpr (Or.inl h))
    by_cases h : i = m
    · subst i
      rw [vt, vr, vq, show turn66 t r q = -turn66 t q r by unfold turn66; ring]
      exact neg_nonpos.mpr hturn.le
    rw [old i (by omega), old (i+1) (by omega), old (i+2) (by omega)]
    exact W.good i (by omega) (fun hb => hgood (mem_insert.mpr (Or.inr hb)))

end Peel

namespace Peel

theorem support {S : Finset Pt66}
    (hg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → turn66 x y z ≠ 0)
    (hn : 3 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ x ∈ S, x ≠ p → x ≠ q → 0 < turn66 p q x := by
  classical
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image Prod.fst (Finset.card_pos.mp (by omega))
  by_cases h : ∃ q ∈ S, q ≠ p ∧ q.1 = p.1
  · obtain ⟨q, hq, hqp, he⟩ := h
    -- Orient the vertical supporting line downwards.
    have vert (a b : Pt66) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
        (ha₁ : a.1 = p.1) (hb₁ : b.1 = p.1) (hy : b.2 ≤ a.2) :
        ∀ x ∈ S, x ≠ a → x ≠ b → 0 < turn66 a b x := by
      intro x hx hxa hxb
      refine lt_of_le_of_ne ?_ (hg a ha b hb x hx hab hxa.symm hxb.symm).symm
      unfold turn66
      rw [ha₁, hb₁, sub_self, zero_mul]
      exact sub_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy)
        (sub_nonneg.mpr (hmin x hx)))
    rcases le_total q.2 p.2 with hy | hy
    · exact ⟨p, hp, q, hq, hqp.symm, vert p q hp hq hqp.symm rfl he hy⟩
    · exact ⟨q, hq, p, hp, hqp, vert q p hq hp hqp he rfl hy⟩
  · have dx (x : Pt66) (hx : x ∈ S) (hxp : x ≠ p) : 0 < x.1 - p.1 := by
      exact sub_pos.mpr (lt_of_le_of_ne (hmin x hx) fun e => h ⟨x, hx, hxp, e.symm⟩)
    have hne : (S.erase p).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨q, hq, hs⟩ := (S.erase p).exists_min_image
      (fun x => (x.2 - p.2) / (x.1 - p.1)) hne
    obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq
    refine ⟨p, hp, q, hqS, hqp.symm, ?_⟩
    intro x hx hxp hxq
    refine lt_of_le_of_ne ?_ (hg p hp q hqS x hx hqp.symm hxp.symm hxq.symm).symm
    unfold turn66
    rw [mul_comm (q.1 - p.1)]
    exact sub_nonneg.mpr ((div_le_div_iff₀ (dx q hqS hqp) (dx x hx hxp)).mp
      (hs x (Finset.mem_erase.mpr ⟨hxp, hx⟩)))

end Peel

namespace Peel
open Finset
open scoped Classical

theorem build {S : Finset Pt66} {p q : Pt66}
    (hg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → turn66 x y z ≠ 0)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hs : ∀ x ∈ S, x ≠ p → x ≠ q → 0 < turn66 p q x) :
    Nonempty (Walk S p q (S.card - 1)) := by
  by_cases hn : S.card ≤ 3
  · exact base hp hq hpq hs hn
  obtain ⟨t,r,ht,hr,htp,htq,hrp,hrq,htr,hturn,rest,sep⟩ :=
    Peel.split hg hp hq hpq hs (by omega)
  let T := (S.erase r).erase q
  have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hg' : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z → turn66 x y z ≠ 0 :=
    fun x hx y hy z hz => hg x (sub hx) y (sub hy) z (sub hz)
  have hp' : p ∈ T := mem_erase.mpr ⟨hpq, mem_erase.mpr ⟨hrp.symm,hp⟩⟩
  have ht' : t ∈ T := mem_erase.mpr ⟨htq, mem_erase.mpr ⟨htr,ht⟩⟩
  have hs' : ∀ x ∈ T, x ≠ p → x ≠ t → 0 < turn66 p t x := by
    intro x hx
    obtain ⟨xq, hx'⟩ := mem_erase.mp hx
    exact rest x (sub hx) (mem_erase.mp hx').1 xq
  have hcard : T.card = S.card - 2 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨hrq.symm,hq⟩), card_erase_of_mem hr]
    omega
  obtain ⟨W⟩ := build hg' hp' ht' htp.symm hs'
  rw [show S.card - 1 = T.card - 1 + 2 by omega]
  exact Peel.join (by omega) hq hr hrq hturn (hs _ ht htp htq) sep W
termination_by S.card
decreasing_by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hrq.symm,hq⟩), card_erase_of_mem hr]
  omega

theorem upper (n : ℕ) (hn : 3 ≤ n) : upper66 n ((n-2)/2) := by
  cases n with
  | zero => omega
  | succ m =>
    intro x hx
    let S := univ.image x
    have hg : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → turn66 a b c ≠ 0 := by
      intro a ha b hb c hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      obtain ⟨k,_,rfl⟩ := mem_image.mp hc
      intro h g f
      exact hx.2 i j k (fun e => h (congrArg x e)) (fun e => g (congrArg x e))
        (fun e => f (congrArg x e))
    have hc : S.card = m+1 := by
      unfold S
      rw [card_image_of_injective _ hx.1, card_univ, Fintype.card_fin]
    obtain ⟨p,hp,q,hq,hpq,hs⟩ := support hg (by omega)
    have work := build hg hp hq hpq hs
    rw [hc, Nat.add_sub_cancel] at work
    obtain ⟨W⟩ := work
    obtain ⟨σ,hσ⟩ := W.order (x := x)
    refine ⟨σ, ?_⟩
    rw [hσ]
    have h := W.closedCount (by omega) hs
    exact ⟨W.closedSimple (by omega) hs, by omega⟩

theorem originalUpper (n : ℕ) (hn : 3 ≤ n) : upper66 n ((n+1)/2) := by
  intro p hp
  obtain ⟨σ,hs,hc⟩ := upper n hn p hp
  exact ⟨σ,hs,by omega⟩

end Peel

namespace ReflexChain

private theorem step_ahead {n x y : ℕ} (hx : Outer n x) (hy : y < n)
    (h : x + 2 = y) : Ahead n x y := by
  intro z _ hz
  unfold Outer at hx hz
  unfold C
  omega

private theorem short_no_split {n x y u w : ℕ}
    (hx : Outer n x) (hy : Outer n y) (hu : Outer n u) (hw : Outer n w)
    (hx' : x < n) (hy' : y < n) (hu' : u < n) (hw' : w < n)
    (hxu : x ≠ u) (hxw : x ≠ w) (hyu : y ≠ u) (hyw : y ≠ w)
    (h : x + 2 = y ∨ y + 2 = x) : ¬ X x y u w := by
  rcases h with h | h
  · have ha := step_ahead hx hy' h
    exact fun hX => ha u hu' hu (hX.mpr (ha w hw' hw))
  · have ha := step_ahead hy hx' h
    have hn := ha w hw' hw
    have hn' := ha u hu' hu
    unfold X
    unfold C at hn hn' ⊢
    omega

private theorem outer_index {n a b : ℕ} {v : ℕ → ℕ}
    (G : Gap n v a b) (L : Loop n v) {x : ℕ}
    (hx : x < n) (ho : Outer n x) (ha : x ≠ v a) (hb : x ≠ v b) :
    ∃ i, b < i ∧ i < a+n ∧ v i = x := by
  obtain ⟨i, hi, h, rfl⟩ := L.onto a x hx
  have h' : a < i := hi.lt_of_ne fun e => ha (congrArg v e.symm)
  have h'' : i ≠ b := fun e => hb (congrArg v e)
  exact ⟨i, by
    by_contra! hn
    exact G.inner i h' (hn.lt_of_ne h'') ho, h, rfl⟩

private theorem bridge_outer {x y n : ℕ} (h : Bridge x y) :
    Outer n x ∧ Outer n y ∧ (x+2=y ∨ y+2=x) := by
  unfold Bridge at h
  unfold Outer
  omega

private theorem complement_step {n a b : ℕ} {v : ℕ → ℕ}
    (G : Gap n v a b) (L : Loop n v) (hn : ¬ Bridge (v a) (v b))
    {j : ℕ} (h : b < j) (h' : j + 1 < a+n) :
    C (v a) (v j) (v b) ↔ C (v a) (v (j+1)) (v b) := by
  have hne : ∀ r s, a ≤ r → r ≤ b → j ≤ s → s ≤ j+1 → v r ≠ v s :=
    fun r s _ _ _ _ => L.inj r s (by omega) (by omega)
  have hab := G.lt.le
  have hnX : ¬ X (v a) (v b) (v j) (v (j+1)) := by
    intro hx
    obtain ⟨i, k, hai, hib, hjk, hk, hc⟩ :=
      cross_paths hab (Nat.le_succ j) hne hx
    have he : k = j := by omega
    subst k
    rcases L.edge i j (by omega) (by omega) hc with hi | hj
    · obtain ⟨hoi, hoi', _⟩ := bridge_outer (n := n) hi
      have hia : i = a := by
        by_contra he
        exact G.inner i (by omega) hib hoi
      have hib' : i+1 = b := by
        by_contra he
        exact G.inner (i+1) (by omega) (by omega) hoi'
      exact hn (by rw [← hia, ← hib']; exact hi)
    · obtain ⟨hoj, hoj', hh⟩ := bridge_outer (n := n) hj
      have h₁ := hne a j le_rfl hab le_rfl (Nat.le_succ j)
      have h₂ := hne a (j+1) le_rfl hab (Nat.le_succ j) le_rfl
      have h₃ := hne b j hab le_rfl le_rfl (Nat.le_succ j)
      have h₄ := hne b (j+1) hab le_rfl (Nat.le_succ j) le_rfl
      exact short_no_split hoj hoj' G.left G.right (L.lt j) (L.lt (j+1))
        (L.lt a) (L.lt b) h₁.symm h₃.symm h₂.symm h₄.symm hh
        ((X_swap h₁ h₂ h₃ h₄).mp hx)
  unfold X at hnX
  constructor
  · intro hu
    by_contra hw
    exact hnX ⟨fun _ => hw, fun _ => hu⟩
  · intro hw
    by_contra hu
    exact hnX ⟨fun h => (hu h).elim, fun h => (h hw).elim⟩

theorem Gap.adj {n : ℕ} {v : ℕ → ℕ} {a b : ℕ} (G : Gap n v a b) (L : Loop n v) :
    Ahead n (v a) (v b) ∨ Ahead n (v b) (v a) := by
  by_cases h : Bridge (v a) (v b)
  · rcases h with h | h
    · exact Or.inl (step_ahead G.left (L.lt b) h.2)
    · exact Or.inr (step_ahead G.right (L.lt a) h.2)
  have same (j : ℕ) (hj : b+1 ≤ j) (hj' : j < a+n) :
      C (v a) (v (b+1)) (v b) ↔ C (v a) (v j) (v b) := by
    induction j, hj using Nat.le_induction with
    | base => exact Iff.rfl
    | succ j hj ih =>
      exact (ih (by omega)).trans (complement_step G L h hj hj')
  by_cases hs : C (v a) (v (b+1)) (v b)
  · right
    intro x hx ho hc
    obtain ⟨j, hj, hj', rfl⟩ := outer_index G L hx ho
      (by unfold C at hc; omega) (by unfold C at hc; omega)
    have h' := (same j hj hj').mp hs
    unfold C at h' hc
    omega
  · left
    intro x hx ho hc
    obtain ⟨j, hj, hj', rfl⟩ := outer_index G L hx ho
      (by unfold C at hc; omega) (by unfold C at hc; omega)
    exact hs ((same j hj hj').mpr hc)

end ReflexChain

namespace ReflexChain

variable {n : ℕ} {v : ℕ → ℕ}

private theorem third_outer (hn : 4 ≤ n) (x y : ℕ) :
    ∃ z, z < n ∧ Outer n z ∧ z ≠ x ∧ z ≠ y := by
  by_cases h : 0 ≠ x ∧ 0 ≠ y
  · exact ⟨0, by omega, Or.inl rfl, h⟩
  by_cases h' : 2 ≠ x ∧ 2 ≠ y
  · exact ⟨2, by omega, Or.inl rfl, h'⟩
  exact ⟨n-1, by omega, Or.inr (by omega), by omega, by omega⟩

theorem Loop.nextGap (L : Loop n v) (a : ℕ) (ha : Outer n (v a)) :
    ∃ b, Gap n v a b := by
  classical
  have ex : ∃ i, a < i ∧ i < a+n ∧ Outer n (v i) := by
    obtain ⟨z, hz, ho, hne, _⟩ := third_outer L.size (v a) (v a)
    obtain ⟨i, hi, hi', rfl⟩ := L.onto a z hz
    exact ⟨i, hi.lt_of_ne (fun h => hne (congrArg v h.symm)), hi', ho⟩
  obtain ⟨h, h', ho⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, h, h', ha, ho, fun i hi hi' ht =>
    Nat.find_min ex hi' ⟨hi, hi'.trans h', ht⟩⟩

theorem Gap.next_short {a b c : ℕ} (G : Gap n v a b) (H : Gap n v b c)
    (L : Loop n v) : c < a+n := by
  obtain ⟨z, hz, _, h₁, h₂⟩ := third_outer L.size (v a) (v b)
  obtain ⟨i, hi, hi', he⟩ := L.onto a z hz
  have ho : Outer n (v i) := by rw [he]; assumption
  have hai : a < i := hi.lt_of_ne fun h => h₁ (he.symm.trans (congrArg v h.symm))
  have hib : i ≠ b := fun h => h₂ (he.symm.trans (congrArg v h))
  have hbi : b < i := by
    by_contra! h
    exact G.inner i hai (h.lt_of_ne hib) ho
  by_contra! h
  exact H.inner i hbi (hi'.trans_le h) ho

private theorem adjacent_direction {a b c : ℕ} (L : Loop n v)
    (G : Gap n v a b) (H : Gap n v b c) :
    Ahead n (v a) (v b) ↔ Ahead n (v b) (v c) := by
  have hab := L.inj a b G.lt G.short
  have hbc := L.inj b c H.lt H.short
  have hac := L.inj a c (G.lt.trans H.lt) (G.next_short H L)
  constructor
  · intro h
    rcases H.adj L with hh | hh
    · exact hh
    have h₁ := h (v c) (L.lt c) H.right
    have h₂ := hh (v a) (L.lt a) G.left
    unfold C at h₁ h₂
    omega
  · intro h
    rcases G.adj L with hh | hh
    · exact hh
    have h₁ := h (v a) (L.lt a) G.left
    have h₂ := hh (v c) (L.lt c) H.right
    unfold C at h₁ h₂
    omega

private theorem propagate_direction (L : Loop n v) {a b c d : ℕ}
    (G : Gap n v a b) (H : Gap n v c d) (hac : a ≤ c) :
    Ahead n (v a) (v b) ↔ Ahead n (v c) (v d) := by
  rcases hac.eq_or_lt with rfl | h
  · have hbd : b = d := by
      rcases lt_trichotomy b d with h | h | h
      · exact (H.inner b G.lt h G.right).elim
      · exact h
      · exact (G.inner d H.lt h H.right).elim
    rw [hbd]
  · have hbc : b ≤ c := by
      by_contra! hcb
      exact G.inner c h hcb H.left
    obtain ⟨e, he⟩ := L.nextGap b G.right
    exact (adjacent_direction L G he).trans (propagate_direction L he H hbc)
termination_by c - a
decreasing_by have := G.lt; omega

theorem Loop.direction (L : Loop n v) :
    (∀ a b, Gap n v a b → Ahead n (v a) (v b)) ∨
    (∀ a b, Gap n v a b → Ahead n (v b) (v a)) := by
  by_cases h : ∀ a b, Gap n v a b → Ahead n (v a) (v b)
  · exact Or.inl h
  push Not at h
  obtain ⟨a, b, G, hn⟩ := h
  right
  intro c d H
  refine (H.adj L).resolve_left ?_
  intro hf
  rcases le_total a c with hac | hca
  · exact hn ((propagate_direction L G H hac).mpr hf)
  · exact hn ((propagate_direction L H G hca).mp hf)

end ReflexChain

namespace ReflexChain

def visit {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin n)) (i : ℕ) :=
  (π ⟨i % n, Nat.mod_lt _ (by omega)⟩).val

private theorem visit_ne {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin n))
    (i j : ℕ) (h : i < j) (h' : j < i+n) : visit hn π i ≠ visit hn π j := by
  intro eq
  have hm : i % n = j % n := congrArg Fin.val (π.injective (Fin.ext eq))
  have hi := Nat.mod_lt i (show 0 < n by omega)
  have hj : j % n = (i % n + (j-i)) % n := by
    rw [Nat.mod_add_mod, Nat.add_sub_of_le h.le]
  rw [hj] at hm
  by_cases hl : i % n + (j-i) < n
  · rw [Nat.mod_eq_of_lt hl] at hm
    omega
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ i % n + (j-i)),
    Nat.mod_eq_of_lt (by omega : i % n + (j-i) - n < n)] at hm
  omega

private theorem increasing_bridge {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {a b c d : ℕ} (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hd : Disjoint (openSegment ℝ (pt t a) (pt t b)) (openSegment ℝ (pt t c) (pt t d))) :
    Bridge a b ∨ Bridge c d := by
  by_cases h₁ : dent a c b
  · left
    unfold dent at h₁
    unfold Bridge
    omega
  by_cases h₂ : dent c b d
  · right
    unfold dent at h₂
    unfold Bridge
    omega
  exact (cross ht ht' hac hcb hbd h₁ h₂ hd).elim

private theorem ordered_bridge {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hx : X a b c d)
    (hd : Disjoint (openSegment ℝ (pt t a) (pt t b)) (openSegment ℝ (pt t c) (pt t d))) :
    Bridge a b ∨ Bridge c d := by
  have alt : a < c ∧ c < b ∧ b < d ∨ c < a ∧ a < d ∧ d < b := by
    unfold X C at hx
    omega
  rcases alt with ⟨h, g, k⟩ | ⟨h, g, k⟩
  · exact increasing_bridge ht ht' h g k hd
  exact (increasing_bridge ht ht' h g k hd.symm).symm

private theorem polygon_bridge {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hx : X a b c d)
    (hd : Disjoint (openSegment ℝ (pt t a) (pt t b)) (openSegment ℝ (pt t c) (pt t d))) :
    Bridge a b ∨ Bridge c d := by
  have rev (i j : ℕ) : Bridge i j ↔ Bridge j i := or_comm
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hcd with g | g
  · exact ordered_bridge ht ht' h g hac had hbc hbd hx hd
  · rw [rev c d]
    rw [openSegment_symm ℝ (pt t c)] at hd
    exact ordered_bridge ht ht' h g had hac hbd hbc (by unfold X C at hx ⊢; omega) hd
  · rw [rev a b]
    rw [openSegment_symm ℝ (pt t a)] at hd
    exact ordered_bridge ht ht' h g hbc hbd hac had (by unfold X C at hx ⊢; omega) hd
  · rw [rev a b, rev c d]
    rw [openSegment_symm ℝ (pt t a), openSegment_symm ℝ (pt t c)] at hd
    exact ordered_bridge ht ht' h g hbd hbc had hac (by unfold X C at hx ⊢; omega) hd

theorem polygon {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (π : Equiv.Perm (Fin n)) (hs : simple66 (shape t π)) : Loop n (visit hn π) := by
  let idx (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ (by omega)⟩
  have hnxt (i : ℕ) : next66 (idx i) = idx (i+1) := by
    apply Fin.ext
    exact Nat.mod_add_mod i n 1
  have ne := visit_ne hn π
  refine ⟨hn, fun i => (π (idx i)).isLt, ?_, ne, ?_, ?_⟩
  · intro i
    unfold visit
    simp only [Nat.add_mod_right]
  · intro i x hx
    obtain ⟨y, hy⟩ := π.surjective ⟨x, hx⟩
    let k := (y.val + n - i % n) % n
    have hi := Nat.mod_lt i (show 0 < n by omega)
    have hk : k < n := Nat.mod_lt _ (by omega)
    have he : idx (i+k) = y := by
      apply Fin.ext
      change (i + (y.val + n - i % n) % n) % n = y.val
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
        Nat.add_sub_of_le (by omega : i % n ≤ y.val + n),
        Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
    refine ⟨i+k, by omega, by omega, ?_⟩
    change (π (idx (i+k))).val = x
    rw [he, hy]
  · intro i j hij hj hx
    have hne := ne i j (by omega) (by omega)
    have hd := hs (idx i) (idx j) (fun eq => hne (congrArg (fun k => (π k).val) eq))
    rw [hnxt, hnxt] at hd
    exact polygon_bridge ht ht'
      (ne i (i+1) (by omega) (by omega)) (ne j (j+1) (by omega) (by omega))
      hne (ne i (j+1) (by omega) hj) (ne (i+1) j hij (by omega))
      (ne (i+1) (j+1) (by omega) (by omega)) hx hd

end ReflexChain

namespace ReflexChain
open Finset
open scoped Classical

theorem tally {n : ℕ} (hn : 4 ≤ n) (t : ℝ) (π : Equiv.Perm (Fin n)) (a : ℕ) :
    let v := visit hn π
    ((Ioc a (a+n)).filter fun y =>
      turn66 (pt t (v (y-1))) (pt t (v y)) (pt t (v (y+1))) *
      twiceArea66 (shape t π) < 0).card ≤ reflex66 (shape t π) := by
  let idx (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ (by omega)⟩
  have nxt (i : ℕ) : next66 (idx i) = idx (i+1) := by
    apply Fin.ext
    exact Nat.mod_add_mod i n 1
  unfold reflex66
  refine card_le_card_of_injOn (fun y => idx (y-1)) ?_ ?_
  · intro y hy
    obtain ⟨hm, ht⟩ := mem_filter.mp hy
    have h := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [nxt, show y-1+1 = y by omega, nxt]
    exact ht
  · intro i hi j hj eq
    have hi' := mem_Ioc.mp (mem_filter.mp hi).1
    have hj' := mem_Ioc.mp (mem_filter.mp hj).1
    have hm : Nat.ModEq n (i-1) (j-1) := congrArg Fin.val eq
    have hd : Nat.ModEq n (i-1-a) (j-1-a) := by
      apply Nat.ModEq.add_left_cancel' a
      rw [Nat.add_sub_of_le (by omega : a ≤ i-1), Nat.add_sub_of_le (by omega : a ≤ j-1)]
      exact hm
    unfold Nat.ModEq at hd
    rw [Nat.mod_eq_of_lt (by omega : i-1-a < n), Nat.mod_eq_of_lt (by omega : j-1-a < n)] at hd
    omega

theorem inside_count_eq {n : ℕ} {v : ℕ → ℕ} (L : Loop n v) (a : ℕ) :
    ((Ioc a (a+n)).filter fun i => ¬ Outer n (v i)).card = (n-1)/2 := by
  refine (card_bij (t := range ((n-1)/2)) (fun i _ => v i / 2) ?_ ?_ ?_).trans (card_range _)
  · intro i hi
    have h := (mem_filter.mp hi).2
    have hl := L.lt i
    unfold Outer at h
    apply mem_range.mpr
    omega
  · intro i hi j hj eq
    obtain ⟨him, hi'⟩ := mem_filter.mp hi
    obtain ⟨hjm, hj'⟩ := mem_filter.mp hj
    have hi'' := mem_Ioc.mp him
    have hj'' := mem_Ioc.mp hjm
    unfold Outer at hi' hj'
    have he : v i = v j := by omega
    rcases lt_trichotomy i j with h | h | h
    · exact (L.inj i j h (by omega) he).elim
    · exact h
    exact (L.inj j i h (by omega) he.symm).elim
  · intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨i, hi, hi', he⟩ := L.onto (a+1) (2*j+1) (by omega)
    refine ⟨i, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · unfold Outer
      omega
    omega

theorem inside_count {n : ℕ} {v : ℕ → ℕ} (L : Loop n v) (a : ℕ) :
    2 * (n / 4) - 1 ≤ ((Ioc a (a+n)).filter fun i => ¬ Outer n (v i)).card := by
  rw [inside_count_eq L]
  omega

end ReflexChain

namespace ReflexChain

open Finset
open scoped Classical

variable {n a b : ℕ} {v : ℕ → ℕ} {t : ℝ}

private lemma gapInj (G : Gap n v a b) (L : Loop n v) :
    Set.InjOn v (Set.Icc a b) := by
  intro i hi j hj e
  obtain ⟨hai, hib⟩ := Set.mem_Icc.mp hi
  obtain ⟨haj, hjb⟩ := Set.mem_Icc.mp hj
  have := G.short
  rcases lt_trichotomy i j with h | h | h
  · exact (L.inj i j h (by omega) e).elim
  · exact h
  · exact (L.inj j i h (by omega) e.symm).elim

private lemma gapNC (G : Gap n v a b) (L : Loop n v) : NoCross v a b := by
  intro i j hai hij hjb hx
  have hi := G.inner (i+1) (by omega) (by omega)
  have hj := G.inner j (by omega) hjb
  have hs := G.short
  have he := L.edge i j hij (by omega) hx
  unfold Bridge at he
  unfold Outer at hi hj
  omega

private lemma skipped {A B y : ℕ} (h : Ahead n A B) (hy : y < n) (ho : ¬ Outer n y)
    (hc : C A y B) : dent A y B := by
  unfold Outer at ho
  have h₁ := h (y-1) (by omega) (Or.inl (by omega))
  have h₂ := h (y+1) (by omega) (Or.inl (by omega))
  unfold C at hc h₁ h₂
  unfold dent
  omega

private lemma reverseDent {A B y : ℕ} (h : Ahead n A B) (hn : 4 ≤ n)
    (ha : A < n) : ¬ dent B y A := by
  intro d
  have h₁ := h 0 (by omega) (Or.inl rfl)
  have h₂ := h (n-1) (by omega) (Or.inr (by omega))
  unfold C at h₁ h₂
  unfold dent at d
  omega

private lemma clockwise {i j k : ℕ} (ht : 0 < t) (ht' : t < 1)
    (hj : j % 2 = 1) (hc : C k j i) (hd : ¬ dent k j i) :
    turn66 (pt t i) (pt t j) (pt t k) < 0 := by
  rw [flip]
  apply neg_neg_of_pos
  rcases hc with h | h | h
  · exact ((orient ht ht' h.1 h.2).resolve_left (fun e => hd e.1)).2
  · rw [cycle]
    rcases orient ht ht' h.1 h.2 with e | e
    · have := e.1
      unfold dent at this
      omega
    exact e.2
  · rw [cycle, cycle (pt t j)]
    rcases orient ht ht' h.1 h.2 with e | e
    · have := e.1
      unfold dent at this
      omega
    exact e.2

-- A turn can have the other sign only at the single dent between A and B.
-- When this is the only interior point, the dent itself gives the desired sign.
private lemma signedTurn {A B i j k : ℕ} (ht : 0 < t) (ht' : t < 1)
    (h : Ahead n A B) (hn : 4 ≤ n) (ha : A < n)
    (hj : j < n) (ho : ¬ Outer n j)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : C A j B ↔ C i j k)
    (he : i % 2 = 0 → k % 2 = 0 → i = A ∧ k = B)
    (hbad : ¬ turn66 (pt t i) (pt t j) (pt t k) < 0) :
    j = A+1 ∧ ¬ (i = A ∧ k = B) := by
  by_cases hc : C A j B
  · have hd := skipped h hj ho hc
    refine ⟨hd.1, ?_⟩
    rintro ⟨rfl, rfl⟩
    have h₁ : i < j := by unfold dent at hd; omega
    have h₂ : j < k := by unfold dent at hd; omega
    exact hbad ((orient ht ht' h₁ h₂).resolve_right (fun e => e.1 hd)).2
  · have hnc : ¬ C i j k := mt hp.mpr hc
    have hrev : C k j i := by unfold C at hnc ⊢; omega
    have hodd : j % 2 = 1 := by unfold Outer at ho; omega
    exfalso
    apply hbad
    apply clockwise ht ht' hodd hrev
    intro d
    have hd := d
    unfold dent at hd
    obtain ⟨hi, hk⟩ := he (by omega) (by omega)
    exact reverseDent h hn ha (by rw [← hi, ← hk]; exact d)

private lemma gapCount (G : Gap n v a b) (L : Loop n v) (P : ℕ → Prop)
    [DecidablePred P] (u : ℕ)
    (h : ∀ y, a < y → y < b → ¬ P y → v y = u ∧ b ≠ a+2) :
    b-a-1 ≤ 2 * ((Ioo a b).filter P).card := by
  have bad (y) (hy : y ∈ (Ioo a b).filter (fun y => ¬ P y)) :
      y ∈ Set.Icc a b ∧ v y = u ∧ b ≠ a+2 := by
    obtain ⟨hy', he⟩ := mem_filter.mp hy
    obtain ⟨hl, hr⟩ := mem_Ioo.mp hy'
    exact ⟨Set.mem_Icc.mpr ⟨hl.le, hr.le⟩, h y hl hr he⟩
  have hbad : ((Ioo a b).filter (fun y => ¬ P y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact gapInj G L (bad x hx).1 (bad y hy).1
      ((bad x hx).2.1.trans (bad y hy).2.1.symm)
  have hc := card_filter_add_card_filter_not (s := Ioo a b) P
  rw [Nat.card_Ioo] at hc
  by_cases he : b = a+2
  · have hz : ((Ioo a b).filter (fun y => ¬ P y)).card = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem (fun x hx => (bad x hx).2.2 he)
    omega
  omega

private lemma neighbors (G : Gap n v a b) (L : Loop n v) {y : ℕ}
    (hy : a < y) (hy' : y < b) :
    v (y-1) ≠ v y ∧ v (y-1) ≠ v (y+1) ∧ v y ≠ v (y+1) ∧
    (v (y-1) % 2 = 0 → v (y+1) % 2 = 0 → v (y-1) = v a ∧ v (y+1) = v b) := by
  have := L.size
  refine ⟨L.inj _ _ (by omega) (by omega), L.inj _ _ (by omega) (by omega),
    L.inj _ _ (by omega) (by omega), ?_⟩
  intro hl hr
  have ha : y-1 = a := by
    by_contra h
    exact G.inner (y-1) (by omega) (by omega) (Or.inl hl)
  have hb : y+1 = b := by
    by_contra h
    exact G.inner (y+1) (by omega) (by omega) (Or.inl hr)
  rw [ha, hb]
  exact ⟨rfl, rfl⟩

theorem Gap.right_turns (G : Gap n v a b) (L : Loop n v) (ht : 0 < t) (ht' : t < 1)
    (h : Ahead n (v a) (v b)) :
    b-a-1 ≤ 2 * ((Ioo a b).filter fun y =>
      turn66 (pt t (v (y-1))) (pt t (v y)) (pt t (v (y+1))) < 0).card := by
  apply gapCount G L _ (v a + 1)
  intro y hy hy' hbad
  obtain ⟨hi, hj, hk, he⟩ := neighbors G L hy hy'
  have hp := path_turn (gapInj G L) (gapNC G L) hy hy'
  have hs := signedTurn ht ht' h L.size (L.lt a) (L.lt y) (G.inner y hy hy')
    hi hj hk hp he hbad
  exact ⟨hs.1, fun hb => hs.2 ⟨congrArg v (by omega), congrArg v (by omega)⟩⟩

theorem Gap.left_turns (G : Gap n v a b) (L : Loop n v) (ht : 0 < t) (ht' : t < 1)
    (h : Ahead n (v b) (v a)) :
    b-a-1 ≤ 2 * ((Ioo a b).filter fun y =>
      0 < turn66 (pt t (v (y-1))) (pt t (v y)) (pt t (v (y+1)))).card := by
  apply gapCount G L _ (v b + 1)
  intro y hy hy' hbad
  obtain ⟨hi, hj, hk, he⟩ := neighbors G L hy hy'
  have hp := path_turn (gapInj G L) (gapNC G L) hy hy'
  have har := L.inj a y hy (hy'.trans G.short)
  have hbr := L.inj y b hy' (by have := G.short; omega)
  have hab := L.inj a b G.lt G.short
  have hrev : C (v b) (v y) (v a) ↔ C (v (y+1)) (v y) (v (y-1)) := by
    unfold C at hp ⊢
    omega
  have hs := signedTurn ht ht' h L.size (L.lt b) (L.lt y) (G.inner y hy hy')
    hk.symm hj.symm hi.symm hrev (fun h1 h2 => (he h2 h1).symm)
    (by rw [flip, neg_lt_zero]; exact hbad)
  exact ⟨hs.1, fun hb => hs.2 ⟨congrArg v (by omega), congrArg v (by omega)⟩⟩

end ReflexChain

namespace ReflexChain

variable {t : ℝ} {n a b c : ℕ}

theorem outer_edge (ht : 0 < t) (ht' : t < 1) (hn : 4 ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n) (oa : Outer n a) (ob : Outer n b)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (h : Ahead n a b) :
    0 < turn66 (pt t a) (pt t b) (pt t c) := by
  have h₀ := h 0 (by omega) (by unfold Outer; omega)
  have h₁ := h (n-1) (by omega) (by unfold Outer; omega)
  have h₂ : a+2 < n → ¬ C a (a+2) b := by
    intro e
    exact h _ e (by unfold Outer at *; omega)
  unfold Outer at oa ob
  unfold C at h₀ h₁ h₂
  by_cases l : a < b
  · have gap : b ≤ a+2 := by omega
    by_cases d : c < a
    · rw [cycle, cycle]
      rcases orient ht ht' d l with x | x
      · have := x.1
        unfold dent at this
        omega
      exact x.2
    by_cases e : b < c
    · rcases orient ht ht' l e with x | x
      · have := x.1
        unfold dent at this
        omega
      exact x.2
    rw [ReflexChain.flip, cycle, cycle]
    rcases orient ht ht' (show a < c by omega) (show c < b by omega) with x | x
    · exact neg_pos.mpr x.2
    have := x.1
    unfold dent at this
    omega
  have hb0 : b = 0 := by omega
  have han : a+1 = n := by omega
  rw [cycle]
  rcases orient ht ht' (show b < c by omega) (show c < a by omega) with x | x
  · have := x.1
    unfold dent at this
    omega
  exact x.2

theorem inner_adjacent (ht : 0 < t) (ht' : t < 1)
    (ha : a < n) (hb : b < n) (hc : c < n)
    (oa : ¬ Outer n a) (ob : Outer n b) (oc : ¬ Outer n c) (h : C a b c) :
    0 < turn66 (pt t a) (pt t b) (pt t c) := by
  unfold Outer at oa ob oc
  rcases h with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · rcases orient ht ht' x y with w | w
    · have := w.1
      unfold dent at this
      omega
    exact w.2
  · rw [cycle]
    rcases orient ht ht' x y with w | w
    · have := w.1
      unfold dent at this
      omega
    exact w.2
  rw [cycle, cycle]
  rcases orient ht ht' x y with w | w
  · have := w.1
    unfold dent at this
    omega
  exact w.2

end ReflexChain

namespace ReflexChain

variable {n a b c : ℕ} {v : ℕ → ℕ} {t : ℝ}

theorem Gap.together (G : Gap n v a b) (H : Gap n v b c) (L : Loop n v) :
    c < a+n := by
  have h := L.size
  have x : ∃ k, k < n ∧ Outer n k ∧ k ≠ v a ∧ k ≠ v b := by
    by_cases u : 0 ≠ v a ∧ 0 ≠ v b
    · exact ⟨0,by omega,Or.inl rfl,u⟩
    by_cases w : 2 ≠ v a ∧ 2 ≠ v b
    · exact ⟨2,by omega,Or.inl rfl,w⟩
    exact ⟨n-1,by omega,Or.inr (by omega),by omega,by omega⟩
  obtain ⟨k,hk,ok,u,w⟩ := x
  obtain ⟨i,ai,ia,e⟩ := L.onto a k hk
  subst k
  have ne : i ≠ a := fun h => u (congrArg v h)
  have ne' : i ≠ b := fun h => w (congrArg v h)
  by_contra! h'
  rcases lt_or_gt_of_ne ne' with g | g
  · exact G.inner i (by omega) g ok
  exact H.inner i g (by omega) ok

theorem Gap.local_order (G : Gap n v a b) (H : Gap n v b c) (L : Loop n v)
    (h : a+1 < b) (g : b+1 < c) :
    C (v a) (v b) (v c) ↔ C (v (b-1)) (v b) (v (b+1)) := by
  have sh := G.together H L
  have inj : Set.InjOn v (Set.Icc a c) := by
    intro i hi j hj e
    rw [Set.mem_Icc] at hi hj
    rcases lt_trichotomy i j with x | x | x
    · exact (L.inj i j x (by omega) e).elim
    · exact x
    exact (L.inj j i x (by omega) e.symm).elim
  have nb (i : ℕ) (u : a ≤ i) (w : i < c) : ¬ Bridge (v i) (v (i+1)) := by
    intro brid
    have o : Outer n (v i) ∧ Outer n (v (i+1)) := by
      unfold Bridge at brid
      unfold Outer
      omega
    by_cases e : i < b
    · by_cases f : i = a
      · exact G.inner _ (by omega) (by omega) o.2
      exact G.inner _ (by omega) e o.1
    by_cases f : i = b
    · exact H.inner _ (by omega) (by omega) o.2
    exact H.inner _ (by omega) w o.1
  apply path_turn inj _ G.lt H.lt
  intro i j ai ij jc e
  exact (L.edge i j ij (by omega) e).elim (nb _ ai (by omega)) (nb _ (by omega) jc)

theorem Gap.outside (G : Gap n v a b) (H : Gap n v b c) (L : Loop n v)
    (ht : 0 < t) (ht' : t < 1) :
    let d := turn66 (pt t (v (b-1))) (pt t (v b)) (pt t (v (b+1)))
    (Ahead n (v a) (v b) → Ahead n (v b) (v c) → 0 < d) ∧
    (Ahead n (v b) (v a) → Ahead n (v c) (v b) → d < 0) := by
  have ab := G.lt
  have bc := H.lt
  have sh := G.together H L
  have n₁ := L.inj (b-1) b (by omega) (by omega)
  have n₂ := L.inj b (b+1) (by omega) (by omega)
  have n₃ := L.inj (b-1) (b+1) (by omega) (by omega)
  dsimp only
  by_cases e : b-1 = a
  · rw [e] at n₁ n₃ ⊢
    constructor
    · intro l _
      exact outer_edge ht ht' L.size (L.lt _) (L.lt _) (L.lt _) G.left G.right n₁ n₂ n₃ l
    intro l _
    rw [ReflexChain.flip, cycle]
    exact neg_neg_of_pos (outer_edge ht ht' L.size (L.lt _) (L.lt _) (L.lt _)
      G.right G.left n₁.symm n₃ n₂ l)
  by_cases f : b+1 = c
  · rw [f] at n₂ n₃ ⊢
    constructor
    · intro _ l
      rw [cycle]
      exact outer_edge ht ht' L.size (L.lt _) (L.lt _) (L.lt _) H.left H.right n₂ n₃.symm n₁.symm l
    intro _ l
    rw [ReflexChain.flip]
    exact neg_neg_of_pos (outer_edge ht ht' L.size (L.lt _) (L.lt _) (L.lt _)
      H.right H.left n₂.symm n₁.symm n₃.symm l)
  have x := G.inner (b-1) (by omega) (by omega)
  have y := H.inner (b+1) (by omega) (by omega)
  have eq := G.local_order H L (by omega) (by omega)
  have u := L.inj a b ab (by omega)
  have w := L.inj b c bc (by omega)
  have z := L.inj a c (by omega) sh
  constructor
  · intro l _
    apply inner_adjacent ht ht' (L.lt _) (L.lt _) (L.lt _) x G.right y
    apply eq.mp
    have k := l _ (L.lt _) H.right
    unfold C at k ⊢
    omega
  intro l _
  rw [ReflexChain.flip]
  apply neg_neg_of_pos
  apply inner_adjacent ht ht' (L.lt _) (L.lt _) (L.lt _) y G.right x
  have k := l _ (L.lt _) H.right
  have bad := mt eq.mpr (show ¬ C (v a) (v b) (v c) by rw [C_cycle]; exact k)
  unfold C at bad ⊢
  omega

end ReflexChain

namespace ReflexChain

open Finset
open scoped Classical
variable {n a b : ℕ} {v : ℕ → ℕ}

theorem count_parts (P : ℕ → Prop) [DecidablePred P] {c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Ioc a c).filter P).card = ((Ioc a b).filter P).card + ((Ioc b c).filter P).card := by
  have e : (Ioc a c).filter P = (Ioc a b).filter P ∪ (Ioc b c).filter P := by
    ext i
    simp only [mem_filter, mem_union, mem_Ioc]
    by_cases h : i ≤ b
    · simp [h, not_lt.mpr h, h.trans hbc]
    have hb : b < i := by omega
    simp [h, hb, show a < i by omega]
  rw [e,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro i hi hj
  exact (not_lt.mpr (mem_Ioc.mp (mem_filter.mp hi).1).2) (mem_Ioc.mp (mem_filter.mp hj).1).1

theorem Loop.accumulate {a b : ℕ} (L : Loop n v) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i j, Gap n v i j →
      ((Ioc i j).filter P).card ≤ 2 * ((Ioc i j).filter Q).card)
    (ha : Outer n (v a)) (hb : Outer n (v b)) (hab : a ≤ b) :
    ((Ioc a b).filter P).card ≤ 2 * ((Ioc a b).filter Q).card := by
  by_cases e : a = b
  · subst b
    simp
  obtain ⟨c,G⟩ := L.nextGap a ha
  have ac := G.lt
  have cb : c ≤ b := le_of_not_gt (fun g => G.inner b (by omega) g hb)
  rw [count_parts P ac.le cb, count_parts Q ac.le cb]
  have x := h a c G
  have y := L.accumulate (a := c) P Q h G.right hb cb
  omega
termination_by b-a
decreasing_by omega

theorem Loop.out_count (L : Loop n v) (Q : ℕ → Prop) [DecidablePred Q]
    (h : ∀ i j k, Gap n v i j → Gap n v j k → Q j)
    (ha : Outer n (v a)) :
    ((Ioc a (a+n)).filter fun y => Outer n (v y)).card ≤
      2 * ((Ioc a (a+n)).filter Q).card := by
  refine L.accumulate (b := a+n) (fun i => Outer n (v i)) Q ?_ ha (by rw [L.periodic]; exact ha) (by omega)
  intro i j G
  obtain ⟨k,H⟩ := L.nextGap j G.right
  have el : (Ioc i j).filter (fun y => Outer n (v y)) ⊆ {j} := by
    intro y hy
    obtain ⟨d,oy⟩ := mem_filter.mp hy
    obtain ⟨iy,yj⟩ := mem_Ioc.mp d
    exact mem_singleton.mpr (yj.eq_or_lt.resolve_right (fun g => G.inner y iy g oy))
  have x := card_le_card el
  rw [card_singleton] at x
  have y := card_pos.mpr (show ((Ioc i j).filter Q).Nonempty from
    ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨G.lt,le_rfl⟩, h i j k G H⟩⟩)
  omega

theorem Loop.in_count (L : Loop n v) (Q : ℕ → Prop) [DecidablePred Q]
    (h : ∀ i j, Gap n v i j → j-i-1 ≤ 2 * ((Ioo i j).filter Q).card)
    (ha : Outer n (v a)) :
    ((Ioc a (a+n)).filter fun y => ¬ Outer n (v y)).card ≤
      2 * ((Ioc a (a+n)).filter Q).card := by
  refine L.accumulate (b := a+n) (fun i => ¬ Outer n (v i)) Q ?_ ha (by rw [L.periodic]; exact ha) (by omega)
  intro i j G
  have x : (Ioc i j).filter (fun y => ¬ Outer n (v y)) ⊆ Ioo i j := by
    intro y hy
    obtain ⟨d,oy⟩ := mem_filter.mp hy
    obtain ⟨iy,yj⟩ := mem_Ioc.mp d
    exact mem_Ioo.mpr ⟨iy,yj.lt_of_ne (by rintro rfl; exact oy G.right)⟩
  have y : (Ioo i j).filter Q ⊆ (Ioc i j).filter Q :=
    filter_subset_filter _ (fun z hz => mem_Ioc.mpr ⟨(mem_Ioo.mp hz).1,(mem_Ioo.mp hz).2.le⟩)
  have p := card_le_card x
  rw [Nat.card_Ioo] at p
  have q := card_le_card y
  have r := h i j G
  omega

end ReflexChain

namespace ReflexChain
open Finset
open scoped Classical

theorem force {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (π : Equiv.Perm (Fin n)) (hs : simple66 (shape t π))
    (nz : twiceArea66 (shape t π) ≠ 0) : (n+1)/4 ≤ reflex66 (shape t π) := by
  let v := visit hn π
  have L : Loop n v := polygon hn ht ht' π hs
  obtain ⟨a,_,_,e⟩ := L.onto 0 0 (by omega)
  have ha : Outer n (v a) := by rw [e]; exact Or.inl rfl
  let A := twiceArea66 (shape t π)
  let d (i : ℕ) := turn66 (pt t (v (i-1))) (pt t (v i)) (pt t (v (i+1)))
  let Q (i : ℕ) := d i * A < 0
  have bound : ((Ioc a (a+n)).filter Q).card ≤ reflex66 (shape t π) := tally hn t π a
  have viaInner (h : ∀ i j, Gap n v i j → j-i-1 ≤ 2*((Ioo i j).filter Q).card) :
      (n+1)/4 ≤ reflex66 (shape t π) := by
    have y := L.in_count Q h ha
    rw [inside_count_eq L] at y
    omega
  have viaOuter (h : ∀ i j k, Gap n v i j → Gap n v j k → Q j) :
      (n+1)/4 ≤ reflex66 (shape t π) := by
    have y := L.out_count Q h ha
    have z := card_filter_add_card_filter_not (s := Ioc a (a+n)) (fun i => Outer n (v i))
    rw [inside_count_eq L, Nat.card_Ioc] at z
    omega
  rcases L.direction with f | f
  · rcases lt_or_gt_of_ne nz with h | h
    · exact viaOuter fun i j k G H =>
        mul_neg_of_pos_of_neg ((G.outside H L ht ht').1 (f i j G) (f j k H)) h
    apply viaInner
    intro i j G
    refine (G.right_turns L ht ht' (f i j G)).trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, mul_neg_of_neg_of_pos (mem_filter.mp hx).2 h⟩
  rcases lt_or_gt_of_ne nz with h | h
  · apply viaInner
    intro i j G
    refine (G.left_turns L ht ht' (f i j G)).trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, mul_neg_of_pos_of_neg (mem_filter.mp hx).2 h⟩
  exact viaOuter fun i j k G H =>
    mul_neg_of_neg_of_pos ((G.outside H L ht ht').2 (f i j G) (f j k H)) h

theorem lower (n : ℕ) (hn : 3 ≤ n) : lower66 n (n/4) := by
  obtain ⟨t, ht, ht', h⟩ := choose_height hn
  let p (i : Fin n) := pt t i.val
  have hp : general66 p := general ht ht' n
  obtain ⟨σ, hs, _⟩ := Peel.upper n hn p hp
  refine ⟨p, hp, σ, hs, ?_⟩
  intro π hπ
  by_cases g : 4 ≤ n
  · exact le_trans (by omega : n/4 ≤ (n+1)/4) (force g ht ht' π hπ (h π))
  omega

end ReflexChain
