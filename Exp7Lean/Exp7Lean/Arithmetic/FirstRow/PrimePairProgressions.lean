import Exp7Lean.Arithmetic.FirstRow.PrimePairExclusion
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! Explicit disjoint progressions in the conductor interior excluded by two split primes. -/

namespace Exp7.PrimePairs.Progressions

structure Row where
  p : ℕ
  r : ℕ
  first : ℕ
  stride : ℕ
  count : ℕ

def row : Fin 5 → Row
  | 0 => ⟨23003, 23399, 3900000009801785228809578828883, 15976766002929962510280, 244104470⟩
  | 1 => ⟨25409, 25799, 7800000002808527823375644738323, 19457970625453298778840, 400864004⟩
  | 2 => ⟨28109, 28499, 15600000019727692655182103727883, 23778371860263743562840, 656058375⟩
  | 3 => ⟨31121, 31489, 31200000008005246912178589144403, 29088378333345462691560, 1072593310⟩
  | 4 => ⟨34403, 34781, 62400000033710661995504515844323, 35517752574312143455320, 1058625540⟩

def wheel : ℕ := 29682952539240

def term (i : Fin 5) (j : ℕ) := (row i).first + (row i).stride * j

private theorem data_ok (i : Fin 5) :
    let a := row i
    a.p.Prime ∧ a.r.Prime ∧ 2 < a.p ∧ a.p < a.r ∧ a.r ≤ reach a.p ∧
    a.r ^ 7 < a.first ∧ floorQ ≤ a.first ∧
    a.first + a.stride * (a.count - 1) ≤ ceilingQ ∧ 0 < a.stride ∧
    a.p ∣ a.first + 1 ∧ a.r ∣ a.first + 1 ∧ a.p ∣ a.stride ∧ a.r ∣ a.stride ∧
    a.first ≡ 163 [MOD wheel] ∧ wheel ∣ a.stride := by
  fin_cases i <;> dsimp only [row] <;> refine ⟨by norm_num, by norm_num, ?_⟩ <;> decide +kernel

private theorem split_of_dvd {l q : ℕ} (h2 : 2 < l) (h : l ∣ q + 1) : Splits q l := by
  apply (splits_odd_iff _ (by omega)).mpr
  have hc : -(q : ℤ) ≡ 1 [ZMOD (l : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add, add_comm]
    exact_mod_cast h
  rw [jacobiSym.mod_left' hc, jacobiSym.one_left]

/-- Every term in each of the five rows is excluded without a splitting hypothesis. -/
theorem excluded (i : Fin 5) (j : ℕ) (hj : j < (row i).count) : ¬ IsExp7 (term i j) := by
  obtain ⟨hp,hr,h2,hpr,hreach,hs,hl,hu,_,hp1,hr1,hps,hrs,_,_⟩ := data_ok i
  let q := term i j
  have hfirst : (row i).first ≤ q := Nat.le_add_right _ _
  have hbound : q ≤ ceilingQ := le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show j ≤ (row i).count-1 by omega)) _) hu
  have hd {l : ℕ} (ha : l ∣ (row i).first+1) (hb : l ∣ (row i).stride) : l ∣ q+1 := by
    change l ∣ (row i).first + (row i).stride*j + 1
    rw [Nat.add_right_comm]
    exact dvd_add ha (dvd_mul_of_dvd_left hb _)
  intro hE
  exact (not_lt_of_ge hreach) (separated hE (hl.trans hfirst) hbound hp hr hpr (hs.trans_le hfirst)
    (split_of_dvd h2 (hd hp1 hps)) (split_of_dvd (by omega) (hd hr1 hrs)))

open QuadraticAlgebra in
/-- Membership in a progression excludes exponent seven for the actual class group. -/
theorem fundamental_excluded (a b : ℤ) [IsDomain (QuadraticAlgebra ℤ a b)]
    (hf : Int.IsFundamentalDiscr (discr a b)) (hn : discr a b < 0)
    (i : Fin 5) (j : ℕ) (hj : j < (row i).count) (hd : (discr a b).natAbs = term i j) :
    Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) ≠ 7 := by
  intro he
  obtain ⟨q,hq,h4,hdisc⟩ := prime_discr_of_exponent_seven' a b hf hn he
  have hsize : q = term i j := by simpa [hdisc] using hd
  exact excluded i j hj (hsize ▸ (isExp7_iff_exponent hq h4 hdisc).mpr he)

private theorem phase (i : Fin 5) (j : ℕ) : term i j ≡ 163 [MOD wheel] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ha,hb⟩ := data_ok i
  have hz : (row i).stride * j ≡ 0 [MOD wheel] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
  simpa [term] using ha.add hz

def smallPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37]

/-- The progression survives the mod-eight and all odd-prime inertness tests through 37. -/
theorem small_symbols (i : Fin 5) (j : ℕ) : term i j % 8 = 3 ∧
    ∀ l ∈ smallPrimes, jacobiSym (-(term i j : ℤ)) l = -1 := by
  have h := phase i j
  constructor
  · exact h.of_dvd (by decide : 8 ∣ wheel)
  intro l hl
  have hd : ∀ p ∈ smallPrimes, p ∣ wheel := by decide +kernel
  have hn := Int.neg_modEq_neg.mpr (Int.natCast_modEq_iff.mpr (h.of_dvd (hd l hl)))
  rw [jacobiSym.mod_left' hn]
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private theorem row_order (i k : Fin 5) (h : i < k) :
    (row i).first + (row i).stride*((row i).count-1) < (row k).first := by
  revert h
  fin_cases i <;> fin_cases k <;> decide +kernel

/-- Exactly 3,432,245,699 distinct integer sizes in the certified progressions. -/
theorem distinct_count :
    Fintype.card (Σ i : Fin 5, Fin (row i).count) = 3432245699 ∧
    Function.Injective (fun x : Σ i : Fin 5, Fin (row i).count ↦ term x.1 x.2.val) := by
  constructor
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rfl
  intro ⟨i,j⟩ ⟨k,m⟩ he
  have earlier {a b : Fin 5} (hab : a < b) (v : Fin (row a).count) (u : Fin (row b).count) :
      term a v.val < term b u.val :=
    lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (show v.val ≤ (row a).count - 1 by omega)) _)
      ((row_order a b hab).trans_le (Nat.le_add_right _ _))
  change term i j.val = term k m.val at he
  have hik : i = k := le_antisymm (le_of_not_gt (fun h ↦ (earlier h m j).ne he.symm))
    (le_of_not_gt (fun h ↦ (earlier h j m).ne he))
  subst k
  have hp := (data_ok i).2.2.2.2.2.2.2.2.1
  have hval := Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)
  cases Fin.ext hval
  rfl

end Exp7.PrimePairs.Progressions
