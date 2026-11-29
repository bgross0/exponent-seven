import Exp7Lean.Arithmetic.NormBounds
import Exp7Lean.Fundamental

/-! Completeness for the native census and arithmetic of its kernel-checked witnesses. -/

namespace Exp7.CensusLedger

abbrev wheel : ℕ := 8 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41
abbrev lower : ℕ := 258011 * wheel
abbrev upper : ℕ := (258011 + 832) * wheel

structure Witness where
  conductor : ℕ
  prime : ℕ
  rootOrFactor : ℕ

/-- A zero prime field encodes a proper divisor of a composite conductor. Otherwise
the witness gives a root of minus the conductor modulo an odd prime. -/
def Witness.valid (bound : ℕ) (w : Witness) : Bool :=
  if w.prime = 0 then decide (1 < w.rootOrFactor ∧ w.rootOrFactor < w.conductor ∧
    w.conductor % w.rootOrFactor = 0)
  else decide (w.prime.Prime ∧ 2 < w.prime ∧ w.prime ≤ bound ∧
    (w.conductor + w.rootOrFactor ^ 2) % w.prime = 0)

/-- The only native enumeration premise. The two implementations enumerate the
stronger set of all integers in this progression having every odd symbol through 193
equal to minus one. For prime conductors above the cutoff these descriptions agree. -/
def Complete (rows : List Witness) : Prop :=
  ∀ q, q.Prime → q % 8 = 3 → lower ≤ q → q < upper →
    (∀ p, p.Prime → p ≤ 193 → ¬ Splits q p) → ∃ w ∈ rows, w.conductor = q

theorem Witness.exists_split {q bound : ℕ} {w : Witness} (he : w.conductor = q)
    (h : w.valid bound = true) (hq : q.Prime) (hb : bound < q) :
    ∃ p : ℕ, p.Prime ∧ p ≤ bound ∧ Splits q p := by
  subst q
  unfold Witness.valid at h
  split at h
  · obtain ⟨hl, hu, hd⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hd) with hh | hh <;> omega
  · obtain ⟨hp, h2, hpb, hd⟩ := of_decide_eq_true h
    have hdvd := Nat.dvd_of_mod_eq_zero hd
    have hx : ¬ w.prime ∣ w.rootOrFactor := by
      intro hdiv
      have hqdiv := (Nat.dvd_add_left (dvd_pow hdiv (by decide : 2 ≠ 0))).mp hdvd
      exact (hpb.trans_lt hb).ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hqdiv)
    refine ⟨_, hp, hpb, (splits_odd_iff _ (by omega)).mpr ?_⟩
    have hc : -(w.conductor : ℤ) ≡ (w.rootOrFactor : ℤ)^2 [ZMOD (w.prime : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [sub_neg_eq_add, add_comm]
      exact_mod_cast hdvd
    rw [jacobiSym.mod_left' hc]
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hx).symm

theorem small_split_of_complete {rows : List Witness} {bound q : ℕ}
    (ok : rows.all (Witness.valid bound) = true) (hc : Complete rows)
    (hlo : 193 ≤ bound) (hhi : bound < lower)
    (hq : q.Prime) (h8 : q % 8 = 3) (hl : lower ≤ q) (hu : q < upper) :
    ∃ p : ℕ, p.Prime ∧ p ≤ bound ∧ Splits q p := by
  classical
  by_cases hy : ∃ p : ℕ, p.Prime ∧ p ≤ 193 ∧ Splits q p
  · obtain ⟨p, hp, hb, hs⟩ := hy
    exact ⟨p, hp, hb.trans hlo, hs⟩
  · obtain ⟨w, hw, he⟩ := hc q hq h8 hl hu (fun p hp hb hs ↦ hy ⟨p, hp, hb, hs⟩)
    exact Witness.exists_split he (List.all_eq_true.mp ok w hw) hq (hhi.trans_le hl)

theorem excluded_of_complete {rows : List Witness} {bound q : ℕ}
    (ok : rows.all (Witness.valid bound) = true) (hc : Complete rows) (hlo : 193 ≤ bound)
    (hhi : bound < lower) (hsize : 4 * bound ^ 7 < lower) (hl : lower ≤ q) (hu : q < upper) :
    ¬ IsExp7 q := by
  intro he
  obtain ⟨p, hp, hb, hs⟩ := small_split_of_complete ok hc hlo hhi he.1
    (he.mod_eight_of_large ((by decide : 4 * 2 ^ 7 < lower).trans_le hl)) hl hu
  exact he.no_split_le (hsize.trans_le hl) hp hb hs

end Exp7.CensusLedger
