import Exp7Lean.Arithmetic.TwoSplitPrimes
import Mathlib.NumberTheory.LucasPrimality

namespace Exp7.PairedPilot

private abbrev P : ℕ := 30593
private abbrev R : ℕ := 30631
private abbrev L : ℕ := 39 * 10 ^ 29
private abbrev H : ℕ := 10 ^ 32
private abbrev E : ℕ := 4116338282297595636890633551747

private lemma prime_mem {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hs : ∀ t ∈ ps, Nat.Prime t) (hd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => simp at hd; exact (hp.ne_one hd).elim
  | cons a t ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hs a (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun k hk ↦ hs k (by simp [hk])) h))

private lemma lucas {n a : ℕ} (ps : List ℕ)
    (hs : ∀ t ∈ ps, Nat.Prime t) (he : ps.prod = n-1)
    (ha : (a : ZMod n)^(n-1) = 1)
    (hr : ∀ t ∈ ps, (a : ZMod n)^((n-1)/t) ≠ 1) : n.Prime := by
  apply lucas_primality n (a : ZMod n) ha
  intro t ht hd
  exact hr t (prime_mem ht ps hs (he ▸ hd))

private def ds : List ℕ → List ℕ
  | [] => [1]
  | p::ps => let vs := ds ps; vs ++ vs.map (p * ·)

private lemma covers (ps : List ℕ) (hs : ∀ t ∈ ps, Nat.Prime t)
    {s : ℕ} (hd : s ∣ ps.prod) : s ∈ ds ps := by
  induction ps generalizing s with
  | nil => simpa [ds] using (Nat.dvd_one.mp hd)
  | cons p ps ih =>
    have hp := hs p (by simp)
    have hps : ∀ t ∈ ps, Nat.Prime t := fun t ht ↦ hs t (by simp [ht])
    rw [List.prod_cons] at hd
    simp only [ds, List.mem_append, List.mem_map]
    by_cases h : p ∣ s
    · obtain ⟨k, rfl⟩ := h
      exact Or.inr ⟨k, ih hps ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd), rfl⟩
    · exact Or.inl (ih hps ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd))

private def delta (y v : ℕ) : ℤ := 4 * (P : ℤ)^7 * (v : ℤ)^2 - 4 * (R : ℤ)^7 * (y : ℤ)^2

private def rejects (y v s : ℕ) : Bool :=
  let z : ℤ := s
  let x := (z^2 + delta y v) / (2 * (v : ℤ) * z)
  let u := (z^2 - delta y v) / (2 * (y : ℤ) * z)
  let q : ℤ := (4 * (P : ℤ)^7 - x^2) / (y : ℤ)^2
  decide (q < (L:ℤ) ∨ (H:ℤ) < q ∨ q = (E:ℤ) ∨
    4 * (P : ℤ)^7 ≠ x^2 + q*(y : ℤ)^2 ∨ 4 * (R : ℤ)^7 ≠ u^2 + q*(v : ℤ)^2)

private lemma certify {y v : ℕ} (ps : List ℕ) (hs : ∀ t ∈ ps, Nat.Prime t)
    (he : ps.prod = (delta y v).natAbs)
    (hc : (ds ps).all (rejects y v) = true) :
    ∀ s : ℕ, s ∣ (delta y v).natAbs → rejects y v s = true := by
  intro s hd
  exact List.all_eq_true.mp hc s (covers ps hs (he ▸ hd))

private lemma reconstruct {q x y u v : ℕ} (hy : 0 < y) (hv : 0 < v)
    (hn : 0 < x*v+u*y)
    (hp : 4 * P^7 = x^2+q*y^2) (hr : 4 * R^7 = u^2+q*v^2)
    (hl : L ≤ q) (hh : q ≤ H)
    (h : ∀ s : ℕ, s ∣ (delta y v).natAbs → rejects y v s = true) : q = E := by
  let s := x*v+u*y
  have hs : (s : ℤ) = (x : ℤ)*v + (u : ℤ)*y := by simp [s]
  have hp' : 4 * (P:ℤ)^7 = (x:ℤ)^2+(q:ℤ)*(y:ℤ)^2 := by exact_mod_cast hp
  have hr' : 4 * (R:ℤ)^7 = (u:ℤ)^2+(q:ℤ)*(v:ℤ)^2 := by exact_mod_cast hr
  have hd : delta y v = ((x:ℤ)*v - (u:ℤ)*y) * s := by
    rw [hs]; unfold delta
    linear_combination (v:ℤ)^2 * hp' - (y:ℤ)^2 * hr'
  have hdv : s ∣ (delta y v).natAbs := by rw [hd, Int.natAbs_mul]; exact dvd_mul_left _ _
  have hspos : (0:ℤ) < s := by exact_mod_cast hn
  have hx : ((s:ℤ)^2 + delta y v) / (2 * (v:ℤ) * s) = x := by
    rw [hd, show (s:ℤ)^2 + ((x:ℤ)*v - (u:ℤ)*y)*s = x*(2*(v:ℤ)*s) by rw [hs]; ring]
    exact Int.mul_ediv_cancel _ (by positivity)
  have hu : ((s:ℤ)^2 - delta y v) / (2 * (y:ℤ) * s) = u := by
    rw [hd, show (s:ℤ)^2 - ((x:ℤ)*v - (u:ℤ)*y)*s = u*(2*(y:ℤ)*s) by rw [hs]; ring]
    exact Int.mul_ediv_cancel _ (by positivity)
  have hq : (4 * (P:ℤ)^7 - (x:ℤ)^2) / (y:ℤ)^2 = q := by
    rw [hp', add_sub_cancel_left]; exact Int.mul_ediv_cancel _ (by positivity)
  have hc := h s hdv
  simp only [rejects, hx, hu, hq, decide_eq_true_eq] at hc
  have hl' : (L:ℤ) ≤ q := by exact_mod_cast hl
  have hh' : (q:ℤ) ≤ H := by exact_mod_cast hh
  rcases hc with h₁ | h₂ | h₃ | h₄ | h₅
  · exact (not_lt_of_ge hl' h₁).elim
  · exact (not_lt_of_ge hh' h₂).elim
  · exact_mod_cast h₃
  · exact (h₄ hp').elim
  · exact (h₅ hr').elim

private def binPow {n : ℕ} (a : ZMod n) : ℕ → ℕ → ZMod n
  | 0, k => a^k
  | f+1, k =>
    if k = 0 then 1 else
      let b := binPow a f (k/2)
      if k%2 = 0 then b*b else b*b*a

private lemma binPow_eq {n : ℕ} (a : ZMod n) (f k : ℕ) : binPow a f k = a^k := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    simp only [binPow]
    split_ifs with h0 he
    · simp [h0]
    · rw [ih, ← pow_add]
      congr 1
      omega
    · rw [ih, ← pow_add, ← pow_succ]
      congr 1
      omega

private lemma certifiedPrime {n a : ℕ} (ps : List ℕ)
    (hs : ∀ t ∈ ps, Nat.Prime t) (he : ps.prod = n-1)
    (ha : binPow (a : ZMod n) 128 (n-1) = 1)
    (hr : ps.all (fun t ↦ decide (binPow (a : ZMod n) 128 ((n-1)/t) ≠ 1)) = true) :
    n.Prime := by
  refine lucas ps hs he (by simpa only [binPow_eq] using ha) ?_
  intro t ht
  simpa only [decide_eq_true_eq, binPow_eq] using List.all_eq_true.mp hr t ht

/- The following Lucas witnesses certify the prime factors of the 25 determinants. -/

private theorem pr2 : Nat.Prime 2 :=
  by norm_num

private theorem pr3 : Nat.Prime 3 :=
  by norm_num

private theorem pr5 : Nat.Prime 5 :=
  by norm_num

private theorem pr7 : Nat.Prime 7 :=
  by norm_num

private theorem pr11 : Nat.Prime 11 :=
  by norm_num

private theorem pr13 : Nat.Prime 13 :=
  by norm_num

private theorem pr17 : Nat.Prime 17 :=
  by norm_num

private theorem pr19 : Nat.Prime 19 :=
  by norm_num

private theorem pr23 : Nat.Prime 23 :=
  by norm_num

private theorem pr29 : Nat.Prime 29 :=
  by norm_num

private theorem pr31 : Nat.Prime 31 :=
  by norm_num

private theorem pr37 : Nat.Prime 37 :=
  by norm_num

private theorem pr41 : Nat.Prime 41 :=
  by norm_num

private theorem pr43 : Nat.Prime 43 :=
  by norm_num

private theorem pr47 : Nat.Prime 47 :=
  by norm_num

private theorem pr53 : Nat.Prime 53 :=
  by norm_num

private theorem pr59 : Nat.Prime 59 :=
  by norm_num

private theorem pr61 : Nat.Prime 61 :=
  by norm_num

private theorem pr67 : Nat.Prime 67 :=
  by norm_num

private theorem pr71 : Nat.Prime 71 :=
  by norm_num

private theorem pr73 : Nat.Prime 73 :=
  by norm_num

private theorem pr79 : Nat.Prime 79 :=
  by norm_num

private theorem pr83 : Nat.Prime 83 :=
  by norm_num

private theorem pr89 : Nat.Prime 89 :=
  by norm_num

private theorem pr101 : Nat.Prime 101 :=
  by norm_num

private theorem pr103 : Nat.Prime 103 :=
  by norm_num

private theorem pr107 : Nat.Prime 107 :=
  by norm_num

private theorem pr109 : Nat.Prime 109 :=
  by norm_num

private theorem pr113 : Nat.Prime 113 :=
  by norm_num

private theorem pr131 : Nat.Prime 131 :=
  by norm_num

private theorem pr137 : Nat.Prime 137 :=
  by norm_num

private theorem pr139 : Nat.Prime 139 :=
  by norm_num

private theorem pr149 : Nat.Prime 149 :=
  by norm_num

private theorem pr151 : Nat.Prime 151 :=
  by norm_num

private theorem pr167 : Nat.Prime 167 :=
  by norm_num

private theorem pr173 : Nat.Prime 173 :=
  by norm_num

private theorem pr179 : Nat.Prime 179 :=
  by norm_num

private theorem pr181 : Nat.Prime 181 :=
  by norm_num

private theorem pr191 : Nat.Prime 191 :=
  by norm_num

private theorem pr193 : Nat.Prime 193 :=
  by norm_num

private theorem pr199 : Nat.Prime 199 :=
  by norm_num

private theorem pr211 : Nat.Prime 211 :=
  by norm_num

private theorem pr223 : Nat.Prime 223 :=
  by norm_num

private theorem pr233 : Nat.Prime 233 :=
  by norm_num

private theorem pr241 : Nat.Prime 241 :=
  by norm_num

private theorem pr277 : Nat.Prime 277 :=
  by norm_num

private theorem pr293 : Nat.Prime 293 :=
  by norm_num

private theorem pr307 : Nat.Prime 307 :=
  by norm_num

private theorem pr311 : Nat.Prime 311 :=
  by norm_num

private theorem pr313 : Nat.Prime 313 :=
  by norm_num

private theorem pr317 : Nat.Prime 317 :=
  by norm_num

private theorem pr331 : Nat.Prime 331 :=
  by norm_num

private theorem pr347 : Nat.Prime 347 :=
  by norm_num

private theorem pr349 : Nat.Prime 349 :=
  by norm_num

private theorem pr353 : Nat.Prime 353 :=
  by norm_num

private theorem pr367 : Nat.Prime 367 :=
  by norm_num

private theorem pr383 : Nat.Prime 383 :=
  by norm_num

private theorem pr397 : Nat.Prime 397 :=
  by norm_num

private theorem pr409 : Nat.Prime 409 :=
  by norm_num

private theorem pr419 : Nat.Prime 419 :=
  by norm_num

private theorem pr431 : Nat.Prime 431 :=
  by norm_num

private theorem pr443 : Nat.Prime 443 :=
  by norm_num

private theorem pr461 : Nat.Prime 461 :=
  by norm_num

private theorem pr463 : Nat.Prime 463 :=
  by norm_num

private theorem pr521 : Nat.Prime 521 :=
  by norm_num

private theorem pr541 : Nat.Prime 541 :=
  by norm_num

private theorem pr641 : Nat.Prime 641 :=
  by norm_num

private theorem pr647 : Nat.Prime 647 :=
  by norm_num

private theorem pr673 : Nat.Prime 673 :=
  by norm_num

private theorem pr809 : Nat.Prime 809 :=
  by norm_num

private theorem pr821 : Nat.Prime 821 :=
  by norm_num

private theorem pr883 : Nat.Prime 883 :=
  by norm_num

private theorem pr907 : Nat.Prime 907 :=
  by norm_num

private theorem pr911 : Nat.Prime 911 :=
  by norm_num

private theorem pr947 : Nat.Prime 947 :=
  by norm_num

private theorem pr977 : Nat.Prime 977 :=
  by norm_num

private theorem pr1009 : Nat.Prime 1009 :=
  by norm_num

private theorem pr1019 : Nat.Prime 1019 :=
  by norm_num

private theorem pr1033 : Nat.Prime 1033 :=
  by norm_num

private theorem pr1069 : Nat.Prime 1069 :=
  by norm_num

private theorem pr1151 : Nat.Prime 1151 :=
  by norm_num

private theorem pr1319 : Nat.Prime 1319 :=
  by norm_num

private theorem pr1433 : Nat.Prime 1433 :=
  by norm_num

private theorem pr1439 : Nat.Prime 1439 :=
  by norm_num

private theorem pr1619 : Nat.Prime 1619 :=
  by norm_num

private theorem pr1663 : Nat.Prime 1663 :=
  by norm_num

private theorem pr1847 : Nat.Prime 1847 :=
  by norm_num

private theorem pr1861 : Nat.Prime 1861 :=
  by norm_num

private theorem pr1901 : Nat.Prime 1901 :=
  by norm_num

private theorem pr1997 : Nat.Prime 1997 :=
  by norm_num

private theorem pr2239 : Nat.Prime 2239 :=
  by norm_num

private theorem pr2243 : Nat.Prime 2243 :=
  by norm_num

private theorem pr2309 : Nat.Prime 2309 :=
  by norm_num

private theorem pr2339 : Nat.Prime 2339 :=
  by norm_num

private theorem pr2539 : Nat.Prime 2539 :=
  by norm_num

private theorem pr2609 : Nat.Prime 2609 :=
  by norm_num

private theorem pr2909 : Nat.Prime 2909 :=
  by norm_num

private theorem pr2953 : Nat.Prime 2953 :=
  by norm_num

private theorem pr3677 : Nat.Prime 3677 :=
  by norm_num

private theorem pr4603 : Nat.Prime 4603 :=
  by norm_num

private theorem pr4813 : Nat.Prime 4813 :=
  by norm_num

private theorem pr5171 : Nat.Prime 5171 :=
  by norm_num

private theorem pr5791 : Nat.Prime 5791 :=
  by norm_num

private theorem pr5807 : Nat.Prime 5807 :=
  by norm_num

private theorem pr5881 : Nat.Prime 5881 :=
  by norm_num

private theorem pr6299 : Nat.Prime 6299 :=
  by norm_num

private theorem pr6547 : Nat.Prime 6547 :=
  by norm_num

private theorem pr7901 : Nat.Prime 7901 :=
  by norm_num

private theorem pr9011 : Nat.Prime 9011 :=
  by norm_num

private theorem pr9227 : Nat.Prime 9227 :=
  by norm_num

private theorem pr10691 : Nat.Prime 10691 :=
  certifiedPrime (a := 2) [2, 5, 1069]
    (by simp [pr2, pr5, pr1069]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr11813 : Nat.Prime 11813 :=
  certifiedPrime (a := 2) [2, 2, 2953]
    (by simp [pr2, pr2953]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr11987 : Nat.Prime 11987 :=
  certifiedPrime (a := 2) [2, 13, 461]
    (by simp [pr2, pr13, pr461]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr12457 : Nat.Prime 12457 :=
  certifiedPrime (a := 10) [2, 2, 2, 3, 3, 173]
    (by simp [pr2, pr3, pr173]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr13259 : Nat.Prime 13259 :=
  certifiedPrime (a := 6) [2, 7, 947]
    (by simp [pr2, pr7, pr947]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr13291 : Nat.Prime 13291 :=
  certifiedPrime (a := 2) [2, 3, 5, 443]
    (by simp [pr2, pr3, pr5, pr443]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr15823 : Nat.Prime 15823 :=
  certifiedPrime (a := 3) [2, 3, 3, 3, 293]
    (by simp [pr2, pr3, pr293]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr16657 : Nat.Prime 16657 :=
  certifiedPrime (a := 5) [2, 2, 2, 2, 3, 347]
    (by simp [pr2, pr3, pr347]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr20063 : Nat.Prime 20063 :=
  certifiedPrime (a := 5) [2, 7, 1433]
    (by simp [pr2, pr7, pr1433]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr22541 : Nat.Prime 22541 :=
  certifiedPrime (a := 3) [2, 2, 5, 7, 7, 23]
    (by simp [pr2, pr5, pr7, pr23]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr23627 : Nat.Prime 23627 :=
  certifiedPrime (a := 2) [2, 11813]
    (by simp [pr2, pr11813]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr26053 : Nat.Prime 26053 :=
  certifiedPrime (a := 2) [2, 2, 3, 13, 167]
    (by simp [pr2, pr3, pr13, pr167]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr28879 : Nat.Prime 28879 :=
  certifiedPrime (a := 3) [2, 3, 4813]
    (by simp [pr2, pr3, pr4813]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr29917 : Nat.Prime 29917 :=
  certifiedPrime (a := 2) [2, 2, 3, 3, 3, 277]
    (by simp [pr2, pr3, pr277]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr35521 : Nat.Prime 35521 :=
  certifiedPrime (a := 7) [2, 2, 2, 2, 2, 2, 3, 5, 37]
    (by simp [pr2, pr3, pr5, pr37]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr35899 : Nat.Prime 35899 :=
  certifiedPrime (a := 2) [2, 3, 31, 193]
    (by simp [pr2, pr3, pr31, pr193]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr39023 : Nat.Prime 39023 :=
  certifiedPrime (a := 5) [2, 109, 179]
    (by simp [pr2, pr109, pr179]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr52363 : Nat.Prime 52363 :=
  certifiedPrime (a := 5) [2, 3, 3, 2909]
    (by simp [pr2, pr3, pr2909]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr53657 : Nat.Prime 53657 :=
  certifiedPrime (a := 3) [2, 2, 2, 19, 353]
    (by simp [pr2, pr19, pr353]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr54037 : Nat.Prime 54037 :=
  certifiedPrime (a := 2) [2, 2, 3, 3, 19, 79]
    (by simp [pr2, pr3, pr19, pr79]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr68041 : Nat.Prime 68041 :=
  certifiedPrime (a := 22) [2, 2, 2, 3, 3, 3, 3, 3, 5, 7]
    (by simp [pr2, pr3, pr5, pr7]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr70607 : Nat.Prime 70607 :=
  certifiedPrime (a := 5) [2, 43, 821]
    (by simp [pr2, pr43, pr821]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr80449 : Nat.Prime 80449 :=
  certifiedPrime (a := 7) [2, 2, 2, 2, 2, 2, 3, 419]
    (by simp [pr2, pr3, pr419]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr127331 : Nat.Prime 127331 :=
  certifiedPrime (a := 6) [2, 5, 7, 17, 107]
    (by simp [pr2, pr5, pr7, pr17, pr107]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr188107 : Nat.Prime 188107 :=
  certifiedPrime (a := 3) [2, 3, 107, 293]
    (by simp [pr2, pr3, pr107, pr293]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr189017 : Nat.Prime 189017 :=
  certifiedPrime (a := 3) [2, 2, 2, 23627]
    (by simp [pr2, pr23627]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr189583 : Nat.Prime 189583 :=
  certifiedPrime (a := 3) [2, 3, 19, 1663]
    (by simp [pr2, pr3, pr19, pr1663]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr202577 : Nat.Prime 202577 :=
  certifiedPrime (a := 3) [2, 2, 2, 2, 11, 1151]
    (by simp [pr2, pr11, pr1151]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr234139 : Nat.Prime 234139 :=
  certifiedPrime (a := 2) [2, 3, 39023]
    (by simp [pr2, pr3, pr39023]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr234287 : Nat.Prime 234287 :=
  certifiedPrime (a := 5) [2, 13, 9011]
    (by simp [pr2, pr13, pr9011]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr239137 : Nat.Prime 239137 :=
  certifiedPrime (a := 5) [2, 2, 2, 2, 2, 3, 47, 53]
    (by simp [pr2, pr3, pr47, pr53]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr252341 : Nat.Prime 252341 :=
  certifiedPrime (a := 10) [2, 2, 5, 11, 31, 37]
    (by simp [pr2, pr5, pr11, pr31, pr37]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr260189 : Nat.Prime 260189 :=
  certifiedPrime (a := 2) [2, 2, 29, 2243]
    (by simp [pr2, pr29, pr2243]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr270547 : Nat.Prime 270547 :=
  certifiedPrime (a := 2) [2, 3, 67, 673]
    (by simp [pr2, pr3, pr67, pr673]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr315373 : Nat.Prime 315373 :=
  certifiedPrime (a := 2) [2, 2, 3, 41, 641]
    (by simp [pr2, pr3, pr41, pr641]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr324223 : Nat.Prime 324223 :=
  certifiedPrime (a := 3) [2, 3, 54037]
    (by simp [pr2, pr3, pr54037]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr391273 : Nat.Prime 391273 :=
  certifiedPrime (a := 10) [2, 2, 2, 3, 7, 17, 137]
    (by simp [pr2, pr3, pr7, pr17, pr137]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr413201 : Nat.Prime 413201 :=
  certifiedPrime (a := 6) [2, 2, 2, 2, 5, 5, 1033]
    (by simp [pr2, pr5, pr1033]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr442457 : Nat.Prime 442457 :=
  certifiedPrime (a := 3) [2, 2, 2, 7, 7901]
    (by simp [pr2, pr7, pr7901]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr443129 : Nat.Prime 443129 :=
  certifiedPrime (a := 6) [2, 2, 2, 7, 41, 193]
    (by simp [pr2, pr7, pr41, pr193]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr520379 : Nat.Prime 520379 :=
  certifiedPrime (a := 2) [2, 260189]
    (by simp [pr2, pr260189]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr936557 : Nat.Prime 936557 :=
  certifiedPrime (a := 2) [2, 2, 234139]
    (by simp [pr2, pr234139]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1038383 : Nat.Prime 1038383 :=
  certifiedPrime (a := 5) [2, 199, 2609]
    (by simp [pr2, pr199, pr2609]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1082189 : Nat.Prime 1082189 :=
  certifiedPrime (a := 2) [2, 2, 270547]
    (by simp [pr2, pr270547]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1378339 : Nat.Prime 1378339 :=
  certifiedPrime (a := 2) [2, 3, 13, 41, 431]
    (by simp [pr2, pr3, pr13, pr41, pr431]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2018729 : Nat.Prime 2018729 :=
  certifiedPrime (a := 3) [2, 2, 2, 252341]
    (by simp [pr2, pr252341]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2072647 : Nat.Prime 2072647 :=
  certifiedPrime (a := 3) [2, 3, 3, 113, 1019]
    (by simp [pr2, pr3, pr113, pr1019]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2344387 : Nat.Prime 2344387 :=
  certifiedPrime (a := 2) [2, 3, 11, 35521]
    (by simp [pr2, pr3, pr11, pr35521]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2754281 : Nat.Prime 2754281 :=
  certifiedPrime (a := 3) [2, 2, 2, 5, 37, 1861]
    (by simp [pr2, pr5, pr37, pr1861]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr3178421 : Nat.Prime 3178421 :=
  certifiedPrime (a := 2) [2, 2, 5, 7, 73, 311]
    (by simp [pr2, pr5, pr7, pr73, pr311]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr3381089 : Nat.Prime 3381089 :=
  certifiedPrime (a := 3) [2, 2, 2, 2, 2, 19, 67, 83]
    (by simp [pr2, pr19, pr67, pr83]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4508201 : Nat.Prime 4508201 :=
  certifiedPrime (a := 3) [2, 2, 2, 5, 5, 22541]
    (by simp [pr2, pr5, pr22541]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4623467 : Nat.Prime 4623467 :=
  certifiedPrime (a := 2) [2, 367, 6299]
    (by simp [pr2, pr367, pr6299]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4914443 : Nat.Prime 4914443 :=
  certifiedPrime (a := 2) [2, 13, 189017]
    (by simp [pr2, pr13, pr189017]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5408017 : Nat.Prime 5408017 :=
  certifiedPrime (a := 5) [2, 2, 2, 2, 3, 61, 1847]
    (by simp [pr2, pr3, pr61, pr1847]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr6395639 : Nat.Prime 6395639 :=
  certifiedPrime (a := 19) [2, 17, 188107]
    (by simp [pr2, pr17, pr188107]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr6762179 : Nat.Prime 6762179 :=
  certifiedPrime (a := 2) [2, 3381089]
    (by simp [pr2, pr3381089]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8366927 : Nat.Prime 8366927 :=
  certifiedPrime (a := 5) [2, 349, 11987]
    (by simp [pr2, pr349, pr11987]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8498551 : Nat.Prime 8498551 :=
  certifiedPrime (a := 6) [2, 3, 5, 5, 53, 1069]
    (by simp [pr2, pr3, pr5, pr53, pr1069]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8682199 : Nat.Prime 8682199 :=
  certifiedPrime (a := 3) [2, 3, 7, 37, 37, 151]
    (by simp [pr2, pr3, pr7, pr37, pr151]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr9988553 : Nat.Prime 9988553 :=
  certifiedPrime (a := 3) [2, 2, 2, 7, 7, 83, 307]
    (by simp [pr2, pr7, pr83, pr307]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr10165409 : Nat.Prime 10165409 :=
  certifiedPrime (a := 6) [2, 2, 2, 2, 2, 11, 28879]
    (by simp [pr2, pr11, pr28879]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr15015079 : Nat.Prime 15015079 :=
  certifiedPrime (a := 6) [2, 3, 3, 3, 13, 73, 293]
    (by simp [pr2, pr3, pr13, pr73, pr293]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr15701639 : Nat.Prime 15701639 :=
  certifiedPrime (a := 7) [2, 19, 413201]
    (by simp [pr2, pr19, pr413201]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr19479403 : Nat.Prime 19479403 :=
  certifiedPrime (a := 2) [2, 3, 3, 1082189]
    (by simp [pr2, pr3, pr1082189]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr20330819 : Nat.Prime 20330819 :=
  certifiedPrime (a := 2) [2, 10165409]
    (by simp [pr2, pr10165409]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr20726471 : Nat.Prime 20726471 :=
  certifiedPrime (a := 17) [2, 5, 2072647]
    (by simp [pr2, pr5, pr2072647]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr22098931 : Nat.Prime 22098931 :=
  certifiedPrime (a := 2) [2, 3, 5, 7, 47, 2239]
    (by simp [pr2, pr3, pr5, pr7, pr47, pr2239]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr22621283 : Nat.Prime 22621283 :=
  certifiedPrime (a := 2) [2, 23, 37, 13291]
    (by simp [pr2, pr23, pr37, pr13291]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr22706857 : Nat.Prime 22706857 :=
  certifiedPrime (a := 5) [2, 2, 2, 3, 3, 315373]
    (by simp [pr2, pr3, pr315373]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr27333487 : Nat.Prime 27333487 :=
  certifiedPrime (a := 3) [2, 3, 3, 29, 52363]
    (by simp [pr2, pr3, pr29, pr52363]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr29025361 : Nat.Prime 29025361 :=
  certifiedPrime (a := 22) [2, 2, 2, 2, 3, 3, 5, 7, 13, 443]
    (by simp [pr2, pr3, pr5, pr7, pr13, pr443]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr33051373 : Nat.Prime 33051373 :=
  certifiedPrime (a := 2) [2, 2, 3, 2754281]
    (by simp [pr2, pr3, pr2754281]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr33857839 : Nat.Prime 33857839 :=
  certifiedPrime (a := 3) [2, 3, 3, 3, 3, 7, 73, 409]
    (by simp [pr2, pr3, pr7, pr73, pr409]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr40661639 : Nat.Prime 40661639 :=
  certifiedPrime (a := 7) [2, 20330819]
    (by simp [pr2, pr20330819]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr57531869 : Nat.Prime 57531869 :=
  certifiedPrime (a := 2) [2, 2, 71, 202577]
    (by simp [pr2, pr71, pr202577]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr64349099 : Nat.Prime 64349099 :=
  certifiedPrime (a := 2) [2, 11, 317, 9227]
    (by simp [pr2, pr11, pr317, pr9227]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr83222407 : Nat.Prime 83222407 :=
  certifiedPrime (a := 3) [2, 3, 3, 4623467]
    (by simp [pr2, pr3, pr4623467]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr104763949 : Nat.Prime 104763949 :=
  certifiedPrime (a := 2) [2, 2, 3, 19, 199, 2309]
    (by simp [pr2, pr3, pr19, pr199, pr2309]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr138261943 : Nat.Prime 138261943 :=
  certifiedPrime (a := 3) [2, 3, 3, 7, 13, 13, 43, 151]
    (by simp [pr2, pr3, pr7, pr13, pr43, pr151]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr198308239 : Nat.Prime 198308239 :=
  certifiedPrime (a := 3) [2, 3, 33051373]
    (by simp [pr2, pr3, pr33051373]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr251007893 : Nat.Prime 251007893 :=
  certifiedPrime (a := 2) [2, 2, 331, 189583]
    (by simp [pr2, pr331, pr189583]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr420422213 : Nat.Prime 420422213 :=
  certifiedPrime (a := 2) [2, 2, 7, 15015079]
    (by simp [pr2, pr7, pr15015079]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr449478847 : Nat.Prime 449478847 :=
  certifiedPrime (a := 3) [2, 3, 3, 367, 68041]
    (by simp [pr2, pr3, pr367, pr68041]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr544964569 : Nat.Prime 544964569 :=
  certifiedPrime (a := 11) [2, 2, 2, 3, 22706857]
    (by simp [pr2, pr3, pr22706857]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr553047773 : Nat.Prime 553047773 :=
  certifiedPrime (a := 2) [2, 2, 138261943]
    (by simp [pr2, pr138261943]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr586284683 : Nat.Prime 586284683 :=
  certifiedPrime (a := 2) [2, 313, 936557]
    (by simp [pr2, pr313, pr936557]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1438598279 : Nat.Prime 1438598279 :=
  certifiedPrime (a := 17) [2, 13, 47, 149, 7901]
    (by simp [pr2, pr13, pr47, pr149, pr7901]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1518072631 : Nat.Prime 1518072631 :=
  certifiedPrime (a := 6) [2, 3, 5, 17, 37, 80449]
    (by simp [pr2, pr3, pr5, pr17, pr37, pr80449]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1809702641 : Nat.Prime 1809702641 :=
  certifiedPrime (a := 3) [2, 2, 2, 2, 5, 22621283]
    (by simp [pr2, pr5, pr22621283]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2639388497 : Nat.Prime 2639388497 :=
  certifiedPrime (a := 3) [2, 2, 2, 2, 19, 8682199]
    (by simp [pr2, pr19, pr8682199]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5966711371 : Nat.Prime 5966711371 :=
  certifiedPrime (a := 3) [2, 3, 3, 3, 5, 22098931]
    (by simp [pr2, pr3, pr5, pr22098931]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8207985563 : Nat.Prime 8207985563 :=
  certifiedPrime (a := 6) [2, 7, 586284683]
    (by simp [pr2, pr7, pr586284683]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr22157477873 : Nat.Prime 22157477873 :=
  certifiedPrime (a := 3) [2, 2, 2, 2, 5791, 239137]
    (by simp [pr2, pr5791, pr239137]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr22516296973 : Nat.Prime 22516296973 :=
  certifiedPrime (a := 2) [2, 2, 3, 13, 139, 1038383]
    (by simp [pr2, pr3, pr13, pr139, pr1038383]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr25802185291 : Nat.Prime 25802185291 :=
  certifiedPrime (a := 7) [2, 3, 5, 7, 7, 7, 383, 6547]
    (by simp [pr2, pr3, pr5, pr7, pr383, pr6547]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr31933341491 : Nat.Prime 31933341491 :=
  certifiedPrime (a := 2) [2, 5, 31, 809, 127331]
    (by simp [pr2, pr5, pr31, pr809, pr127331]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr112980152867 : Nat.Prime 112980152867 :=
  certifiedPrime (a := 5) [2, 7, 2539, 3178421]
    (by simp [pr2, pr7, pr2539, pr3178421]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr164679138341 : Nat.Prime 164679138341 :=
  certifiedPrime (a := 3) [2, 2, 5, 15823, 520379]
    (by simp [pr2, pr5, pr15823, pr520379]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr174895640609 : Nat.Prime 174895640609 :=
  certifiedPrime (a := 3) [2, 2, 2, 2, 2, 13, 420422213]
    (by simp [pr2, pr13, pr420422213]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr207239019023 : Nat.Prime 207239019023 :=
  certifiedPrime (a := 5) [2, 7, 191, 241, 353, 911]
    (by simp [pr2, pr7, pr191, pr241, pr353, pr911]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr299022013117 : Nat.Prime 299022013117 :=
  certifiedPrime (a := 5) [2, 2, 3, 3, 23, 23, 15701639]
    (by simp [pr2, pr3, pr23, pr15701639]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr925159252387 : Nat.Prime 925159252387 :=
  certifiedPrime (a := 2) [2, 3, 1439, 1997, 53657]
    (by simp [pr2, pr3, pr1439, pr1997, pr53657]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1764304694773 : Nat.Prime 1764304694773 :=
  certifiedPrime (a := 2) [2, 2, 3, 29917, 4914443]
    (by simp [pr2, pr3, pr29917, pr4914443]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2387992289857 : Nat.Prime 2387992289857 :=
  certifiedPrime (a := 5) [2, 2, 2, 2, 2, 2, 3, 67, 5171, 35899]
    (by simp [pr2, pr3, pr67, pr5171, pr35899]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2896841796551 : Nat.Prime 2896841796551 :=
  certifiedPrime (a := 17) [2, 5, 5, 13, 1901, 2344387]
    (by simp [pr2, pr5, pr13, pr1901, pr2344387]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4058533615051 : Nat.Prime 4058533615051 :=
  certifiedPrime (a := 17) [2, 3, 3, 5, 5, 463, 19479403]
    (by simp [pr2, pr3, pr5, pr463, pr19479403]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr19924586164151 : Nat.Prime 19924586164151 :=
  certifiedPrime (a := 7) [2, 5, 5, 277, 1438598279]
    (by simp [pr2, pr5, pr277, pr1438598279]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr638165614303439 : Nat.Prime 638165614303439 :=
  certifiedPrime (a := 19) [2, 13, 234287, 104763949]
    (by simp [pr2, pr13, pr234287, pr104763949]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr764868750548303 : Nat.Prime 764868750548303 :=
  certifiedPrime (a := 5) [2, 19, 13259, 1518072631]
    (by simp [pr2, pr19, pr13259, pr1518072631]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4773972617965379 : Nat.Prime 4773972617965379 :=
  certifiedPrime (a := 2) [2, 29, 131, 223, 521, 5408017]
    (by simp [pr2, pr29, pr131, pr223, pr521, pr5408017]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr51053249144275121 : Nat.Prime 51053249144275121 :=
  certifiedPrime (a := 3) [2, 2, 2, 2, 5, 638165614303439]
    (by simp [pr2, pr5, pr638165614303439]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr66043233791089507 : Nat.Prime 66043233791089507 :=
  certifiedPrime (a := 2) [2, 3, 3, 3, 7, 29, 883, 1009, 6762179]
    (by simp [pr2, pr3, pr7, pr29, pr883, pr1009, pr6762179]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr298661599415582563 : Nat.Prime 298661599415582563 :=
  certifiedPrime (a := 2) [2, 3, 198308239, 251007893]
    (by simp [pr2, pr3, pr198308239, pr251007893]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1513406254535727581 : Nat.Prime 1513406254535727581 :=
  certifiedPrime (a := 2) [2, 2, 5, 7, 71, 907, 20063, 8366927]
    (by simp [pr2, pr5, pr7, pr71, pr907, pr20063, pr8366927]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1791969596493495379 : Nat.Prime 1791969596493495379 :=
  certifiedPrime (a := 2) [2, 3, 298661599415582563]
    (by simp [pr2, pr3, pr298661599415582563]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr3352372148806820189 : Nat.Prime 3352372148806820189 :=
  certifiedPrime (a := 2) [2, 2, 7, 71, 79, 103, 207239019023]
    (by simp [pr2, pr7, pr71, pr79, pr103, pr207239019023]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr6163515891826857017 : Nat.Prime 6163515891826857017 :=
  certifiedPrime (a := 3) [2, 2, 2, 241, 10691, 299022013117]
    (by simp [pr2, pr241, pr10691, pr299022013117]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr19020451331833778017 : Nat.Prime 19020451331833778017 :=
  certifiedPrime (a := 5) [2, 2, 2, 2, 2, 3, 3, 66043233791089507]
    (by simp [pr2, pr3, pr66043233791089507]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr40228465785681842269 : Nat.Prime 40228465785681842269 :=
  certifiedPrime (a := 2) [2, 2, 3, 3352372148806820189]
    (by simp [pr2, pr3, pr3352372148806820189]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr80570544542136949037 : Nat.Prime 80570544542136949037 :=
  certifiedPrime (a := 2) [2, 2, 11, 647, 977, 2896841796551]
    (by simp [pr2, pr11, pr647, pr977, pr2896841796551]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr106599184213246452649 : Nat.Prime 106599184213246452649 :=
  certifiedPrime (a := 7) [2, 2, 2, 3, 3, 29, 51053249144275121]
    (by simp [pr2, pr3, pr29, pr51053249144275121]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr205609216573927233173 : Nat.Prime 205609216573927233173 :=
  certifiedPrime (a := 2) [2, 2, 7, 41, 89, 101, 19924586164151]
    (by simp [pr2, pr7, pr41, pr89, pr101, pr19924586164151]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr314443336147803195989 : Nat.Prime 314443336147803195989 :=
  certifiedPrime (a := 2) [2, 2, 1319, 9988553, 5966711371]
    (by simp [pr2, pr1319, pr9988553, pr5966711371]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2385601856923479540091 : Nat.Prime 2385601856923479540091 :=
  certifiedPrime (a := 2) [2, 3, 5, 16657, 4773972617965379]
    (by simp [pr2, pr3, pr5, pr16657, pr4773972617965379]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr35034337376196733001227 : Nat.Prime 35034337376196733001227 :=
  certifiedPrime (a := 5) [2, 3, 3677, 391273, 4058533615051]
    (by simp [pr2, pr3, pr3677, pr391273, pr4058533615051]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr979485305729225863443793 : Nat.Prime 979485305729225863443793 :=
  certifiedPrime (a := 10) [2, 2, 2, 2, 3, 7, 25802185291, 112980152867]
    (by simp [pr2, pr3, pr7, pr25802185291, pr112980152867]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr250657716237258867820847903 : Nat.Prime 250657716237258867820847903 :=
  certifiedPrime (a := 10) [2, 13, 29, 443129, 33857839, 22157477873]
    (by simp [pr2, pr13, pr29, pr443129, pr33857839, pr22157477873]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1501264844441997228260077093 : Nat.Prime 1501264844441997228260077093 :=
  certifiedPrime (a := 2) [2, 2, 3, 11, 23, 2018729, 449478847, 544964569]
    (by simp [pr2, pr3, pr11, pr23, pr2018729, pr449478847, pr544964569]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr590200018167636548049970452479 : Nat.Prime 590200018167636548049970452479 :=
  certifiedPrime (a := 11) [2, 164679138341, 1791969596493495379]
    (by simp [pr2, pr164679138341, pr1791969596493495379]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem cell11 : delta 1 1 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 1 1).natAbs → rejects 1 1 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 19, 5881, 979485305729225863443793]
    (by simp [pr2, pr19, pr5881, pr979485305729225863443793]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell12 : delta 1 2 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 1 2).natAbs → rejects 1 2 s = true :=
  ⟨by decide +kernel, certify [2, 2, 11, 13, 647, 673, 12457, 553047773, 174895640609]
    (by simp [pr2, pr11, pr13, pr647, pr673, pr12457, pr553047773, pr174895640609]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell13 : delta 1 3 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 1 3).natAbs → rejects 1 3 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 7, 397, 26053, 1809702641, 764868750548303]
    (by simp [pr2, pr7, pr397, pr26053, pr1809702641, pr764868750548303]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell14 : delta 1 4 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 1 4).natAbs → rejects 1 4 s = true :=
  ⟨by decide +kernel, certify [2, 2, 7, 22516296973, 2385601856923479540091]
    (by simp [pr2, pr7, pr22516296973, pr2385601856923479540091]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell15 : delta 1 5 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 1 5).natAbs → rejects 1 5 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 17, 70607, 250657716237258867820847903]
    (by simp [pr2, pr17, pr70607, pr250657716237258867820847903]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell21 : delta 2 1 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 2 1).natAbs → rejects 2 1 s = true :=
  ⟨by decide +kernel, certify [2, 2, 7, 1764304694773, 6163515891826857017]
    (by simp [pr2, pr7, pr1764304694773, pr6163515891826857017]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell22 : delta 2 2 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 2 2).natAbs → rejects 2 2 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 2, 2, 19, 5881, 979485305729225863443793]
    (by simp [pr2, pr19, pr5881, pr979485305729225863443793]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell23 : delta 2 3 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 2 3).natAbs → rejects 2 3 s = true :=
  ⟨by decide +kernel, certify [2, 2, 211, 590200018167636548049970452479]
    (by simp [pr2, pr211, pr590200018167636548049970452479]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell24 : delta 2 4 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 2 4).natAbs → rejects 2 4 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 2, 11, 13, 647, 673, 12457, 553047773, 174895640609]
    (by simp [pr2, pr11, pr13, pr647, pr673, pr12457, pr553047773, pr174895640609]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell25 : delta 2 5 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 2 5).natAbs → rejects 2 5 s = true :=
  ⟨by decide +kernel, certify [2, 2, 37, 181, 223, 2339, 40661639, 57531869, 64349099]
    (by simp [pr2, pr37, pr181, pr223, pr2339, pr40661639, pr57531869, pr64349099]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell31 : delta 3 1 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 3 1).natAbs → rejects 3 1 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 324223, 4508201, 29025361, 2387992289857]
    (by simp [pr2, pr324223, pr4508201, pr29025361, pr2387992289857]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell32 : delta 3 2 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 3 2).natAbs → rejects 3 2 s = true :=
  ⟨by decide +kernel, certify [2, 2, 7, 17, 23, 31, 1501264844441997228260077093]
    (by simp [pr2, pr7, pr17, pr23, pr31, pr1501264844441997228260077093]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell33 : delta 3 3 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 3 3).natAbs → rejects 3 3 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 3, 3, 19, 5881, 979485305729225863443793]
    (by simp [pr2, pr3, pr19, pr5881, pr979485305729225863443793]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell34 : delta 3 4 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 3 4).natAbs → rejects 3 4 s = true :=
  ⟨by decide +kernel, certify [2, 2, 1378339, 83222407, 1513406254535727581]
    (by simp [pr2, pr1378339, pr83222407, pr1513406254535727581]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell35 : delta 3 5 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 3 5).natAbs → rejects 3 5 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 7, 7, 11, 541, 8498551, 80570544542136949037]
    (by simp [pr2, pr7, pr11, pr541, pr8498551, pr80570544542136949037]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell41 : delta 4 1 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 4 1).natAbs → rejects 4 1 s = true :=
  ⟨by decide +kernel, certify [2, 2, 59, 191, 277, 6395639, 19020451331833778017]
    (by simp [pr2, pr59, pr191, pr277, pr6395639, pr19020451331833778017]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell42 : delta 4 2 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 4 2).natAbs → rejects 4 2 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 2, 7, 1764304694773, 6163515891826857017]
    (by simp [pr2, pr7, pr1764304694773, pr6163515891826857017]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell43 : delta 4 3 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 4 3).natAbs → rejects 4 3 s = true :=
  ⟨by decide +kernel, certify [2, 2, 11, 17, 27333487, 35034337376196733001227]
    (by simp [pr2, pr11, pr17, pr27333487, pr35034337376196733001227]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell44 : delta 4 4 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 4 4).natAbs → rejects 4 4 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 2, 2, 2, 2, 19, 5881, 979485305729225863443793]
    (by simp [pr2, pr19, pr5881, pr979485305729225863443793]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell45 : delta 4 5 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 4 5).natAbs → rejects 4 5 s = true :=
  ⟨by decide +kernel, certify [2, 2, 7, 13, 23, 2639388497, 40228465785681842269]
    (by simp [pr2, pr7, pr13, pr23, pr2639388497, pr40228465785681842269]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell51 : delta 5 1 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 5 1).natAbs → rejects 5 1 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 7, 11, 101, 4603, 442457, 20726471, 925159252387]
    (by simp [pr2, pr7, pr11, pr101, pr4603, pr442457, pr20726471, pr925159252387]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell52 : delta 5 2 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 5 2).natAbs → rejects 5 2 s = true :=
  ⟨by decide +kernel, certify [2, 2, 53, 31933341491, 314443336147803195989]
    (by simp [pr2, pr53, pr31933341491, pr314443336147803195989]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell53 : delta 5 3 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 5 3).natAbs → rejects 5 3 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 13, 67, 233, 1619, 5807, 106599184213246452649]
    (by simp [pr2, pr13, pr67, pr233, pr1619, pr5807, pr106599184213246452649]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell54 : delta 5 4 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 5 4).natAbs → rejects 5 4 s = true :=
  ⟨by decide +kernel, certify [2, 2, 137, 8207985563, 205609216573927233173]
    (by simp [pr2, pr137, pr8207985563, pr205609216573927233173]) (by decide +kernel) (by decide +kernel)⟩

private theorem cell55 : delta 5 5 ≠ 0 ∧
    ∀ s : ℕ, s ∣ (delta 5 5).natAbs → rejects 5 5 s = true :=
  ⟨by decide +kernel, certify [2, 2, 2, 5, 5, 19, 5881, 979485305729225863443793]
    (by simp [pr2, pr5, pr19, pr5881, pr979485305729225863443793]) (by decide +kernel) (by decide +kernel)⟩

/-- Complete intersection of the two raw norm equations in the first conductor row. -/
theorem equations_force_candidate {q x y u v : ℕ} (hl : L ≤ q) (hh : q ≤ H)
    (hy : 0 < y) (hv : 0 < v)
    (hp : 4 * P^7 = x^2+q*y^2) (hr : 4 * R^7 = u^2+q*v^2) : q = E := by
  have limit {p x y : ℕ} (h : 4*p^7 = x^2+q*y^2) (hmax : 4*p^7 < L*36) : y ≤ 5 := by
    by_contra! hlarge
    have hs : 36 ≤ y^2 := by nlinarith
    have hm := Nat.mul_le_mul hl hs
    omega
  have h₁ := limit hp (by decide)
  have h₂ := limit hr (by decide)
  have hc : delta y v ≠ 0 ∧ ∀ s : ℕ, s ∣ (delta y v).natAbs → rejects y v s = true := by
    interval_cases y <;> interval_cases v <;>
      first | exact cell11 | exact cell12 | exact cell13 | exact cell14 | exact cell15
            | exact cell21 | exact cell22 | exact cell23 | exact cell24 | exact cell25
            | exact cell31 | exact cell32 | exact cell33 | exact cell34 | exact cell35
            | exact cell41 | exact cell42 | exact cell43 | exact cell44 | exact cell45
            | exact cell51 | exact cell52 | exact cell53 | exact cell54 | exact cell55
  apply reconstruct hy hv _ hp hr hl hh hc.2
  by_contra! hz
  have hx : x = 0 := by
    by_contra! hn
    have : 0 < x*v := by positivity
    omega
  have hu : u = 0 := by
    by_contra! hn
    have : 0 < u*y := by positivity
    omega
  subst x; subst u
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hp hr
  apply hc.1
  unfold delta
  have h₃ : 4*(P:ℤ)^7 = (q:ℤ)*(y:ℤ)^2 := by exact_mod_cast hp
  have h₄ : 4*(R:ℤ)^7 = (q:ℤ)*(v:ℤ)^2 := by exact_mod_cast hr
  rw [h₃, h₄]; ring

/-- The exceptional integer really realizes both equations and is composite. -/
theorem unique_candidate_witness :
    4 * (30593 : ℕ)^7 = 9808663707115841^2 + E ∧
    4 * (30631 : ℕ)^7 = 8009666105995039^2 + E * 3^2 ∧
    E = 13 * 316641406330584279760817965519 := by decide +kernel

/-- Both of these split primes preclude class-group exponent seven throughout the row. -/
theorem not_isExp7_of_paired_splits {q : ℕ} (hl : 39 * 10^29 ≤ q) (hh : q ≤ 10^32)
    (hs : Splits q 30593) (ht : Splits q 30631) : ¬ IsExp7 q := by
  intro hE
  obtain ⟨x,y,hp⟩ := hE.exists_normWitness (by norm_num : Nat.Prime 30593) (by omega) hs
  obtain ⟨u,v,hr⟩ := hE.exists_normWitness (by norm_num : Nat.Prime 30631) (by omega) ht
  have he := equations_force_candidate hl hh hp.y_pos hr.y_pos hp.equation hr.equation
  have hq := hE.1
  rw [he] at hq
  exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ E) (by decide) (by decide)) hq

#print axioms equations_force_candidate
#print axioms unique_candidate_witness
#print axioms not_isExp7_of_paired_splits

end Exp7.PairedPilot
