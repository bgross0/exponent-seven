import Exp7Lean.CM.Lattice71
import Exp7Lean.CM.Torus71
import Exp7Lean.RingClass.Tower71

/-!
# The norm-two orbit of literal complex ideal lattices

The equivalence relation used here is complex homothety of the actual
embedded lattices. The comparison with the arithmetic class group is proved
from that relation. In particular, the cyclic orbit statements concern the
literal powers of the actual ideal `(2,f*omega)` in the common fraction field.

The geometric quotient map induced by inclusion is directed from the lattice
of `J_f I` to that of `I`. Thus positive multiplication of ideal classes runs
opposite to the direction of this quotient map. No identification with a
stored modular-polynomial graph or an algebraic isogeny is asserted here.
-/

namespace Exp7.K71IdealOrbit

open K71Order K71ClassMap K71Lattice K71Boundary K71Transitions
open scoped nonZeroDivisors Pointwise

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

local instance (f : ℕ) [NeZero f] : IsFractionRing (order f) K :=
  order_isFractionRing (NeZero.ne f)

/-- Literal complex homothety of the images of invertible ideals. -/
def complexHomothety (f : ℕ) [NeZero f] :
    Setoid (FractionalIdeal (order f)⁰ K)ˣ where
  r U V := ∃ z : ℂˣ, (z : ℂ) • (idealLattice f U.val : Set ℂ) =
    (idealLattice f V.val : Set ℂ)
  iseqv := {
    refl := fun U => (classGroup_eq_iff_homothetic f U U).mp rfl
    symm := fun h => (classGroup_eq_iff_homothetic f _ _).mp
      ((classGroup_eq_iff_homothetic f _ _).mpr h).symm
    trans := fun h h' => (classGroup_eq_iff_homothetic f _ _).mp
      (((classGroup_eq_iff_homothetic f _ _).mpr h).trans
        ((classGroup_eq_iff_homothetic f _ _).mpr h')) }

/-- Classes of actual ideal lattices modulo arbitrary nonzero complex scaling. -/
def LatticeClasses (f : ℕ) [NeZero f] := Quotient (complexHomothety f)

/-- The geometric homothety class represented by an actual fractional ideal. -/
def classOf (f : ℕ) [NeZero f] (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    LatticeClasses f := Quotient.mk (complexHomothety f) U

theorem classOf_eq_iff (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ) :
    classOf f U = classOf f V ↔
      ∃ z : ℂˣ, (z : ℂ) • (idealLattice f U.val : Set ℂ) =
        (idealLattice f V.val : Set ℂ) := Quotient.eq

/-- The class-group comparison descends from literal complex homothety. -/
def arithmeticClass (f : ℕ) [NeZero f] : LatticeClasses f → ClassGroup (order f) :=
  Quotient.lift (ClassGroup.mk K)
    (fun U V h => (classGroup_eq_iff_homothetic f U V).mpr h)

@[simp] theorem arithmeticClass_classOf (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    arithmeticClass f (classOf f U) = ClassGroup.mk K U := rfl

theorem arithmeticClass_bijective (f : ℕ) [NeZero f] :
    Function.Bijective (arithmeticClass f) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h U =>
      induction y using Quotient.inductionOn with
      | h V =>
        intro h
        exact (classOf_eq_iff f U V).mpr
          ((classGroup_eq_iff_homothetic f U V).mp h)
  · intro c
    refine ClassGroup.induction K (fun U => ?_) c
    exact ⟨classOf f U, rfl⟩

/-- A proved equivalence from literal lattice homothety to arithmetic classes. -/
def arithmeticEquiv (f : ℕ) [NeZero f] : LatticeClasses f ≃ ClassGroup (order f) :=
  Equiv.ofBijective (arithmeticClass f) (arithmeticClass_bijective f)

@[simp] theorem arithmeticEquiv_classOf (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    arithmeticEquiv f (classOf f U) = ClassGroup.mk K U := rfl

/-- Multiplication by an actual invertible ideal, descended through homothety. -/
def multiplyIdeal (f : ℕ) [NeZero f] (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    LatticeClasses f → LatticeClasses f :=
  Quotient.map (fun V => U * V) (fun V W h =>
    (classGroup_eq_iff_homothetic f _ _).mp (by
      simp only [map_mul]
      rw [(classGroup_eq_iff_homothetic f V W).mpr h]))

@[simp] theorem multiplyIdeal_classOf (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ) :
    multiplyIdeal f U (classOf f V) = classOf f (U * V) := rfl

theorem arithmeticEquiv_multiplyIdeal (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) (x : LatticeClasses f) :
    arithmeticEquiv f (multiplyIdeal f U x) =
      ClassGroup.mk K U * arithmeticEquiv f x := by
  induction x using Quotient.inductionOn with
  | h V => exact map_mul (ClassGroup.mk K) U V

/-- Actual ideal-class action on literal complex-lattice homothety classes. -/
def act (f : ℕ) [NeZero f] (c : ClassGroup (order f)) (x : LatticeClasses f) :
    LatticeClasses f := (arithmeticEquiv f).symm (c * arithmeticEquiv f x)

@[simp] theorem arithmeticEquiv_act (f : ℕ) [NeZero f]
    (c : ClassGroup (order f)) (x : LatticeClasses f) :
    arithmeticEquiv f (act f c x) = c * arithmeticEquiv f x :=
  (arithmeticEquiv f).apply_symm_apply _

/-- The class action is literally multiplication of the representing ideals. -/
theorem act_classOf (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ) :
    act f (ClassGroup.mk K U) (classOf f V) = classOf f (U * V) := by
  apply (arithmeticEquiv f).injective
  simp only [arithmeticEquiv_act, arithmeticEquiv_classOf, map_mul]

theorem act_one (f : ℕ) [NeZero f] (x : LatticeClasses f) : act f 1 x = x := by
  apply (arithmeticEquiv f).injective
  simp only [arithmeticEquiv_act, one_mul]

theorem act_mul (f : ℕ) [NeZero f] (c d : ClassGroup (order f))
    (x : LatticeClasses f) : act f (c * d) x = act f c (act f d x) := by
  apply (arithmeticEquiv f).injective
  simp only [arithmeticEquiv_act, mul_assoc]

/-- Between any two literal ideal-lattice classes there is exactly one acting
arithmetic ideal class. -/
theorem act_simply_transitive (f : ℕ) [NeZero f] (x y : LatticeClasses f) :
    ∃! c : ClassGroup (order f), act f c x = y := by
  refine ⟨arithmeticEquiv f y * (arithmeticEquiv f x)⁻¹, ?_, ?_⟩
  · apply (arithmeticEquiv f).injective
    simp only [arithmeticEquiv_act, mul_assoc, inv_mul_cancel, mul_one]
  · intro c hc
    have h := congrArg (arithmeticEquiv f) hc
    rw [arithmeticEquiv_act] at h
    exact eq_mul_inv_iff_mul_eq.mpr h

/-- The selected actual norm-two ideal as a unit in the common fraction field. -/
def normTwoUnit (f : ℕ) [NeZero f] (hf : Odd f) :
    (FractionalIdeal (order f)⁰ K)ˣ :=
  Units.map (FractionalIdeal.canonicalEquiv (order f)⁰ (FractionRing (order f)) K).toMonoidHom
    (twoIdealUnit f hf)

@[simp] theorem coe_normTwoUnit (f : ℕ) [NeZero f] (hf : Odd f) :
    (normTwoUnit f hf : FractionalIdeal (order f)⁰ K) = idealTwo f := by
  change FractionalIdeal.canonicalEquiv (order f)⁰ (FractionRing (order f)) K
    (twoIdealUnit f hf : FractionalIdeal (order f)⁰ (FractionRing (order f))) = _
  rw [coe_twoIdealUnit, FractionalIdeal.canonicalEquiv_coeIdeal]

@[simp] theorem normTwoUnit_class (f : ℕ) [NeZero f] (hf : Odd f) :
    ClassGroup.mk K (normTwoUnit f hf) = twoClass f hf := by
  exact ClassGroup.mk_canonicalEquiv (FractionRing (order f)) K (twoIdealUnit f hf)

/-- The actual multiplication representative is exactly the source lattice of
the quotient map `C/(J_f I) -> C/I`. -/
theorem normTwoUnit_mul_val (f : ℕ) [NeZero f] (hf : Odd f)
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    (normTwoUnit f hf * U).val = K71Torus.stepIdeal f U.val := by
  simp only [Units.val_mul, coe_normTwoUnit, K71Torus.stepIdeal]

/-- Positive ideal action sends `[I]` to `[J_f I]`, the source of the actual
two-point quotient map with target `[I]`. -/
theorem normTwo_action_orientation (f : ℕ) [NeZero f] (hf : Odd f)
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    act f (twoClass f hf) (classOf f U) = classOf f (normTwoUnit f hf * U) := by
  rw [← normTwoUnit_class]
  exact act_classOf f _ U

/-- The selected ideal at a positive five-power level. -/
def levelUnit (n : ℕ) : (FractionalIdeal (order (5 ^ (n + 1)))⁰ K)ˣ :=
  normTwoUnit (5 ^ (n + 1)) ((by decide : Odd 5).pow (n := n + 1))

@[simp] theorem levelUnit_class (n : ℕ) :
    ClassGroup.mk K (levelUnit n) = levelClass (n + 1) :=
  normTwoUnit_class _ _

@[simp] theorem levelUnit_val (n : ℕ) :
    (levelUnit n).val = (idealTwo (5 ^ (n + 1)) :
      FractionalIdeal (order (5 ^ (n + 1)))⁰ K) := coe_normTwoUnit _ _

/-- Coordinates on the actual complex ideal-lattice homothety classes. -/
def orbitCoordinates (n : ℕ) :
    ZMod (28 * 5 ^ n) ≃ LatticeClasses (5 ^ (n + 1)) :=
  Multiplicative.ofAdd.trans
    ((normTwoCoordinates n).toEquiv.trans (arithmeticEquiv (5 ^ (n + 1))).symm)

/-- Integer orbit coordinates are represented by literal powers of the
specified ideal in the common fraction field. -/
theorem orbitCoordinates_intCast (n : ℕ) (i : ℤ) :
    orbitCoordinates n (i : ZMod (28 * 5 ^ n)) =
      classOf (5 ^ (n + 1)) (levelUnit n ^ i) := by
  apply (arithmeticEquiv (5 ^ (n + 1))).injective
  simp only [orbitCoordinates, Equiv.trans_apply, Equiv.apply_symm_apply,
    arithmeticEquiv_classOf]
  change normTwoCoordinates n (Multiplicative.ofAdd (i : ZMod (28 * 5 ^ n))) =
    ClassGroup.mk K (levelUnit n ^ i)
  rw [K71Tower.normTwoCoordinates_intCast, map_zpow, levelUnit_class]

/-- There are exactly `28*5^n` literal ideal-lattice homothety classes. -/
theorem latticeClasses_card (n : ℕ) :
    Nat.card (LatticeClasses (5 ^ (n + 1))) = 28 * 5 ^ n := by
  rw [Nat.card_congr (orbitCoordinates n).symm, Nat.card_zmod]

/-- No two powers of the specified ideal have complex-homothetic lattices
unless their exponents agree in the proved cyclic quotient. -/
theorem powers_homothetic_iff (n : ℕ) (i j : ℤ) :
    (∃ z : ℂˣ,
      (z : ℂ) • (idealLattice (5 ^ (n + 1)) (levelUnit n ^ i).val : Set ℂ) =
        (idealLattice (5 ^ (n + 1)) (levelUnit n ^ j).val : Set ℂ)) ↔
      (i : ZMod (28 * 5 ^ n)) = (j : ZMod (28 * 5 ^ n)) := by
  rw [← classOf_eq_iff, ← orbitCoordinates_intCast, ← orbitCoordinates_intCast]
  exact (orbitCoordinates n).injective.eq_iff

/-- Every actual ideal-lattice class belongs to the norm-two orbit. -/
theorem normTwo_orbit_surjective (n : ℕ) :
    Function.Surjective (fun i : ℤ => classOf (5 ^ (n + 1)) (levelUnit n ^ i)) := by
  intro x
  obtain ⟨r, hr⟩ := (orbitCoordinates n).surjective x
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective r
  refine ⟨i, ?_⟩
  dsimp only
  rw [← orbitCoordinates_intCast, hi, hr]

/-- Positive unit multiplication advances the literal orbit exponent by one. -/
theorem orbit_step (n : ℕ) (i : ℤ) :
    multiplyIdeal (5 ^ (n + 1)) (levelUnit n)
      (classOf (5 ^ (n + 1)) (levelUnit n ^ i)) =
    classOf (5 ^ (n + 1)) (levelUnit n ^ (i + 1)) := by
  rw [multiplyIdeal_classOf, zpow_add, zpow_one, mul_comm]

/-- The two norm-two directions give distinct literal complex-lattice classes
at every vertex, independently of any finite graph calculation. -/
theorem normTwo_neighbors_distinct (n : ℕ)
    (U : (FractionalIdeal (order (5 ^ (n + 1)))⁰ K)ˣ) :
    classOf (5 ^ (n + 1)) (levelUnit n * U) ≠
      classOf (5 ^ (n + 1)) ((levelUnit n)⁻¹ * U) := by
  intro h
  have he := congrArg (arithmeticEquiv (5 ^ (n + 1))) h
  simp only [arithmeticEquiv_classOf, map_mul, map_inv, levelUnit_class] at he
  have hg : levelClass (n + 1) = (levelClass (n + 1))⁻¹ := mul_right_cancel he
  have hp : levelClass (n + 1) ^ 2 = 1 := by
    rw [pow_two]
    calc
      levelClass (n + 1) * levelClass (n + 1) =
          (levelClass (n + 1))⁻¹ * levelClass (n + 1) :=
        congrArg (fun c => c * levelClass (n + 1)) hg
      _ = 1 := inv_mul_cancel _
  have hd := orderOf_dvd_of_pow_eq_one hp
  change orderOf (twoClass (5 ^ (n + 1)) _) ∣ 2 at hd
  rw [twoClass_order] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hpos : 0 < 5 ^ n := by positivity
  omega

/-- Literal ideal multiplication identifies the source of the norm-two torus
map at exponent `i` with exponent `i+1`. -/
theorem stepIdeal_levelPower (n : ℕ) (i : ℤ) :
    K71Torus.stepIdeal (5 ^ (n + 1)) (levelUnit n ^ i).val =
      (levelUnit n ^ (i + 1)).val := by
  unfold K71Torus.stepIdeal
  rw [← levelUnit_val]
  change (levelUnit n * levelUnit n ^ i).val = (levelUnit n ^ (i + 1)).val
  rw [zpow_add, zpow_one, mul_comm]

/-- The actual quotient map from orbit exponent `i+1` to `i` has exactly two
points in every fiber. Its direction is fixed by inclusion of literal ideals. -/
theorem orbitStep_fiber_card (n : ℕ) (i : ℤ)
    (z : K71Torus.ofIdeal (5 ^ (n + 1)) (levelUnit n ^ i).val) :
    Nat.card ((K71Torus.normTwoStepMap (5 ^ (n + 1)) (levelUnit n ^ i).val) ⁻¹' {z}) = 2 :=
  K71Torus.normTwoStepMap_fiber_card _ _ z

/-- The proved five-primary arithmetic label of an actual complex-lattice
homothety class. -/
def fivePrimaryLabel (n : ℕ) :
    LatticeClasses (5 ^ (n + 1)) → Multiplicative (ZMod (5 ^ n)) :=
  fun x => K71Tower.fivePrimaryCoordinate n (arithmeticEquiv (5 ^ (n + 1)) x)

/-- A literal ideal power has its actual exponent as its five-primary label. -/
theorem fivePrimaryLabel_power (n : ℕ) (i : ℤ) :
    fivePrimaryLabel n (classOf (5 ^ (n + 1)) (levelUnit n ^ i)) =
      Multiplicative.ofAdd (i : ZMod (5 ^ n)) := by
  unfold fivePrimaryLabel
  rw [arithmeticEquiv_classOf, map_zpow, levelUnit_class,
    ← K71Tower.normTwoCoordinates_intCast]
  exact K71Tower.fivePrimaryCoordinate_intCast n i

/-- Literal multiplication by the chosen ideal increments the five-primary
coordinate with the proved positive orientation. -/
theorem fivePrimaryLabel_step (n : ℕ) (x : LatticeClasses (5 ^ (n + 1))) :
    fivePrimaryLabel n (multiplyIdeal (5 ^ (n + 1)) (levelUnit n) x) =
      Multiplicative.ofAdd 1 * fivePrimaryLabel n x := by
  unfold fivePrimaryLabel
  rw [arithmeticEquiv_multiplyIdeal, map_mul, levelUnit_class,
    K71Tower.fivePrimaryCoordinate_class]

theorem fivePrimaryLabel_surjective (n : ℕ) :
    Function.Surjective (fivePrimaryLabel n) :=
  (K71Tower.fivePrimaryCoordinate_surjective n).comp
    (arithmeticEquiv (5 ^ (n + 1))).surjective

/-- Each five-primary label groups exactly 28 actual lattice homothety
classes, including the five fibers needed at conductor 25. -/
theorem fivePrimaryLabel_fiber_card (n : ℕ) (r : Multiplicative (ZMod (5 ^ n))) :
    Nat.card (fivePrimaryLabel n ⁻¹' {r}) = 28 := by
  let e : (fivePrimaryLabel n ⁻¹' {r}) ≃
      (K71Tower.fivePrimaryCoordinate n ⁻¹' {r}) :=
    (arithmeticEquiv (5 ^ (n + 1))).subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr e, Nat.card_congr
    (MonoidHom.fiberEquivKerOfSurjective (K71Tower.fivePrimaryCoordinate_surjective n) r),
    K71Tower.fivePrimaryCoordinate_kernel_card]

theorem conductor25_latticeClasses_card : Nat.card (LatticeClasses 25) = 140 := by
  simpa using latticeClasses_card 1

end

end Exp7.K71IdealOrbit
