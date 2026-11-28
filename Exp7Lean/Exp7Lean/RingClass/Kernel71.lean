import Exp7Lean.RingClass.RingClass71

/-!
# Exactness for the actual ring-class extension

The proved naturality square transfers the relative Picard kernel to the
kernel of the actual fractional-ideal class-group extension. The boundary
map starts with the local residue-unit group and ends in the actual class
group of the conductor order. Its injectivity and exact image are proved.
-/

namespace Exp7.K71Kernel

open K71Order K71ClassMap

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- The actual class-group extension kernel and relative Picard kernel agree
under the proved class-group/Picard naturality square. -/
def kernelPicEquiv (f : ℕ) (hf : f ≠ 0) :
    (extend f).ker ≃* CommRing.relPic (order f) (OK 71) where
  toFun c := ⟨ClassGroup.equivPic (order f) c.val, by
    change CommRing.Pic.mapAlgebra (order f) (OK 71)
      (ClassGroup.equivPic (order f) c.val) = 1
    have hc : extend f c.val = 1 := c.property
    rw [← equivPic_extend f hf, hc, map_one]⟩
  invFun c := ⟨(ClassGroup.equivPic (order f)).symm c.val, by
    change extend f ((ClassGroup.equivPic (order f)).symm c.val) = 1
    apply (ClassGroup.equivPic (OK 71)).injective
    rw [equivPic_extend f hf, MulEquiv.apply_symm_apply, map_one]
    exact c.property⟩
  left_inv c := Subtype.ext ((ClassGroup.equivPic (order f)).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((ClassGroup.equivPic (order f)).apply_symm_apply c.val)
  map_mul' c d := Subtype.ext ((ClassGroup.equivPic (order f)).map_mul c.val d.val)

/-- Unit-ratio coordinates on the kernel of the actual class-group extension. -/
def kernelCoordinates (n : ℕ) :
    (ZMod (5 ^ n))ˣ ≃* (extend (5 ^ n)).ker :=
  (K71RingClass.kernelCoordinates n).trans
    (kernelPicEquiv (5 ^ n) (pow_ne_zero n (by norm_num))).symm

/-- The conductor boundary into the actual nonmaximal-order class group. -/
def boundary (n : ℕ) :
    (ZMod (5 ^ n))ˣ →* ClassGroup (order (5 ^ n)) :=
  (extend (5 ^ n)).ker.subtype.comp (kernelCoordinates n).toMonoidHom

/-- Its Picard image is the actual invertible residue line, with the chosen
splitting-map orientation preserved. -/
@[simp] theorem equivPic_boundary (n : ℕ) (u : (ZMod (5 ^ n))ˣ) :
    ClassGroup.equivPic (order (5 ^ n)) (boundary n u) =
      (K71RingClass.kernelCoordinates n u : CommRing.Pic (order (5 ^ n))) := by
  change ClassGroup.equivPic (order (5 ^ n))
    ((ClassGroup.equivPic (order (5 ^ n))).symm
      (K71RingClass.kernelCoordinates n u : CommRing.Pic (order (5 ^ n)))) = _
  exact (ClassGroup.equivPic (order (5 ^ n))).apply_symm_apply _

theorem boundary_injective (n : ℕ) : Function.Injective (boundary n) :=
  Subtype.val_injective.comp (kernelCoordinates n).injective

@[simp] theorem extend_boundary (n : ℕ) (u : (ZMod (5 ^ n))ˣ) :
    extend (5 ^ n) (boundary n u) = 1 :=
  (kernelCoordinates n u).property

/-- The boundary image is precisely the kernel of the actual extension map. -/
theorem boundary_range (n : ℕ) : (boundary n).range = (extend (5 ^ n)).ker := by
  apply le_antisymm
  · rintro c ⟨u, rfl⟩
    exact (kernelCoordinates n u).property
  · intro c hc
    obtain ⟨u, hu⟩ := (kernelCoordinates n).surjective ⟨c, hc⟩
    exact ⟨u, congrArg Subtype.val hu⟩

/-- Exactness at the actual ring-class group. -/
theorem boundary_extend_exact (n : ℕ) :
    Function.MulExact (boundary n) (extend (5 ^ n)) :=
  MonoidHom.mulExact_iff.mpr (boundary_range n).symm

/-- An actual class becomes principal in the maximal order exactly when it
arises from the residue-unit boundary. -/
theorem extend_eq_one_iff (n : ℕ) (c : ClassGroup (order (5 ^ n))) :
    extend (5 ^ n) c = 1 ↔ ∃ u : (ZMod (5 ^ n))ˣ, boundary n u = c := by
  change c ∈ (extend (5 ^ n)).ker ↔ c ∈ (boundary n).range
  rw [boundary_range]

/-- The actual extension kernel has Euler-totient cardinality at every level. -/
theorem kernel_card_totient (n : ℕ) :
    Nat.card (extend (5 ^ n)).ker = Nat.totient (5 ^ n) := by
  rw [← Nat.card_congr (kernelCoordinates n).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- At conductor `5^(n+1)`, the actual extension kernel has `4*5^n` classes. -/
theorem kernel_card (n : ℕ) :
    Nat.card (extend (5 ^ (n + 1))).ker = 4 * 5 ^ n := by
  rw [← Nat.card_congr (kernelCoordinates (n + 1)).toEquiv, K71Five.units_card]

/-- The complete short exact sequence uses the actual order inclusion and
the actual conductor boundary; its assertions include both end maps. -/
theorem short_exact (n : ℕ) :
    Function.Injective (boundary n) ∧
    Function.MulExact (boundary n) (extend (5 ^ n)) ∧
    Function.Surjective (extend (5 ^ n)) :=
  ⟨boundary_injective n, boundary_extend_exact n, extend_five_power_surjective n⟩

end

end Exp7.K71Kernel
