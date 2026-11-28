import Mathlib

/-!
# Invertible submodules in an actual split conductor square

For a subring `R` of `A`, suppose two residue maps `A → B` jointly surject
onto `B × B`, and `R` is exactly their equalizer. Invertible `R`-submodules
of `A` are precisely the preimages of lines `left = u * right`, for units
`u` of `B`. This gives an explicit multiplicative equivalence.

The proof uses the actual submodule multiplication. It has no class-number,
Picard-cardinality, local-freeness or finite-enumeration assumption.
-/

namespace Exp7.SplitSubmodules

variable {A B : Type*} [CommRing A] [CommRing B]

structure SplitData (R : Subring A) where
  left : A →+* B
  right : A →+* B
  diagonal : ∀ x : A, x ∈ R ↔ left x = right x
  surjective : Function.Surjective (fun x : A => (left x, right x))

namespace SplitData

variable {R : Subring A} (D : SplitData (B := B) R)

local instance : Algebra R A := R.subtype.toAlgebra

private theorem mem_one_iff (x : A) :
    x ∈ (1 : Submodule R A) ↔ x ∈ R := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem scalar_surjective : Function.Surjective (D.right.comp R.subtype) := by
  intro b
  obtain ⟨a, ha⟩ := D.surjective (b, b)
  have hp : D.left a = b := congrArg Prod.fst ha
  have hq : D.right a = b := congrArg Prod.snd ha
  exact ⟨⟨a, (D.diagonal a).mpr (hp.trans hq.symm)⟩, hq⟩

private theorem residue_one_eq_top [Algebra R B]
    (hs : Function.Surjective (algebraMap R B)) : (1 : Submodule R B) = ⊤ := by
  apply top_unique
  intro b _
  exact Submodule.mem_one.mpr (hs b)

private theorem unit_eq_top [Algebra R B] (hs : Function.Surjective (algebraMap R B))
    (J : (Submodule R B)ˣ) :
    (J : Submodule R B) = ⊤ := by
  have hn : ((J⁻¹ : (Submodule R B)ˣ) : Submodule R B) ≤ 1 := by
    rw [residue_one_eq_top hs]
    exact le_top
  have hle : (1 : Submodule R B) ≤ J := by
    calc
      1 = (J : Submodule R B) * ((J⁻¹ : (Submodule R B)ˣ) : Submodule R B) := by simp
      _ ≤ (J : Submodule R B) * 1 := mul_le_mul_right hn _
      _ = J := mul_one _
  rw [residue_one_eq_top hs] at hle
  exact top_unique hle

/-- Either residue projection of an invertible submodule is all of the residue ring. -/
theorem projection_surjective [Algebra R B] (hs : Function.Surjective (algebraMap R B))
    (I : (Submodule R A)ˣ) (phi : A →ₐ[R] B) (b : B) :
    ∃ a ∈ (I : Submodule R A), phi a = b := by
  have he := unit_eq_top hs (Units.map (Submodule.mapHom phi).toMonoidHom I)
  have hb : b ∈ Submodule.map phi.toLinearMap (I : Submodule R A) := by
    rw [show Submodule.map phi.toLinearMap (I : Submodule R A) = ⊤ from he]
    trivial
  exact Submodule.mem_map.mp hb

/-- Every invertible submodule contains the common kernel of the two residue maps. -/
theorem common_kernel_mem (I : (Submodule R A)ˣ) (x : A)
    (hp : D.left x = 0) (hq : D.right x = 0) : x ∈ (I : Submodule R A) := by
  have hspan : Submodule.span R {x} * ((I⁻¹ : (Submodule R A)ˣ) : Submodule R A) ≤ 1 := by
    rw [Submodule.mul_le]
    intro a ha b hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [mem_one_iff]
    apply (D.diagonal _).mpr
    simp [Algebra.smul_def, hp, hq]
  have hmul := mul_le_mul_left hspan (I : Submodule R A)
  have hle : Submodule.span R {x} ≤ (I : Submodule R A) := by
    simpa [mul_assoc] using hmul
  exact hle (Submodule.mem_span_singleton_self x)

/-- The preimage of a unit-slope residue line is an actual submodule of `A`. -/
def line (u : Bˣ) : Submodule R A where
  carrier := {a | D.left a = (u : B) * D.right a}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change D.left x = (u : B) * D.right x at hx
    change D.left y = (u : B) * D.right y at hy
    change D.left (x + y) = (u : B) * D.right (x + y)
    simp [map_add, hx, hy, mul_add]
  smul_mem' r a ha := by
    have hr := (D.diagonal (r : A)).mp r.property
    change D.left a = (u : B) * D.right a at ha
    change D.left (r • a) = (u : B) * D.right (r • a)
    simp only [Algebra.smul_def, map_mul, ha]
    change D.left (r : A) * ((u : B) * D.right a) =
      (u : B) * (D.right (r : A) * D.right a)
    rw [hr]
    ring

@[simp] theorem mem_line (u : Bˣ) (a : A) :
    a ∈ D.line u ↔ D.left a = (u : B) * D.right a := Iff.rfl

theorem common_kernel_mem_line (u : Bˣ) (a : A)
    (hp : D.left a = 0) (hq : D.right a = 0) : a ∈ D.line u := by
  simp [mem_line, hp, hq]

theorem line_one : D.line 1 = 1 := by
  ext a
  rw [mem_line, mem_one_iff, D.diagonal]
  simp

theorem line_injective : Function.Injective D.line := by
  intro u v h
  obtain ⟨a, ha⟩ := D.surjective ((u : B), 1)
  have hp : D.left a = u := congrArg Prod.fst ha
  have hq : D.right a = 1 := congrArg Prod.snd ha
  have ham : a ∈ D.line u := by simp [hp, hq]
  rw [h, mem_line, hp, hq, mul_one] at ham
  exact Units.ext ham

private theorem kernel_mem_product (u v : Bˣ) (x : A)
    (hp : D.left x = 0) (hq : D.right x = 0) : x ∈ D.line u * D.line v := by
  obtain ⟨a, ha⟩ := D.surjective ((u : B), 1)
  obtain ⟨b, hb⟩ := D.surjective (((u⁻¹ : Bˣ) : B), 1)
  have hap : D.left a = u := congrArg Prod.fst ha
  have haq : D.right a = 1 := congrArg Prod.snd ha
  have hbp : D.left b = ↑(u⁻¹) := congrArg Prod.fst hb
  have hbq : D.right b = 1 := congrArg Prod.snd hb
  have ham : a ∈ D.line u := by simp [hap, haq]
  have hbx : b * x ∈ D.line v :=
    D.common_kernel_mem_line v _ (by simp [hp]) (by simp [hq])
  have hc : 1 - a * b ∈ D.line u :=
    D.common_kernel_mem_line u _ (by simp [hap, hbp]) (by simp [haq, hbq])
  have hxm : x ∈ D.line v := D.common_kernel_mem_line v x hp hq
  have hs := Submodule.add_mem (D.line u * D.line v)
    (Submodule.mul_mem_mul ham hbx) (Submodule.mul_mem_mul hc hxm)
  convert hs using 1; ring

/-- Multiplication of the actual submodules multiplies their residue slopes. -/
theorem line_mul (u v : Bˣ) : D.line u * D.line v = D.line (u * v) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro a ha b hb
    change D.left a = (u : B) * D.right a at ha
    change D.left b = (v : B) * D.right b at hb
    simp only [mem_line, map_mul, Units.val_mul, ha, hb]
    ring
  · intro x hx
    obtain ⟨a, ha⟩ := D.surjective ((u : B), 1)
    obtain ⟨b, hb⟩ := D.surjective ((v : B) * D.right x, D.right x)
    have hap : D.left a = u := congrArg Prod.fst ha
    have haq : D.right a = 1 := congrArg Prod.snd ha
    have hbp : D.left b = (v : B) * D.right x := congrArg Prod.fst hb
    have hbq : D.right b = D.right x := congrArg Prod.snd hb
    have ham : a ∈ D.line u := by simp [hap, haq]
    have hbm : b ∈ D.line v := by simp [hbp, hbq]
    have hxp : D.left (x - a * b) = 0 := by
      change D.left x = ((u * v : Bˣ) : B) * D.right x at hx
      simp [map_sub, hap, hbp, hx, mul_assoc]
    have hxq : D.right (x - a * b) = 0 := by simp [haq, hbq]
    have hs := Submodule.add_mem (D.line u * D.line v)
      (D.kernel_mem_product u v _ hxp hxq) (Submodule.mul_mem_mul ham hbm)
    simpa using hs

/-- Each residue unit gives an explicitly invertible submodule. -/
def lineUnit (u : Bˣ) : (Submodule R A)ˣ where
  val := D.line u
  inv := D.line u⁻¹
  val_inv := by rw [D.line_mul, mul_inv_cancel, D.line_one]
  inv_val := by rw [D.line_mul, inv_mul_cancel, D.line_one]

def lineHom : Bˣ →* (Submodule R A)ˣ where
  toFun := D.lineUnit
  map_one' := Units.ext D.line_one
  map_mul' u v := Units.ext (D.line_mul u v).symm

private theorem product_diagonal (I : (Submodule R A)ˣ) {a b : A}
    (ha : a ∈ (I : Submodule R A))
    (hb : b ∈ ((I⁻¹ : (Submodule R A)ˣ) : Submodule R A)) :
    D.left (a * b) = D.right (a * b) := by
  have h : a * b ∈ (1 : Submodule R A) := by
    simpa using Submodule.mul_mem_mul ha hb
  exact (D.diagonal _).mp ((mem_one_iff _).mp h)

/-- Every invertible submodule is exactly one of the residue-unit lines. -/
theorem exists_line (I : (Submodule R A)ˣ) :
    ∃ u : Bˣ, (I : Submodule R A) = D.line u := by
  let : Algebra R B := (D.right.comp R.subtype).toAlgebra
  let q : A →ₐ[R] B := { D.right with commutes' := fun _ => rfl }
  let p : A →ₐ[R] B :=
    { D.left with commutes' := fun r => (D.diagonal r).mp r.property }
  have hs : Function.Surjective (algebraMap R B) := D.scalar_surjective
  obtain ⟨a, haI, haq⟩ := projection_surjective hs I q 1
  obtain ⟨b, hbI, hbp⟩ := projection_surjective hs I⁻¹ p 1
  change D.right a = 1 at haq
  change D.left b = 1 at hbp
  have hab : D.left a = D.right b := by
    have h := D.product_diagonal I haI hbI
    simpa [map_mul, haq, hbp] using h
  have hrel : ∀ x ∈ (I : Submodule R A), D.left x = D.left a * D.right x := by
    intro x hx
    have h := D.product_diagonal I hx hbI
    simpa [map_mul, hbp, ← hab, mul_comm] using h
  obtain ⟨c, hcI, hcp⟩ := projection_surjective hs I p 1
  change D.left c = 1 at hcp
  have hinv : D.left a * D.right c = 1 := by rw [← hrel c hcI, hcp]
  let u : Bˣ := ⟨D.left a, D.right c, hinv, by simpa [mul_comm] using hinv⟩
  refine ⟨u, le_antisymm (fun x hx => hrel x hx) ?_⟩
  intro x hx
  obtain ⟨y, hyI, hyq⟩ := projection_surjective hs I q (D.right x)
  change D.right y = D.right x at hyq
  change D.left x = D.left a * D.right x at hx
  have hp : D.left (x - y) = 0 := by simp [hx, hrel y hyI, hyq]
  have hq : D.right (x - y) = 0 := by simp [hyq]
  have hm := (I : Submodule R A).add_mem (D.common_kernel_mem I _ hp hq) hyI
  simpa using hm

/-- The explicit unit-slope classification for a split conductor square. -/
noncomputable def unitsEquiv : Bˣ ≃* (Submodule R A)ˣ :=
  MulEquiv.ofBijective D.lineHom ⟨
    fun u v h => D.line_injective (congrArg Units.val h),
    fun I => by
      obtain ⟨u, hu⟩ := D.exists_line I
      exact ⟨u, Units.ext hu.symm⟩⟩

@[simp] theorem unitsEquiv_val (u : Bˣ) :
    ((D.unitsEquiv u : (Submodule R A)ˣ) : Submodule R A) = D.line u := rfl

end SplitData
end Exp7.SplitSubmodules
