module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Category

@[expose] public section

/-!
# The zero-section functor on `RigC`

`zF : RigC ⥤ RigC` sends `(𝐧, I, S)` to `(𝐧, I, {0})` and `f` to `i₀ ≫ f ≫ r₀`; `rNat : 𝟭 ⟶ zF`
(the rigid retractions) and `iNat : zF ⟶ 𝟭` (the rigid inclusions) are natural, with `i₀ ≫ r₀ = 1`
(`i0_r0`). The key fact is that the zero-section idempotent `ε = r₀ ≫ i₀` commutes with every
morphism of `RigC` (`eps_natural`), checked on the generators: rigid maps (`eps_rig`) and lifts
(`eps_lift`, using `d_I{0} = {0}`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

/-- The zero object `(𝐧, I, {0})` of `a = (𝐧, I, S)`. -/
abbrev zObj (a : RigC.{u}) : RigC.{u} := RigC.mk ⟨a.as.n, a.as.I, zeroRS a.as.n⟩

/-- The rigid retraction `a → (𝐧, I, {0})`. -/
abbrev r0 (a : RigC.{u}) : a ⟶ zObj a := rigC a.as.I (retr (zeroRS_le a.as.n a.as.S))

/-- The rigid inclusion `(𝐧, I, {0}) → a`. -/
abbrev i0 (a : RigC.{u}) : zObj a ⟶ a := rigC a.as.I (incl (zeroRS_le a.as.n a.as.S))

/-- The zero-section idempotent of `a`. -/
abbrev eps (a : RigC.{u}) : a ⟶ a := r0 a ≫ i0 a

theorem i0_r0 (a : RigC.{u}) : i0 a ≫ r0 a = 𝟙 _ := by
  rcases a with ⟨⟨n, I, S⟩⟩
  change rigC I _ ≫ rigC I _ = _
  rw [rig_comp, RigS.incl_retr_self, rig_id]

theorem eps_r0 (a : RigC.{u}) : eps a ≫ r0 a = r0 a := by
  rw [Category.assoc, i0_r0, Category.comp_id]

theorem eps_rig {n : ℕ} (I : Vec n) {U T : RS n} (g : U ⟶ T) :
    eps (RigC.mk ⟨n, I, U⟩) ≫ rigC I g = rigC I g ≫ eps (RigC.mk ⟨n, I, T⟩) := by
  change (rigC I _ ≫ rigC I _) ≫ rigC I g = rigC I g ≫ rigC I _ ≫ rigC I _
  rw [rig_comp, rig_comp, rig_comp, rig_comp]
  congr 1
  refine RigidSubset.hom_ext ?_
  simp only [RigidSubset.comp_supp]
  change ((zeroRS n).carrier ∩ (zeroRS n).carrier) ∩ g.supp = g.supp ∩ ((zeroRS n).carrier ∩ (zeroRS n).carrier)
  rw [Finset.inter_comm]

theorem eps_lift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    eps (RigC.mk ⟨m, I, U⟩) ≫ liftC d I U = liftC d I U ≫ eps (RigC.mk ⟨n, MonoidGamma.push d I, imageRS d I U⟩) := by
  change (rigC I _ ≫ rigC I _) ≫ liftC d I U = liftC d I U ≫ rigC _ _ ≫ rigC _ _
  rw [Category.assoc, rig_raise, ← Category.assoc, rig_lower, Category.assoc, rig_comp, rig_comp]
  congr 2
  refine RigidSubset.hom_ext ?_
  simp only [RigidSubset.comp_supp]
  change (imageRS d I (zeroRS m)).carrier ∩ (imageRS d I (zeroRS m)).carrier =
    (zeroRS n).carrier ∩ (zeroRS n).carrier
  rw [imageRS_zero]

/-- **The zero-section idempotent commutes with every morphism of `RigC.{u}`.** -/
theorem eps_natural {a b : RigC.{u}} (f : a ⟶ b) : eps a ≫ f = f ≫ eps b := by
  induction f using CategoryTheory.Quotient.induction with
  | h p =>
    refine Paths.induction (V := RObj.{u}) (fun {X Y} p => eps (RigC.mk X) ≫ (CategoryTheory.Quotient.functor rRel.{u}).map p =
      (CategoryTheory.Quotient.functor rRel.{u}).map p ≫ eps (RigC.mk Y)) (fun {v} => ?_) (fun {u v w} p q ih => ?_) p
    · erw [CategoryTheory.Functor.map_id, Category.comp_id]
    · have hq : eps (RigC.mk v) ≫ (CategoryTheory.Quotient.functor rRel.{u}).map ((Paths.of RObj.{u}).map q) =
          (CategoryTheory.Quotient.functor rRel.{u}).map ((Paths.of RObj.{u}).map q) ≫ eps (RigC.mk w) := by
        rcases (show RGen v w from q) with ⟨I, g⟩ | ⟨d, I, U⟩
        · exact eps_rig I g
        · exact eps_lift d I U
      erw [CategoryTheory.Functor.map_comp, ← Category.assoc, ih, Category.assoc, hq, Category.assoc]
      rfl

theorem eps_comp_r0 {b c : RigC.{u}} (g : b ⟶ c) : eps b ≫ g ≫ r0 c = g ≫ r0 c := by
  rw [← Category.assoc, eps_natural, Category.assoc, eps_r0]

/-- **The zero-section functor** `(𝐧, I, S) ↦ (𝐧, I, {0})`, `f ↦ i₀ ≫ f ≫ r₀`. -/
def zF : RigC.{u} ⥤ RigC.{u} where
  obj := zObj
  map {a b} f := i0 a ≫ f ≫ r0 b
  map_id a := by rw [Category.id_comp, i0_r0]
  map_comp {a b c} f g := by
    simp only [Category.assoc]
    rw [← Category.assoc (r0 b) (i0 b), eps_comp_r0]

/-- The retraction onto the zero object, as a natural transformation `𝟭 ⟶ zF`. -/
def rNat : 𝟭 RigC.{u} ⟶ zF where
  app := r0
  naturality {a b} f := by
    change f ≫ r0 b = r0 a ≫ i0 a ≫ f ≫ r0 b
    rw [← Category.assoc (r0 a)]
    exact (eps_comp_r0 f).symm

theorem i0_eps (a : RigC.{u}) : i0 a ≫ eps a = i0 a := by
  rw [← Category.assoc, i0_r0, Category.id_comp]

/-- The inclusion of the zero object, as a natural transformation `zF ⟶ 𝟭`. -/
def iNat : zF ⟶ 𝟭 RigC.{u} where
  app := i0
  naturality {a b} f := by
    change (i0 a ≫ f ≫ r0 b) ≫ i0 b = i0 a ≫ f
    rw [Category.assoc, Category.assoc, ← eps, ← eps_natural, ← Category.assoc, i0_eps]

end StableAdams.ArithmeticFractureSquare.RigidReedyU
