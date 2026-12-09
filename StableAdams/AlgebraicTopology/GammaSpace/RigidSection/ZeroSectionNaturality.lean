module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Transport
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category

@[expose] public section

/-!
# Zero sections are natural in arbitrary morphisms of rigid sections

For `h : RigSHom X Y` (with `X : RigS G`, `Y : RigS G'`):

* `RigSHom.proj_square`: `h.base.fiberMap n I ≫ Y.proj n I S = X.proj n I S ≫ h.φ n I S`. It is derived from full
  support (`emb_full_proj`, cancelling the full-support embedding) and `h.φ_natural` on `fullRS → S`. No
  preservation-of-projections hypothesis is added;
* **`zeroNat h : X.zeroGamma ⟶ Y.zeroGamma`**, with underlying map `h.base.f`. Membership comes from `h.φ` at
  `zeroRS` and `h.φ_emb`;
* `zeroNat_incl : zeroNat h ≫ Y.zeroIncl = X.zeroIncl ≫ h.base.f` and
  `zeroNat_proj : h.base.f ≫ Y.zeroProj = X.zeroProj ≫ zeroNat h`;
* `zeroNat_id`, `zeroNat_comp`; `zeroNatGraded`, a graded map of zero-section Γ-spaces.
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

open GammaHom

namespace RigS

variable {G : GradedGamma.{u}} (X : RigS G)

/-- The full-support embedding followed by the projection is the rigid retraction. -/
theorem emb_full_proj (n : ℕ) (I : Vec n) (S : RS n) :
    X.emb n I (fullRS n) ≫ X.proj n I S = (X.sec n I).map (retr (le_fullRS n S)) := by
  rw [proj, ← Category.assoc,
    show X.emb n I (fullRS n) ≫ (X.fullIso n I).inv = 𝟙 _ from (X.fullIso n I).hom_inv_id, Category.id_comp]

end RigS

namespace RigSHom

variable {G G' G'' : GradedGamma.{u}} {X : RigS G} {Y : RigS G'} {Z : RigS G''}

/-- **Morphisms commute with the split projections** (from full support and `φ_natural`). -/
theorem proj_square (h : RigSHom X Y) (n : ℕ) (I : Vec n) (S : RS n) :
    h.base.fiberMap n I ≫ Y.proj n I S = X.proj n I S ≫ h.φ n I S := by
  rw [← cancel_epi (X.emb n I (fullRS n)), ← Category.assoc, ← h.φ_emb, Category.assoc, Y.emb_full_proj,
    ← Category.assoc, X.emb_full_proj, h.φ_natural]

theorem mem_zero (h : RigSHom X Y) (n : ℕ) (K : SimplexCategoryᵒᵖ) {x : (G.E.obj.obj (FinPt.of n)).obj K}
    (hx : X.inZero n K x) : Y.inZero n K (ap h.base.f n K x) := by
  obtain ⟨I, z, rfl⟩ := hx
  exact ⟨I, (h.φ n I (zeroRS n)).app K z, congrArg Subtype.val (RigS.appEq (h.φ_emb n I (zeroRS n)) K z)⟩

/-- **The induced map of zero sections**, with underlying map `h.base.f`. -/
def zeroNat (h : RigSHom X Y) : X.zeroGamma ⟶ Y.zeroGamma where
  hom :=
    { app W :=
        { app K := ⟨fun x => ⟨ap h.base.f W.n K x.1, h.mem_zero W.n K x.2⟩,
            Subtype.ext (ap_point h.base.f W.n K)⟩
          naturality K L θ := Pointed.Hom.ext (funext fun x => Subtype.ext (ap_map h.base.f W.n θ x.1)) }
      naturality W V d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
        Subtype.ext (ap_act h.base.f d K x.1))) }

theorem zeroNat_val (h : RigSHom X Y) (W : FinPt) (K : SimplexCategoryᵒᵖ) (x : (X.zeroObj W).obj K) :
    ((((zeroNat h).hom.app W).app K).toFun x).1 = ((h.base.f.hom.app W).app K).toFun x.1 := rfl

/-- **The inclusion square.** -/
theorem zeroNat_incl (h : RigSHom X Y) : zeroNat h ≫ Y.zeroIncl = X.zeroIncl ≫ h.base.f := rfl

theorem zeroProjVal_square (h : RigSHom X Y) (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    Y.zeroProjVal n K (ap h.base.f n K x) = ap h.base.f n K (X.zeroProjVal n K x) := by
  let e : (G.fiber n (G.grade n K x)).obj K := ⟨x, rfl⟩
  have h1 := Y.zeroProjVal_fiber n (G.grade n K x) K ((h.base.fiberMap n _).app K e)
  have h2 := X.zeroProjVal_fiber n (G.grade n K x) K e
  refine h1.trans (((congrArg (fun w => ((Y.emb n _ (zeroRS n)).app K w).1)
    (RigS.appEq (h.proj_square n _ (zeroRS n)) K e)).trans
      (congrArg Subtype.val (RigS.appEq (h.φ_emb n _ (zeroRS n)) K _))).trans ?_)
  exact congrArg (ap h.base.f n K) h2.symm

/-- **The projection square.** -/
theorem zeroNat_proj (h : RigSHom X Y) : h.base.f ≫ Y.zeroProj = X.zeroProj ≫ zeroNat h := by
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun W => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
    Subtype.ext (zeroProjVal_square h W.n K x))))

theorem zeroNat_id : zeroNat (RigSHom.id X) = 𝟙 X.zeroGamma := rfl

theorem zeroNat_comp (h : RigSHom X Y) (k : RigSHom Y Z) : zeroNat (h.comp k) = zeroNat h ≫ zeroNat k := rfl

/-- The zero-section map as a graded map. -/
def zeroNatGraded (h : RigSHom X Y) : GradedHom X.zeroGraded Y.zeroGraded :=
  ⟨zeroNat h, fun n K x => h.base.grade_f n K x.1⟩

theorem zeroNatGraded_f (h : RigSHom X Y) : (zeroNatGraded h).f = zeroNat h := rfl

end RigSHom

open RigSHom

variable {G G' : GradedGamma.{u}} {X : RigS G} {Y : RigS G'}

variable {EX EY ZX ZY : GammaSpace.{u}} (eX : G.E ≅ EX) (eY : G'.E ≅ EY) (eZX : X.zeroGamma ≅ ZX)
  (eZY : Y.zeroGamma ≅ ZY) (h : RigSHom X Y)

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
