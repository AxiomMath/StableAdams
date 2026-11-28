module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.WeakInvariance
import StableAdams.AlgebraicTopology.GammaSpace.Rectification.Augmentation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison `diag B(D, D, X) → R Ψ X`

The right arrow of the rectification zigzag:

* `thetaAlg Y : D Y ⟶ R T L Y`: the maps `θ` are maps of `D`-algebras (into the power diagram of
  the free `T`-algebra), `thetaMod`: they form a map of right `D`-modules `D ⟶ R ∘ (T L)` (the
  monad-morphism and right-action equations), hence commute with faces and degeneracies;
* `diagPowIso`: finite powers commute exactly with the diagonal, as `D`-algebras;
* `chi : Bdiag ⟶ Psi ⋙ powerDiagram`, natural in `X`;
* `chi_weak`: for special `X` every `D^q X` is special (effective-map filtration theorem), so
  every row map `θ = D δ ≫ (D R ≅ R T)` is weak; rowwise weak invariance and the diagonal theorem.

Universe-general: the label universe is an arbitrary `u`.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect

open StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.PW StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.DiagAlg StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Filt

/-! ### `θ` as a map of algebras and of modules -/

lemma theta_eps (Z : PtSSet.{u}) : thetaApp (R.obj Z) ≫ R.map (Tfun.map (eps Z)) = lam Z := by
  rw [thetaApp, Category.assoc, ← lam_nat, ← Category.assoc, ← Dfun.map_comp, tri_right,
    CategoryTheory.Functor.map_id, Category.id_comp]

lemma theta_alg (Y : RedPi) :
    Dfun.map (thetaApp Y) ≫ lam (Tfun.obj (L.obj Y)) ≫ R.map (muT (L.obj Y)) =
      muD Y ≫ thetaApp Y := by
  rw [theta_mu, ← theta_eps (Tfun.obj (L.obj Y))]
  simp only [Category.assoc]

/-- `θ_Y : D Y ⟶ R T L Y` as a map of `D`-algebras. -/
def thetaAlg (Y : RedPi) :
    (freeMod Dmonad).F.obj Y ⟶ (TLmod.comp powerDiagram).F.obj Y where
  f := thetaApp Y
  h := theta_alg Y

lemma theta_rightAct (Y : RedPi) :
    muD Y ≫ thetaApp Y = thetaApp (Dfun.obj Y) ≫ R.map (rightAct.app Y) := by
  change _ = thetaApp (Dfun.obj Y) ≫
    R.map (Tfun.map (L.map (thetaApp Y) ≫ eps (Tfun.obj (L.obj Y))) ≫ muT (L.obj Y))
  rw [theta_mu, R.map_comp, Tfun.map_comp, R.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (thetaApp (Dfun.obj Y)), ← thetaApp_naturality]
  simp only [Category.assoc]

/-- **`θ` is a map of right `D`-modules `D ⟶ R (T L)`.** -/
def thetaMod : RHom (freeMod Dmonad) (TLmod.comp powerDiagram) where
  app := thetaAlg
  nat f := Monad.Algebra.Hom.ext (thetaApp_naturality f)
  comm Y := Monad.Algebra.Hom.ext (theta_rightAct Y)

/-! ### Powers commute with the diagonal -/

/-- **`diag (R ∘ V) ≅ R (diag V)`**, as `D`-algebras (identity components). -/
def diagPowIso (V : SimplicialObject Tmonad.{u}.Algebra) :
    diagAlgD.obj ((toPW SimplexCategoryᵒᵖ Dmonad).obj (V ⋙ powerDiagram)) ≅
      powerDiagram.obj (diagAlgT.obj ((toPW SimplexCategoryᵒᵖ Tmonad).obj V)) :=
  Monad.Algebra.isoMk
    (redProp.isoMk (NatIso.ofComponents
      (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        Pointed.Hom.ext <| funext fun _ => funext fun _ => rfl)
      fun _ => NatTrans.ext <| funext fun _ => Pointed.Hom.ext rfl))
    (ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ =>
      Pointed.Hom.ext <| funext <| DSet.ind fun _ _ _ => rfl)

lemma diagPowIso_nat {V V' : SimplicialObject Tmonad.{u}.Algebra} (g : V ⟶ V') :
    diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (Functor.whiskerRight g powerDiagram)) ≫
      (diagPowIso V').hom =
      (diagPowIso V).hom ≫ powerDiagram.map (diagAlgT.map ((toPW SimplexCategoryᵒᵖ Tmonad).map g)) :=
  Monad.Algebra.Hom.ext <| ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    NatTrans.ext <| funext fun _ => Pointed.Hom.ext rfl

/-! ### The comparison -/

/-- The rowwise comparison `B(D, D, X) ⟶ R B(TL, D, X)`. -/
def chiRow (X : Dmonad.{u}.Algebra) : BDD X ⟶ BTL X ⋙ powerDiagram :=
  barMapR X thetaMod ≫ (barCompIso X TLmod powerDiagram).hom

/-- **`χ : diag B(D, D, X) → R Ψ X`**, a map of `D`-algebras. -/
def chiApp (X : Dmonad.{u}.Algebra) : Bdiag.obj X ⟶ powerDiagram.obj (Psi.obj X) :=
  diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (chiRow X)) ≫ (diagPowIso (BTL X)).hom

lemma chiRow_nat {X Y : Dmonad.{u}.Algebra} (f : X ⟶ Y) :
    barMapX (freeMod Dmonad) f ≫ chiRow Y =
      chiRow X ≫ Functor.whiskerRight (barMapX TLmod f) powerDiagram := by
  ext n : 2
  change Dmonad.map (pwm Dmonad _ f.f) ≫ thetaApp _ ≫ 𝟙 _ =
    (thetaApp _ ≫ 𝟙 _) ≫ R.map (Tfun.map (L.map (pwm Dmonad _ f.f)))
  simp only [Category.comp_id]
  exact thetaApp_naturality _

/-- **`χ`, natural in `X`.** -/
def chi : Bdiag ⟶ Psi ⋙ powerDiagram where
  app X := chiApp X
  naturality X Y f := by
    change diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (barMapX (freeMod Dmonad) f)) ≫
        diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (chiRow Y)) ≫ (diagPowIso (BTL Y)).hom =
      (diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (chiRow X)) ≫
        (diagPowIso (BTL X)).hom) ≫
        powerDiagram.map (diagAlgT.map ((toPW SimplexCategoryᵒᵖ Tmonad).map (barMapX TLmod f)))
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, chiRow_nat, Functor.map_comp,
      Functor.map_comp, Category.assoc, diagPowIso_nat, Category.assoc]

lemma chi_app (X : Dmonad.{u}.Algebra) : chi.app X = chiApp X := rfl

/-! ### Weakness -/

lemma DiagWeak.comp {X Y Z : RedPi} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : DiagWeak f) (hg : DiagWeak g) :
    DiagWeak (f ≫ g) := fun n => by
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.hom.app n ≫ g.hom.app n))
  rw [Functor.map_comp]
  exact (hf n).comp (hg n)

lemma DiagWeak.of_iso {X Y : RedPi} (f : X ≅ Y) : DiagWeak f.hom := fun n => by
  have : IsIso (PtSSet.toSSet.map (f.hom.hom.app n)) :=
    (PtSSet.toSSet.mapIso ((redProp.ι ⋙ (evaluation _ _).obj n).mapIso f)).isIso_hom
  exact SSetW.isWeakEquivalence_of_isIso _

/-- **`θ_Y` is weak for special `Y`.** -/
theorem theta_weak (Y : RedPi) (hY : IsSpecialPi Y) : DiagWeak (thetaApp Y) :=
  DiagWeak.comp (D_weak _ hY) (DiagWeak.of_iso (DRiso.app (L.obj Y)))

/-- `D^q X` is special for special `X`. -/
theorem pw_special (X : RedPi) (hX : IsSpecialPi X) (q : ℕ) : IsSpecialPi (pw Dmonad q X) := by
  induction q with
  | zero => exact hX
  | succ q ih => exact D_isSpecial _ ih

/-- **Rowwise weak invariance of the diagonal**, for simplicial reduced `Π`-diagrams. -/
theorem diagRP_weak {W W' : SimplicialObject RedPi} (φ : W ⟶ W') (h : ∀ q, DiagWeak (φ.app q)) :
    DiagWeak (diagRP.map φ) := fun n => by
  have := Diagonal.diag_weakEquivalence_of_levelwise (Functor.whiskerRight φ (evSSet n))
    fun q => h q n
  exact this

/-- **`diag B(D, D, X) → R Ψ X` is an objectwise weak equivalence for special `X`.** -/
theorem chi_weak (X : Dmonad.{u}.Algebra) (hX : IsSpecialPi X.A) : DiagWeak (chi.app X).f := by
  refine DiagWeak.comp (diagRP_weak _ fun q => ?_) (DiagWeak.of_iso
    (Monad.forget _ |>.mapIso (diagPowIso (BTL X))))
  change DiagWeak (thetaApp _ ≫ 𝟙 _)
  rw [Category.comp_id]
  exact theta_weak _ (pw_special X.A hX q.unop.len)

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect
