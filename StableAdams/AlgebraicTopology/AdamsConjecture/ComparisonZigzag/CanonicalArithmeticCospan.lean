module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.UncompletedPoints
public import StableAdams.AlgebraicTopology.Completion.UniverseLift.ModPCompletion
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.StraightenedMapArrowChain
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapsed sections `G`, `G^` and the literal completion unit

For a diagram `W : J ⥤ SSet.{0}` and a proposition `c`:

* `GU W c = W ⋙ U ⋙ collapse c` and `GP p W c = W ⋙ C_p⁰ ⋙ U ⋙ collapse c` (`U` the universe lift,
  `C_p⁰ = completionFunctor₀ p`): the forms of the rigid sections of the points Γ-spaces;
* `etaG`: the literal completion unit `GU W c ⟶ GP p W c`;
* `collapseNatIso` (`collapseIso_natural`, `collapseIso_inv_natural`): when `c` fails, the collapse
  is naturally isomorphic to the identity;
* `compBridgeNat`: the bridge `compBridge` as a natural transformation `C_p⁰ ⋙ U ⟶ U ⋙ C_p`.

For the points Γ-spaces of `GL(𝒟)`, uncompleted and completed, the rigid sections at `(𝐧, I)` are
of this form definitionally (`ptUGL_sec`, `ptGL_sec`), with `W = Wgl n I` the diagram of discrete
complex points of the rigid nerves and `c` the proposition that `I` is the zero grade.
-/

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

noncomputable section

universe w v' v

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

theorem collapseIso_natural {c : Prop} (hc : ¬ c) {X Y : SSet.{v}} (f : X ⟶ Y) :
    (collapseF c).map f ≫ (collapseIsoOfNot hc Y).hom = (collapseIsoOfNot hc X).hom ≫ f :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => rfl)

theorem collapseIso_inv_natural {c : Prop} (hc : ¬ c) {X Y : SSet.{v}} (f : X ⟶ Y) :
    f ≫ (collapseIsoOfNot hc Y).inv = (collapseIsoOfNot hc X).inv ≫ (collapseF c).map f := rfl

section Generic

variable (p : ℕ) [Fact p.Prime] {J : Type w} [Category.{v'} J] (W : J ⥤ SSet.{0})

/-- `G = W ⋙ U ⋙ collapse c`. -/
abbrev GU (c : Prop) : J ⥤ SSet.{1} := W ⋙ SSet.uliftFunctor.{1, 0} ⋙ collapseF.{1} c

/-- `G^ = W ⋙ C_p⁰ ⋙ U ⋙ collapse c`. -/
abbrev GP (c : Prop) : J ⥤ SSet.{1} := W ⋙ completionFunctor₀ p ⋙ SSet.uliftFunctor.{1, 0} ⋙ collapseF.{1} c

/-- **The literal completion unit** `G ⟶ G^`. -/
def etaG (c : Prop) : GU W c ⟶ GP p W c where
  app j := (collapseF c).map (SSet.uliftFunctor.{1, 0}.map (completionUnit₀ p (W.obj j)))
  naturality j j' g := by
    change (collapseF c).map (SSet.uliftFunctor.{1, 0}.map (W.map g)) ≫
        (collapseF c).map (SSet.uliftFunctor.{1, 0}.map (completionUnit₀ p (W.obj j'))) =
      (collapseF c).map (SSet.uliftFunctor.{1, 0}.map (completionUnit₀ p (W.obj j))) ≫
        (collapseF c).map (SSet.uliftFunctor.{1, 0}.map ((completionFunctor₀ p).map (W.map g)))
    exact ((collapseF c).map_comp _ _).symm.trans ((congrArg (collapseF c).map
      ((SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans ((congrArg SSet.uliftFunctor.{1, 0}.map
        (completionUnit₀_naturality p (W.map g))).trans (SSet.uliftFunctor.{1, 0}.map_comp _ _)))).trans
      ((collapseF c).map_comp _ _))

variable {c : Prop} (hc : ¬ c)

/-- The collapse is naturally the identity when `c` fails. -/
def collapseNatIso : collapseF.{1} c ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => collapseIsoOfNot hc X) (fun f => collapseIso_natural hc f)

/-- The bridge as a natural transformation `C_p⁰ ⋙ U ⟶ U ⋙ C_p`. -/
def compBridgeNat : completionFunctor₀ p ⋙ SSet.uliftFunctor.{1, 0} ⟶ SSet.uliftFunctor.{1, 0} ⋙ completionFunctor.{1} p where
  app := compBridge p
  naturality _ _ φ := compBridge_natural p φ

variable {N : J ⥤ SSet.{1}} (f : N ⟶ GU W c)

end Generic

/-! ### The paper's points Γ-spaces -/

variable (p : ℕ) [Fact p.Prime]

/-- The diagram of discrete complex points of the rigid nerves of `GL(𝒟)` at `(𝐧, I)`. -/
abbrev Wgl (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{0} :=
  secC (P := fixedDGL) lftC (IsLFT.ι ⋙ ptDiscFunctor) (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) n I

theorem ptUGL_sec (eU : Vtx (ptsF (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    (ptUGL eU).X.sec n I = GU (Wgl n I) (I = zv (FinPt.of n)) := rfl

omit [Fact p.Prime] in
theorem ptGL_sec (eP : Vtx (ptsF (completionFunctor₀ p))) (n : ℕ) (I : Vec n) :
    (ptGL p eP).X.sec n I = GP p (Wgl n I) (I = zv (FinPt.of n)) := rfl

end StableAdams.ArithmeticFractureSquare.ModP.Et
