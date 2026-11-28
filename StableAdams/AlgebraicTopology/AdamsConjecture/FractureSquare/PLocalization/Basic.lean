module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.CanonicalArithmeticCospan
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.UniverseLift.Subsingleton
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.NonemptyVertex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The componentwise `p`-localization and its comparison with the fracture square

The componentwise `p`-localization of a Γ-space with rigid sections, and the comparison map to it
from the fracture square of an arrow of the form `f ≫ η`.

* **Collapse and completion** (`gamG`, `gam`): `collapse_c (C_p X) ⟶ C_p (collapse_c X)` induced by `C_p` of the
  quotient map, natural in maps and implications (`gamG_natural`), compatible with units (`gamG_unit`), an
  isomorphism in both collapse cases (`isIso_gam`; at the zero grade both sides are degreewise subsingletons and
  `C_p` reflects simplices, `nonempty_of_tot`).
* `natOfGen`: natural transformations on `RigC` from components natural on the generators.
* **`componentwisePLocalization A`**: the actual unpointed `𝒫_p` (`pUFunctor`, after the functorial Kan replacement `Sing |·|`)
  applied to every section and every rigid arrow of `A`, reassembled by `PtDiag.toObj`; its sections are literally
  `𝒫_p (Sing |E_I^S|)` (`componentwisePLocalization_sec`), pointed by the zero-grade point (`cospanPtD`).
* **`cmpHom f η β hβ : afsObj (f ≫ η) ⟶ componentwisePLocalization G`** for any unit-compatible isomorphism
  `β : Ψ G' ⟶ Ψ G ⋙ C_p` (`PsiMap η ≫ β = unit`), through the cospan maps `(𝟙, ℚ_∞ β, β)`, `(ℚ_∞ f, 𝟙, 𝟙)` and
  the Kan replacement; **`isEquiv_cmpHom`**: an equivalence under the C3 inputs at every section.
* `betaGen`: such bridges on `RigC` from slice bridges compatible with the lifts (`isIso_betaGen`,
  `betaGen_unit`). The slice bridge `bAll` (the collapsed universe bridge `compBridge` followed by
  `γ`, every grade) is an isomorphism carrying the literal unit to the canonical unit
  (`isIso_bAll`, `etaG_bAll`); `bGL` is its instance for the GL points.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS

variable (p : ℕ) [Fact p.Prime]

/-! ### Collapsing commutes with completion -/

section Collapse

open StableAdams.AlgebraicPermutativeCategories.FullDomain

/-- The quotient map `X ⟶ collapse c X`. -/
def piC (c : Prop) (X : SSet.{u}) : X ⟶ (collapseF c).obj X where
  app _ := TypeCat.ofHom (Quot.mk _)
  naturality _ _ _ := rfl

theorem piC_natural {c c' : Prop} (h : c → c') {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ piC c' Y = piC c X ≫ collapseMap h f := rfl

variable (G : SSet.{u} ⥤ SSet.{u})
  (hG : ∀ (c : Prop) (X : SSet.{u}) (k : SimplexCategoryᵒᵖ), c → Subsingleton ((G.obj ((collapseF c).obj X)).obj k))

/-- **`γ : collapse_c (G X) ⟶ G (collapse_c X)`**, induced by `G` of the quotient map. -/
def gamG (c : Prop) (X : SSet.{u}) : (collapseF c).obj (G.obj X) ⟶ G.obj ((collapseF c).obj X) where
  app k := TypeCat.ofHom (Quot.lift (fun x => (G.map (piC c X)).app k x) fun x y hc => (hG c X k hc).elim _ _)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk x => exact NatTrans.naturality_apply (G.map (piC c X)) θ x

/-- **Naturality of `γ`** in maps and implications. -/
theorem gamG_natural {c c' : Prop} (h : c → c') {X Y : SSet.{u}} (f : X ⟶ Y) :
    collapseMap h (G.map f) ≫ gamG G hG c' Y = gamG G hG c X ≫ G.map (collapseMap h f) := by
  have e : G.map f ≫ G.map (piC c' Y) = G.map (piC c X) ≫ G.map (collapseMap h f) :=
    (G.map_comp _ _).symm.trans ((congrArg G.map (piC_natural h f)).trans (G.map_comp _ _))
  ext k q
  induction q using Quot.ind with
  | mk x => exact ConcreteCategory.congr_hom (NatTrans.congr_app e k) x

/-- **`γ` carries collapsed natural maps to natural maps**: for `u : 𝟭 ⟶ G`. -/
theorem gamG_unit (u : 𝟭 SSet.{u} ⟶ G) (c : Prop) (X : SSet.{u}) :
    (collapseF c).map (u.app X) ≫ gamG G hG c X = u.app ((collapseF c).obj X) := by
  have e : u.app X ≫ G.map (piC c X) = piC c X ≫ u.app ((collapseF c).obj X) := (u.naturality (piC c X)).symm
  ext k q
  induction q using Quot.ind with
  | mk x => exact ConcreteCategory.congr_hom (NatTrans.congr_app e k) x

theorem gamG_eq_of_not {c : Prop} (hc : ¬ c) (X : SSet.{u}) :
    gamG G hG c X = (collapseIsoOfNot hc _).hom ≫ G.map (collapseIsoOfNot hc X).inv := by
  ext k q
  induction q using Quot.ind with
  | mk x => rfl

/-- `C_p` sends collapsed objects to degreewise subsingletons. -/
theorem cp_sub (c : Prop) (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (hc : c) :
    Subsingleton (((completionFunctor p).obj ((collapseF c).obj X)).obj k) :=
  StableAdams.ArithmeticFractureSquare.ModP.Et.dsub_tot (R := Fp.{u} p) (StableAdams.ArithmeticFractureSquare.ModP.Et.dsub_collapse hc X) k

/-- `γ` for the completion. -/
abbrev gam (c : Prop) (X : SSet.{u}) :
    (collapseF c).obj ((completionFunctor p).obj X) ⟶ (completionFunctor p).obj ((collapseF c).obj X) :=
  gamG (completionFunctor p) (cp_sub p) c X

/-- **`γ` is an isomorphism.** -/
theorem isIso_gam (c : Prop) (X : SSet.{u}) : IsIso (gam p c X) := by
  by_cases hc : c
  · have : ∀ k, IsIso ((gam p c X).app k) := fun k => by
      rw [isIso_iff_bijective]
      refine ⟨fun a b _ => (collapse_subsingleton hc _ k).elim a b, fun z => ?_⟩
      induction k using Opposite.rec with
      | op k =>
        obtain ⟨y⟩ := StableAdams.ArithmeticFractureSquare.ModP.Et.nonempty_of_tot (R := Fp.{u} p) (X := (collapseF c).obj X) k.len z
        obtain ⟨x, -⟩ := Quot.exists_rep y
        exact ⟨Quot.mk _ ((completionUnit p X).app _ x), (cp_sub p c X _ hc).elim _ _⟩
    exact NatIso.isIso_of_isIso_app _
  · rw [gam, gamG_eq_of_not _ _ hc]
    exact IsIso.comp_isIso' (Iso.isIso_hom (collapseIsoOfNot hc ((completionFunctor p).obj X))) (Functor.map_isIso (completionFunctor p) (collapseIsoOfNot hc X).inv)

end Collapse

/-! ### Natural transformations on `RigC` from their generators -/

section Gen

variable {F G : RigC.{u} ⥤ SSet.{u}} (app : ∀ o : RObj.{u}, F.obj (RigC.mk o) ⟶ G.obj (RigC.mk o))
  (nat : ∀ {o o' : RObj.{u}} (g : RGen o o'), F.map (gen g) ≫ app o' = app o ≫ G.map (gen g))

/-- **A natural transformation on `RigC` from components natural on the generators.** -/
def natOfGen : F ⟶ G :=
  CategoryTheory.Quotient.natTransLift rRel.{u}
    { app := fun o => app o
      naturality := by
        intro X Y f
        refine Paths.induction (V := RObj.{u}) (fun {X Y} f => (CategoryTheory.Quotient.functor rRel.{u} ⋙ F).map f ≫
          app Y = app X ≫ (CategoryTheory.Quotient.functor rRel.{u} ⋙ G).map f) (fun {v} => ?_)
          (fun {u v w} p q ih => ?_) f
        · erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
        · have hq : (CategoryTheory.Quotient.functor rRel.{u} ⋙ F).map ((Paths.of RObj.{u}).map q) ≫ app w =
              app v ≫ (CategoryTheory.Quotient.functor rRel.{u} ⋙ G).map ((Paths.of RObj.{u}).map q) :=
            nat q
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, hq,
            ← Category.assoc, ih, Category.assoc] }

@[simp] theorem natOfGen_app (o : RObj.{u}) : (natOfGen app nat).app (RigC.mk o) = app o := rfl

end Gen

/-! ### The componentwise `𝒫_p` of a Γ-space with rigid sections -/

section PL

/-- **The Kan-replaced canonical arithmetic cospan** `|ℚ_∞ K^f| → |ℚ_∞ C_p K^f| ← |C_p K^f|` of a `RigC`-diagram,
`K^f = Sing |K|`. -/
abbrev kanCanon (D : RigC.{u} ⥤ SSet.{u}) : CospanDiag.{u, u, u} RigC.{u} :=
  (canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet)

/-- The point of a homotopy pullback over a subsingleton base. -/
def cospanPt (D : CospanDiag.{u, u, u} RigC.{u}) [Subsingleton (D.B.obj o0)] (y₀ : D.Y.obj o0) (c₀ : D.C.obj o0) :
    hoPullback (D.r.app o0).hom (D.l.app o0).hom :=
  ⟨(c₀, ⟨(y₀, ContinuousMap.const _ ((D.r.app o0).hom y₀)), rfl⟩), Subsingleton.elim _ _⟩

/-- **The pointed homotopy-pullback diagram** `Sing(Y ×^h_B C)` of a cospan diagram on `RigC` whose three values at
`(𝟎, 0, 𝟎)` are points. -/
def cospanPtD (D : CospanDiag.{u, u, u} RigC.{u}) [Subsingleton (D.Y.obj o0)] [Subsingleton (D.B.obj o0)]
    [Subsingleton (D.C.obj o0)] (y₀ : D.Y.obj o0) (c₀ : D.C.obj o0) : PtDiag.{u} :=
  ⟨D.hoPbFunctor ⋙ TopCat.toSSet, TopCat.toSSetObj₀Equiv.symm (cospanPt D y₀ c₀), fun K => by
    have : Subsingleton (hoPullback (D.r.app o0).hom (D.l.app o0).hom) := hoPb_sub _ _
    exact sing_sub (TopCat.of (hoPullback (D.r.app o0).hom (D.l.app o0).hom)) K⟩

variable (A : RigSObj.{u})

theorem kan_sub : LSub (TopCat.toSSet.obj (SSet.toTop.obj ((Psi A).obj o0))) := sing_sub _

/-- The vertex of `Sing |E(𝟎, 0, 𝟎)|`. -/
def kanPt : (TopCat.toSSet.obj (SSet.toTop.obj ((Psi A).obj o0))) _⦋0⦌ :=
  (sSetTopAdj.unit.app ((Psi A).obj o0)).app _ (PtDiag.Unit.pt0 A)

theorem cpKan_sub : LSub ((completionFunctor p).obj (TopCat.toSSet.obj (SSet.toTop.obj ((Psi A).obj o0)))) :=
  StableAdams.ArithmeticFractureSquare.ModP.Et.dsub_tot (R := Fp.{u} p) (kan_sub A)

instance plY : Subsingleton ((kanCanon p (Psi A)).Y.obj o0) :=
  real_sub _ (ratCompletion_sub _ (kan_sub A)) ((ratCompletionUnit _).app _ (kanPt A))

instance plC : Subsingleton ((kanCanon p (Psi A)).C.obj o0) :=
  real_sub _ (cpKan_sub p A) ((completionUnit p _).app _ (kanPt A))

instance plB : Subsingleton ((kanCanon p (Psi A)).B.obj o0) :=
  real_sub _ (ratCompletion_sub _ (cpKan_sub p A)) ((ratCompletionUnit _).app _ ((completionUnit p _).app _ (kanPt A)))

/-- **The componentwise `𝒫_p` diagram** `(𝐧, I, S) ↦ 𝒫_p(Sing |E_I^S|)` of `A`, pointed at `(𝟎, 0, 𝟎)`. -/
def plD : PtDiag.{u} :=
  cospanPtD (kanCanon p (Psi A))
    (realPt _ (ratCompletion_sub _ (kan_sub A)) ((ratCompletionUnit _).app _ (kanPt A)))
    (realPt _ (cpKan_sub p A) ((completionUnit p _).app _ (kanPt A)))

/-- **The componentwise `p`-localization of a Γ-space with rigid sections**: the actual functor `𝒫_p` (after the
functorial Kan replacement `Sing |·|`) applied to every rigid section and every Gamma, raising, lowering, inclusion and
retraction arrow, reassembled by `PtDiag.toObj`. -/
def componentwisePLocalization : RigSObj.{u} := (plD p A).toObj

/-- **The sections of `componentwisePLocalization A` are literally `𝒫_p (Sing |E_I^S|)`.** -/
theorem componentwisePLocalization_sec (n : ℕ) (I : Vec n) (S : RS n) :
    ((componentwisePLocalization p A).X.sec n I).obj S =
      (pUFunctor p).obj (TopCat.toSSet.obj (SSet.toTop.obj ((A.X.sec n I).obj S))) := rfl

end PL

/-! ### The comparison of a fracture square of `f ≫ η` with the componentwise `𝒫_p` of the target of `f` -/

section Cmp

variable {A G G' : RigSObj.{u}} (f : A ⟶ G) (η : G ⟶ G') (β : Psi G' ⟶ Psi G ⋙ completionFunctor p)
  (hβ : PsiMap η ≫ β = Functor.whiskerLeft (Psi G) (completionUnitNatTrans p))

include hβ in
theorem cmp_sq : 𝟙 (Psi A) ≫ completionArrow p (PsiMap f) = PsiMap (f ≫ η) ≫ β := by
  rw [Category.id_comp, completionArrow, ← hβ, ← Category.assoc]
  exact congrArg (· ≫ β) (PsiF.map_comp f η).symm

/-- **The comparison of cospans**: `(𝟙, ℚ_∞ β, β)`, then `(ℚ_∞ f, 𝟙, 𝟙)`, then the Kan replacement. -/
abbrev cmpCospan : CospanDiagHom (afsCospan (f ≫ η)) (kanCanon p (Psi G)) :=
  (ratArrowCospanHom (𝟙 _) β (cmp_sq p f η β hβ)).comp ((nglToCanon p (PsiMap f)).comp (kanReplCospan p (Psi G)))

/-- **The comparison map** `afsObj (f ≫ η) ⟶ componentwisePLocalization G` of Γ-spaces with rigid sections. -/
def cmpHom : afsObj (f ≫ η) ⟶ componentwisePLocalization p G :=
  PtDiag.homOf (D := afsD (f ≫ η)) (D' := plD p G)
    (Functor.whiskerRight (cmpCospan p f η β hβ).hoPbNat TopCat.toSSet)

include hβ in
theorem cmp_sq_inv [IsIso β] : 𝟙 (Psi A) ≫ PsiMap (f ≫ η) = completionArrow p (PsiMap f) ≫ inv β := by
  rw [Category.id_comp, ← Category.id_comp (completionArrow p (PsiMap f)), cmp_sq p f η β hβ, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

theorem lit_hoPb_iso [IsIso β] (j : RigC.{u}) :
    IsIso (((ratArrowCospanHom (𝟙 _) β (cmp_sq p f η β hβ)).hoPbNat).app j) := by
  refine ⟨(((ratArrowCospanHom (𝟙 _) (inv β) (cmp_sq_inv p f η β hβ)).hoPbNat).app j), ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← ratArrowCospanHom_hoPbNat_comp]
    have : ratArrowCospanHom (κ := PsiMap (f ≫ η)) (κ' := PsiMap (f ≫ η)) (𝟙 _ ≫ 𝟙 _) (β ≫ inv β)
        (by rw [Category.assoc, cmp_sq_inv p f η β hβ, ← Category.assoc, cmp_sq p f η β hβ, Category.assoc]) =
        ratArrowCospanHom (𝟙 _) (𝟙 _) (by simp) := by
      congr 1; simp
    rw [this, ratArrowCospanHom_id, CospanDiagHom.hoPbNat_id]
    rfl
  · rw [← NatTrans.comp_app, ← ratArrowCospanHom_hoPbNat_comp]
    have : ratArrowCospanHom (κ := completionArrow p (PsiMap f)) (κ' := completionArrow p (PsiMap f))
        (𝟙 _ ≫ 𝟙 _) (inv β ≫ β)
        (by rw [Category.assoc, cmp_sq p f η β hβ, ← Category.assoc, cmp_sq_inv p f η β hβ, Category.assoc]) =
        ratArrowCospanHom (𝟙 _) (𝟙 _) (by simp) := by
      congr 1; simp
    rw [this, ratArrowCospanHom_id, CospanDiagHom.hoPbNat_id]
    rfl

/-- **K4 for the comparison at an object**, under the C3 inputs at that object. -/
theorem cmp_weq [IsIso β] (j : RigC.{u}) (x : ((Psi A).obj j) _⦋0⦌) (hRat : IsRatHomologyEquiv ((PsiMap f).app j))
    [SimplyConnectedSpace (SSet.toTop.obj ((Psi G).obj j))]
    (hH : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj ((Psi G).obj j))) n)) :
    IsCubicalWeakEquivalence (((cmpCospan p f η β hβ).hoPbNat.app j).hom) := by
  rw [CospanDiagHom.hoPbNat_comp, NatTrans.comp_app, TopCat.hom_comp]
  have := lit_hoPb_iso p f η β hβ j
  exact (nglToCanon_kan_hoPb_weq p (PsiMap f) j x hRat hH).comp (isCubicalWeakEquivalence_homeomorph
    (TopCat.homeoOfIso (asIso (((ratArrowCospanHom (𝟙 _) β (cmp_sq p f η β hβ)).hoPbNat).app j))))

/-- **The comparison is an equivalence of Γ-spaces with rigid sections**, under the C3 inputs at every section: a
vertex of the source section, a rational homology equivalence `f`, and simply connected target sections of finite
integral homology. -/
theorem isEquiv_cmpHom [IsIso β] (x : ∀ n I S, ((A.X.sec n I).obj S) _⦋0⦌)
    (hRat : ∀ n I S, IsRatHomologyEquiv ((StableAdams.ArithmeticFractureSquare.RigidReedy.secNat f n I).app S))
    (hSC : ∀ n I S, SimplyConnectedSpace (SSet.toTop.obj ((G.X.sec n I).obj S)))
    (hH : ∀ n I S, ∀ k : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj ((G.X.sec n I).obj S))) k)) :
    RigSObj.IsEquiv (cmpHom p f η β hβ) := fun n I S => by
  have : SimplyConnectedSpace (SSet.toTop.obj ((Psi G).obj (RigC.mk ⟨n, I, S⟩))) := hSC n I S
  exact StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map _
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
      (cmp_weq p f η β hβ (RigC.mk ⟨n, I, S⟩) (x n I S) (hRat n I S) (hH n I S)))

end Cmp

/-! ### The bridge from the literal completed points to the canonical completion -/

section Bridge

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.ModP.Et

/-- **The bridge at one rigid nerve**: `collapse_c (U (X^_p₀)) ⟶ C_p (collapse_c (U X))`. -/
def brC (c : Prop) (X : SSet.{0}) :
    (collapseF c).obj (SSet.uliftFunctor.{1, 0}.obj ((completionFunctor₀ p).obj X)) ⟶
      (completionFunctor.{1} p).obj ((collapseF c).obj (SSet.uliftFunctor.{1, 0}.obj X)) :=
  (collapseF c).map (compBridge p X) ≫ gam p c (SSet.uliftFunctor.{1, 0}.obj X)

theorem brC_natural {c c' : Prop} (h : c → c') {X Y : SSet.{0}} (φ : X ⟶ Y) :
    collapseMap h (SSet.uliftFunctor.{1, 0}.map ((completionFunctor₀ p).map φ)) ≫ brC p c' Y =
      brC p c X ≫ (completionFunctor.{1} p).map (collapseMap h (SSet.uliftFunctor.{1, 0}.map φ)) := by
  have e1 : collapseMap h (SSet.uliftFunctor.{1, 0}.map ((completionFunctor₀ p).map φ)) ≫
      (collapseF c').map (compBridge p Y) =
      (collapseF c).map (compBridge p X) ≫ collapseMap h ((completionFunctor.{1} p).map (SSet.uliftFunctor.{1, 0}.map φ)) :=
    (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap_comp _ _ _ _).trans ((congrArg (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap _)
      ((compBridgeNat p).naturality φ)).trans (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap_comp _ _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gam p c' (SSet.uliftFunctor.{1, 0}.obj Y)) e1).trans
    ((Category.assoc _ _ _).trans (congrArg ((collapseF c).map (compBridge p X) ≫ ·)
      (gamG_natural (completionFunctor.{1} p) (cp_sub p) h (SSet.uliftFunctor.{1, 0}.map φ)))))

theorem brC_unit (c : Prop) (X : SSet.{0}) :
    (collapseF c).map (SSet.uliftFunctor.{1, 0}.map (completionUnit₀ p X)) ≫ brC p c X =
      completionUnit.{1} p ((collapseF c).obj (SSet.uliftFunctor.{1, 0}.obj X)) := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gam p c (SSet.uliftFunctor.{1, 0}.obj X))
    (((collapseF c).map_comp _ _).symm.trans (congrArg (collapseF c).map (compBridge_unit p X)))).trans
    (gamG_unit (completionFunctor.{1} p) (cp_sub p) (completionUnitNatTrans.{1} p) c _))

instance isIso_brC (c : Prop) (X : SSet.{0}) : IsIso (brC p c X) := by
  have := isIso_compBridge p X
  have := isIso_gam p c (SSet.uliftFunctor.{1, 0}.obj X)
  exact IsIso.comp_isIso' (Functor.map_isIso (collapseF c) (compBridge p X)) this

/-- **The bridge on one slice** `G^ ⟶ G ⋙ C_p` of a diagram `W` of nerves, at every grade (both collapse cases). -/
def bAll {J : Type*} [Category J] (W : J ⥤ SSet.{0}) (c : Prop) :
    GP p W c ⟶ GU W c ⋙ completionFunctor.{1} p where
  app j := brC p c (W.obj j)
  naturality _ _ g := brC_natural p id (W.map g)

theorem etaG_bAll {J : Type*} [Category J] (W : J ⥤ SSet.{0}) (c : Prop) :
    etaG p W c ≫ bAll p W c = Functor.whiskerLeft (GU W c) (completionUnitNatTrans.{1} p) := by
  ext j : 2
  exact brC_unit p c (W.obj j)

instance isIso_bAll {J : Type*} [Category J] (W : J ⥤ SSet.{0}) (c : Prop) : IsIso (bAll p W c) := by
  have : ∀ j, IsIso ((bAll p W c).app j) := fun j => isIso_brC p c (W.obj j)
  exact NatIso.isIso_of_isIso_app _

end Bridge

/-! ### Bridges on `RigC` from slice bridges -/

section GenBridge

variable {X Y : RigSObj.{u}} (b : ∀ n I, X.X.sec n I ⟶ Y.X.sec n I ⋙ completionFunctor p)
  (hb : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
    X.X.lift d I U ≫ (b n (MonoidGamma.push d I)).app (imageRS d I U) =
      (b m I).app U ≫ (completionFunctor p).map (Y.X.lift d I U))

/-- **The bridge on the rigid-section category** assembled from slice bridges compatible with the lifts. -/
def betaGen : Psi X ⟶ Psi Y ⋙ completionFunctor p :=
  natOfGen (fun o => (b o.n o.I).app o.S) (fun {o o'} g => by
    rcases g with ⟨I, g⟩ | ⟨d, I, U⟩
    · rw [Psi_gen, Functor.comp_map, Psi_gen]
      exact (b _ I).naturality g
    · rw [Psi_gen, Functor.comp_map, Psi_gen]
      exact hb d I U)

theorem isIso_betaGen (hi : ∀ n I, IsIso (b n I)) : IsIso (betaGen p b hb) := by
  have : ∀ j, IsIso ((betaGen p b hb).app j) := by
    rintro ⟨o⟩
    have := hi o.n o.I
    exact (inferInstance : IsIso ((b o.n o.I).app o.S))
  exact NatIso.isIso_of_isIso_app _

theorem betaGen_unit (η : Y ⟶ X)
    (hu : ∀ n I, StableAdams.ArithmeticFractureSquare.RigidReedy.secNat η n I ≫ b n I =
      Functor.whiskerLeft (Y.X.sec n I) (completionUnitNatTrans p)) :
    PsiMap η ≫ betaGen p b hb = Functor.whiskerLeft (Psi Y) (completionUnitNatTrans p) := by
  ext ⟨o⟩ : 2
  exact NatTrans.congr_app (hu o.n o.I) o.S

end GenBridge

/-! ### The slice bridges of the GL points -/

section Paper

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.ModP.Et
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

variable (eU₁ eU₃ : Vtx (ptsF (𝟭 SSet.{0}))) (eP₃ : Vtx (ptsF (completionFunctor₀ p)))

/-- The slice bridges of the GL points, `G^ ⟶ G ⋙ C_p` at every `(𝐧, I)`. -/
abbrev bGL (n : ℕ) (I : Vec n) :
    (ptGL p eP₃).X.sec n I ⟶ (ptUGL eU₃).X.sec n I ⋙ completionFunctor.{1} p :=
  bAll p (Wgl n I) (I = zv (FinPt.of n))

end Paper

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
