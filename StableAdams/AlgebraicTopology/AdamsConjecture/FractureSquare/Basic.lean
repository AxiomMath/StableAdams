module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.ArithmeticCospan
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacement
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The arithmetic fracture square as a Γ-space with rigid sections

For an arrow `κ : A ⟶ B` of Γ-spaces with rigid sections (any universe), the arithmetic cospan
`ratArrowCospan` of `Ψ κ` on the rigid-section category `RigC` (the strict-`ℚ` representative `ℚ_∞`, the unit
`l : E → ℚ_∞ E`, realization) and its homotopy-pullback functor `hoPbFunctor` give the diagram
`afsF κ = Sing(|ℚ_∞ Ψ A| ×^h_{|ℚ_∞ Ψ B|} |Ψ B|)` on `RigC`, hence (by the reconstruction `PtDiag.toObj`) an actual
Γ-space with rigid sections **`afsObj κ`** whose sections are, for every triple `(𝐧, S, I)`, the homotopy pullbacks
(`afs_sec`). The normalization at the singleton `(𝟎, 0, 𝟎)` is automatic: the affine `ℚ`-monad sends a point to a point
(`A_sub`), so `ℚ_∞` of a point is a point (`ratCompletion_sub`), realizations of points are points (`real_sub`),
the mapping-path homotopy pullback of points is a point (`hoPb_sub`), and so is its `Sing` (`sing_sub`, `afs_sub`).

* `afsHom`: the map induced by a commuting square, through `ratArrowCospanHom`;
* `isEquiv_afsHom_of`: sectionwise weak homotopy pullback maps give equivalences;
* **`psiAFS`**: the Adams operation induced by an equivariant pair `ψ_A ≫ κ = κ ≫ ψ_B`;
* **`adams_replaced_afs`**: the replaced model `R(afsObj κ)` — η an equivalence intertwining `psiAFS` and `R psiAFS`,
  Kan projections, BF-fibrant base, the whole replacement contract.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS

/-! ### `ℚ_∞` of a point is a point -/

theorem A_sub (R : Type u) [CommRing R] {X : Type u} [Subsingleton X] : Subsingleton (StableAdams.ArithmeticFractureSquare.Affine.A R X) := by
  refine ⟨fun a b => Subtype.ext (Finsupp.ext fun y => ?_)⟩
  have : Unique X := uniqueOfSubsingleton y
  have ha : (a.1 : X →₀ R) default = 1 := by
    have h := a.2
    unfold StableAdams.ArithmeticFractureSquare.Affine.aug at h
    rw [Finsupp.sum_unique] at h
    exacts [h, fun _ => rfl]
  have hb : (b.1 : X →₀ R) default = 1 := by
    have h := b.2
    unfold StableAdams.ArithmeticFractureSquare.Affine.aug at h
    rw [Finsupp.sum_unique] at h
    exacts [h, fun _ => rfl]
  rw [Subsingleton.elim y default, ha, hb]

/-- Levelwise subsingleton simplicial sets. -/
def LSub (X : SSet.{u}) : Prop := ∀ K, Subsingleton (X.obj K)

theorem pw_sub (k : ℕ) (X : SSet.{u}) (h : LSub X) : LSub (pw AQ.{u} k X) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro K
    have := ih K
    exact A_sub Qu.{u} (X := (pw AQ.{u} k X).obj K)

theorem ratCompletion_sub (X : SSet.{u}) (h : LSub X) : LSub (ratCompletionFunctor.obj X) := fun K =>
  ⟨fun z w => by
    apply NatTrans.ext
    funext x
    ext L v
    exact (pw_sub _ X h L).elim _ _⟩

/-- A levelwise subsingleton simplicial set with a vertex is isomorphic to `Δ[0]`. -/
theorem isIso_toPt (X : SSet.{u}) (h : LSub X) (v : X _⦋0⦌) : IsIso (SSet.stdSimplex.isTerminalObj₀.from X) := by
  have : ∀ K, IsIso ((SSet.stdSimplex.isTerminalObj₀.from X).app K) := fun K =>
    (isIso_iff_bijective _).2 ⟨fun a b _ => (h K).elim a b,
      fun t => ⟨X.map ((SimplexCategory.isTerminalZero.from K.unop).op) v, Subsingleton.elim _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

theorem real_sub (X : SSet.{u}) (h : LSub X) (v : X _⦋0⦌) : Subsingleton (SSet.toTop.obj X) := by
  have := isIso_toPt X h v
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (SSet.stdSimplex.isTerminalObj₀.from X)))
  exact e.injective.subsingleton

/-! ### The homotopy pullback of points is a point -/

theorem hoPb_sub {Y B C : Type u} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
    [Subsingleton Y] [Subsingleton B] [Subsingleton C] (r : C(Y, B)) (l : C(C, B)) :
    Subsingleton (hoPullback r l) :=
  ⟨fun _ _ => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (ContinuousMap.ext fun _ => Subsingleton.elim _ _))))⟩

theorem sing_sub (T : TopCat.{u}) [Subsingleton T] : LSub (TopCat.toSSet.obj T) := fun K =>
  ⟨fun _ _ => (TopCat.toSSetObjEquiv T K).injective (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- A point of the realization of a levelwise subsingleton simplicial set with a vertex. -/
def realPt (X : SSet.{u}) (h : LSub X) (v : X _⦋0⦌) : SSet.toTop.obj X :=
  have := isIso_toPt X h v
  (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (SSet.stdSimplex.isTerminalObj₀.from X)))).symm default

/-! ### The arithmetic fracture square of an arrow of Γ-spaces with rigid sections -/

open StableAdams.ArithmeticFractureSquare.RigidReedyU

variable {A B : RigSObj.{u}} (κ : A ⟶ B)

/-- The arithmetic cospan `|ℚ_∞ Ψ A| → |ℚ_∞ Ψ B| ← |Ψ B|` of `κ`, on `RigC`. -/
abbrev afsCospan : CospanDiag.{u, u, u} RigC.{u} := ratArrowCospan (PsiMap κ)

/-- **The homotopy-pullback diagram** `Sing(|ℚ_∞ Ψ A| ×^h_{|ℚ_∞ Ψ B|} |Ψ B|)` on `RigC`. -/
abbrev afsF : RigC.{u} ⥤ SSet.{u} := (afsCospan κ).hoPbFunctor ⋙ TopCat.toSSet

theorem o0_sub (A : RigSObj.{u}) : LSub ((Psi A).obj o0) := PtDiag.Unit.subsingleton_o0 A

instance o0_Y (A : RigSObj.{u}) : Subsingleton (SSet.toTop.obj (ratCompletionFunctor.obj ((Psi A).obj o0))) :=
  real_sub _ (ratCompletion_sub _ (o0_sub A)) ((ratCompletionUnit _).app _ (PtDiag.Unit.pt0 A))

instance o0_C (A : RigSObj.{u}) : Subsingleton (SSet.toTop.obj ((Psi A).obj o0)) :=
  real_sub _ (o0_sub A) (PtDiag.Unit.pt0 A)

theorem afs_sub (K : SimplexCategoryᵒᵖ) : Subsingleton (((afsF κ).obj o0).obj K) := by
  have : Subsingleton (hoPullback ((afsCospan κ).r.app o0).hom ((afsCospan κ).l.app o0).hom) :=
    hoPb_sub (Y := SSet.toTop.obj (ratCompletionFunctor.obj ((Psi A).obj o0)))
      (B := SSet.toTop.obj (ratCompletionFunctor.obj ((Psi B).obj o0)))
      (C := SSet.toTop.obj ((Psi B).obj o0)) _ _
  exact sing_sub (TopCat.of (hoPullback ((afsCospan κ).r.app o0).hom ((afsCospan κ).l.app o0).hom)) K

/-- The point of the homotopy pullback at `(𝟎, 0, 𝟎)`. -/
def afsPtTop : hoPullback ((afsCospan κ).r.app o0).hom ((afsCospan κ).l.app o0).hom :=
  let y₀ := realPt _ (ratCompletion_sub _ (o0_sub A)) ((ratCompletionUnit _).app _ (PtDiag.Unit.pt0 A))
  let c₀ := realPt _ (o0_sub B) (PtDiag.Unit.pt0 B)
  ⟨(c₀, ⟨(y₀, ContinuousMap.const _ (((afsCospan κ).r.app o0).hom y₀)), rfl⟩), @Subsingleton.elim _ (o0_Y B) _ _⟩

/-- **The arithmetic fracture square as a pointed `RigC`-diagram.** -/
def afsD : PtDiag.{u} :=
  ⟨afsF κ, TopCat.toSSetObj₀Equiv.symm (afsPtTop κ), afs_sub κ⟩

/-- **The arithmetic fracture square** `𝓑𝓖𝓛_{(p)}`-type Γ-space with rigid sections of `κ : A ⟶ B`. -/
def afsObj : RigSObj.{u} := (afsD κ).toObj

/-- **The sections of the arithmetic fracture square are the homotopy pullbacks**
`Sing(|ℚ_∞ E_I^S(A)| ×^h_{|ℚ_∞ E_I^S(B)|} |E_I^S(B)|)` of `κ_{(𝐧,I,S)}`. -/
theorem afs_sec (n : ℕ) (I : Vec n) (S : RS n) :
    ((afsObj κ).X.sec n I).obj S = TopCat.toSSet.obj (TopCat.of (hoPullback
      ((afsCospan κ).r.app (RigC.mk ⟨n, I, S⟩)).hom ((afsCospan κ).l.app (RigC.mk ⟨n, I, S⟩)).hom)) := rfl

/-! ### Functoriality in commuting squares, and the induced Adams operation -/

theorem psi_sq {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (sq : a ≫ κ' = κ ≫ b) : PsiMap a ≫ PsiMap κ' = PsiMap κ ≫ PsiMap b :=
  (PsiF.map_comp a κ').symm.trans ((congrArg PsiF.map sq).trans (PsiF.map_comp κ b))

/-- **The map of arithmetic fracture squares** induced by a commuting square `a ≫ κ' = κ ≫ b`. -/
def afsHom {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (sq : a ≫ κ' = κ ≫ b) : afsObj κ ⟶ afsObj κ' :=
  PtDiag.homOf (D := afsD κ) (D' := afsD κ')
    (Functor.whiskerRight (ratArrowCospanHom (PsiMap a) (PsiMap b) (psi_sq sq)).hoPbNat TopCat.toSSet)

/-! ### Equivalences, the induced Adams operation, and the replaced model -/

/-- **Section-wise weak homotopy pullback maps give an equivalence of fracture squares.** -/
theorem isEquiv_afsHom_of {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (sq : a ≫ κ' = κ ≫ b) (h : ∀ (n : ℕ) (I : Vec n) (S : RS n), StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (((ratArrowCospanHom (PsiMap a) (PsiMap b) (psi_sq sq)).hoPbNat.app (RigC.mk ⟨n, I, S⟩)).hom)) :
    RigSObj.IsEquiv (afsHom a b sq) := fun n I S =>
  StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map _ (h n I S)

variable {κ}

/-- **The Adams operation of the fracture square** induced by an equivariant pair `ψ_A ≫ κ = κ ≫ ψ_B`. -/
abbrev psiAFS (ψA : A ⟶ A) (ψB : B ⟶ B) (h : ψA ≫ κ = κ ≫ ψB) : afsObj κ ⟶ afsObj κ := afsHom ψA ψB h

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **The Adams-equivariant replaced fracture square** `R(𝓑𝓖𝓛_{(p)})`
(the replacement step): the unit is an equivalence intertwining the induced Adams operation with its replacement,
every projection of the replacement is a Kan fibration, its base is BF fibrant, and the whole replacement contract
holds. -/
theorem adams_replaced_afs (ψA : A ⟶ A) (ψB : B ⟶ B) (h : ψA ≫ κ = κ ≫ ψB) :
    RigSObj.IsEquiv (Constr.ηR.app (afsObj κ)) ∧
      psiAFS ψA ψB h ≫ Constr.ηR.app (afsObj κ) = Constr.ηR.app (afsObj κ) ≫ Constr.RF.map (psiAFS ψA ψB h) ∧
      (∀ (n : ℕ) (I : Vec n) (S : RS n),
        HomotopicalAlgebra.fibrations SSet.{u} (StableAdams.ArithmeticFractureSquare.RigidReedy.projZero (Constr.RF.obj (afsObj κ)) n I S)) ∧
      StableAdams.SectionedFibrationClassification.BFGamma.BFFib (Limits.terminal.from (Constr.RF.obj (afsObj κ)).X.zeroGamma) ∧
      StableAdams.ArithmeticFractureSquare.RigidReedy.IsRigidReedyReplacement.{u} Constr.RF Constr.ηR :=
  ⟨Constr.isEquiv_ηR _, Constr.ηR_equivariant _, Constr.R_isRigidReedyReplacementU.proj_fib _,
    Constr.R_isRigidReedyReplacementU.base_fibrant _, Constr.R_isRigidReedyReplacementU⟩

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
