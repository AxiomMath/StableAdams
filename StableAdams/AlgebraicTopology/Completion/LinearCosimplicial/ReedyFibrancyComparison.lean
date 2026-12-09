module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancy
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplexCategory
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.BoundaryFaceColimit
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison of the local Reedy fibrancy predicate with the categorical Reedy interface

`StableAdams.ArithmeticFractureSquare.Reedy.ReedyFibrant Z` (for `Z : CosimplicialObject SSet`) says that the concrete
matching maps `Z^{m+1} → M^{m+1} Z` (matching tuples `s^i x_j = s^{j-1} x_i`) and `Z^0 → *` are
Kan fibrations. The categorical interface has the Reedy structure
`StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy.reedy` on `SimplexCategory` (degree `len`, inverse maps the
epimorphisms, direct maps the monomorphisms), the categorical matching objects
`Reedy.matchF` (limits over the nonidentity epimorphisms out of `[n]`), the matching maps
`Reedy.matchMap`, the Reedy fibrations `Reedy.reedyFib`, and the Reedy model structure
`StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory` on `ReedyDiagram reedy SSet`.

We prove:

* `matchingConeIsLimit`: the concrete matching object `matchingSSet Z m` with the components of
  the compatible family attached to a tuple is a limit of the categorical matching diagram at `[m+1]`;
  hence `matchFIso : matchingSSet Z m ≅ matchF reedy Z [m+1]` intertwining the matching maps
  (`matchingMapSSet_matchFIso`), and `matchF reedy Z [0]` is terminal;
* `fibration_relMatch_iff_of_isTerminal`: for any ordinary Reedy category, the relative matching
  map of `F ⟶ G` with objectwise terminal `G` is a fibration iff the absolute matching map is;
* `reedyFibrant_iff_reedyFib`, `reedyFibrant_iff_isFibrant`: the local predicate is equivalent to
  Reedy fibrancy of `Z ⟶ *` in the categorical classes, and to fibrancy of `Z` in the Reedy model
  structure on `ReedyDiagram reedy SSet`;
* `affine_resolution_reedy_fibrancy_gamma`: Reedy fibrancy of the affine resolution in the
  categorical interface.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe v u

set_option autoImplicit false

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  SSet.modelCategoryQuillen

/-! ### Relative versus absolute matching maps over an objectwise terminal target -/

section General

variable {R : Type v} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
  [HasColimitsOfSize.{v, v} SSet.{u}] [HasLimitsOfSize.{v, v} SSet.{u}]

attribute [local instance] hasPullbacks_of_small

/-- If `G` is objectwise terminal, the second projection of the pullback defining the relative
matching map of `f : F ⟶ G` is an isomorphism onto `M_x F`. -/
lemma isIso_pullback_snd_of_isTerminal {F G : R ⥤ SSet.{u}} (f : F ⟶ G)
    (hG : ∀ y, IsTerminal (G.obj y)) (x : R) :
    IsIso (pullback.snd (matchMap r G x) (matchFMap r f x)) := by
  have hM : ∀ {Y : SSet.{u}} (a b : Y ⟶ matchF r G x), a = b := fun a b =>
    matching_hom_ext r _ le_rfl fun c => (hG c.tgt).hom_ext _ _
  refine ⟨pullback.lift ((hG x).from _) (𝟙 _) (hM _ _), ?_, pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · exact (hG x).hom_ext _ _
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

/-- **Relative matching maps into an objectwise terminal diagram.** -/
lemma fibration_relMatch_iff_of_isTerminal {F G : R ⥤ SSet.{u}} (f : F ⟶ G)
    (hG : ∀ y, IsTerminal (G.obj y)) (x : R) :
    fibrations SSet.{u} (relMatch r f x) ↔ fibrations SSet.{u} (matchMap r F x) := by
  have := isIso_pullback_snd_of_isTerminal r f hG x
  exact (fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl _) (asIso (pullback.snd _ _)) (by simp))

end General

/-! ### The concrete matching object is the categorical matching object -/

section Simplex

variable (Z : CosimplicialObject SSet.{u})

lemma reedy_deg (X : SimplexCategory) : reedy.deg X = X.len := rfl

/-- The matching index of `[m+1]` attached to a proper surjection. -/
abbrev mkObj {m : ℕ} {k : SimplexCategory} (α : ⦋m + 1⦌ ⟶ k) [Epi α] (hk : k.len ≤ m) :
    MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌ :=
  ⟨k, α, (epimorphisms.iff _).2 inferInstance, fun h => by
    have := congrArg SimplexCategory.len (StableAdams.GammaSpaceHomotopyTheory.Diagonal.eq_of_identities h)
    simp at this
    omega⟩

instance MatchObj.epi {m : ℕ} (b : MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌) :
    Epi b.hom :=
  (epimorphisms.iff _).1 b.inv

lemma MatchObj.len_le {m : ℕ} (b : MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌) :
    b.tgt.len ≤ m := by
  have := b.deg_lt (r := reedy)
  rw [reedy_deg, reedy_deg] at this
  simp at this
  omega

/-- The elementary codegeneracy `σ_i : [m+1] ⟶ [m]` as a matching index. -/
abbrev σObj (m : ℕ) (i : Fin (m + 1)) : MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌ :=
  mkObj (SimplexCategory.σ i) (k := ⦋m⦌) le_rfl

/-- The categorical matching diagram of `Z` at `[m+1]`. -/
abbrev matchDiagZ (m : ℕ) :
    MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌ ⥤ SSet.{u} :=
  matchDiag reedy (le_refl (reedy.deg ⦋m + 1⦌)) ⋙ restr reedy Z (reedy.deg ⦋m + 1⦌)

/-- The component at `b : [m+1] ↠ k` of the compatible family of a matching tuple. -/
def coneApp (m : ℕ) (b : MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌) :
    StableAdams.ArithmeticFractureSquare.Reedy.matchingSSet Z m ⟶ Z.obj b.tgt where
  app p := TypeCat.ofHom fun t =>
    (StableAdams.ArithmeticFractureSquare.Reedy.familyOfTuple (StableAdams.ArithmeticFractureSquare.Reedy.atDegree Z p) t).val b.tgt b.hom
      (MatchObj.epi b) (MatchObj.len_le b)
  naturality p p' θ := by
    ext t
    exact (NatTrans.naturality_apply (Z.map _) θ _)

lemma coneApp_apply (m : ℕ) (b : MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌)
    (p : SimplexCategoryᵒᵖ) (t : (StableAdams.ArithmeticFractureSquare.Reedy.matchingSSet Z m).obj p)
    (i : Fin (m + 1)) (β : ⦋m⦌ ⟶ b.tgt) (h : b.hom = SimplexCategory.σ i ≫ β) :
    (coneApp Z m b).app p t = (Z.map β).app p (t.1 i) :=
  StableAdams.ArithmeticFractureSquare.Reedy.familyOfTuple_val t b.hom (MatchObj.epi b) (MatchObj.len_le b) i β h

/-- The concrete matching object as a cone over the categorical matching diagram. -/
def matchingCone (m : ℕ) : Cone (matchDiagZ Z m) where
  pt := StableAdams.ArithmeticFractureSquare.Reedy.matchingSSet Z m
  π :=
    { app := fun b => coneApp Z m b
      naturality := fun b b' g => by
        ext p t
        obtain ⟨i, β, h⟩ := StableAdams.ArithmeticFractureSquare.Reedy.exists_σ_factor b.hom (MatchObj.len_le b)
        change (coneApp Z m b').app p t = (Z.map g.hom).app p ((coneApp Z m b).app p t)
        rw [coneApp_apply Z m b p t i β h,
          coneApp_apply Z m b' p t i (β ≫ g.hom) (by rw [← g.w, h, Category.assoc]),
          Z.map_comp]
        rfl }

lemma cone_π_comp {m : ℕ} (s : Cone (matchDiagZ Z m))
    (b c : MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌) (β : b.tgt ⟶ c.tgt) (hβ : Epi β)
    (hc : c.hom = b.hom ≫ β) : s.π.app b ≫ Z.map β = s.π.app c :=
  s.w (⟨β, (epimorphisms.iff _).2 hβ, hc.symm⟩ : MatchHom b c)

/-- The lift into the concrete matching object. -/
def matchingLift {m : ℕ} (s : Cone (matchDiagZ Z m)) :
    s.pt ⟶ StableAdams.ArithmeticFractureSquare.Reedy.matchingSSet Z m where
  app p := TypeCat.ofHom fun y => ⟨fun i => (s.π.app (σObj m i)).app p y, by
    rcases m with _ | k
    · trivial
    · intro i j hij hj
      let c := mkObj (SimplexCategory.σ (⟨j, hj⟩ : Fin (k + 2)) ≫
        SimplexCategory.σ (⟨i, by omega⟩ : Fin (k + 1))) (k := ⦋k⦌) (by simp)
      have h1 := congrArg (fun φ => φ.app p y) (cone_π_comp Z s (σObj (k + 1) ⟨j, hj⟩) c
        (SimplexCategory.σ (⟨i, by omega⟩ : Fin (k + 1))) (by infer_instance) rfl)
      have h2 := congrArg (fun φ => φ.app p y) (cone_π_comp Z s (σObj (k + 1) ⟨i, by omega⟩) c
        (SimplexCategory.σ (⟨j - 1, by omega⟩ : Fin (k + 1))) (by infer_instance)
        (StableAdams.ArithmeticFractureSquare.Reedy.σ_comp_σ_lt k i j hij hj))
      exact h1.trans h2.symm⟩
  naturality p p' θ := by
    ext y
    apply Subtype.ext
    funext i
    exact NatTrans.naturality_apply (s.π.app (σObj m i)) θ y

/-- **The concrete matching object is a limit of the categorical matching diagram.** -/
def matchingConeIsLimit (m : ℕ) : IsLimit (matchingCone Z m) where
  lift s := matchingLift Z s
  fac s b := by
    ext p y
    obtain ⟨i, β, h⟩ := StableAdams.ArithmeticFractureSquare.Reedy.exists_σ_factor b.hom (MatchObj.len_le b)
    have : Epi β := by
      have := MatchObj.epi b
      rw [h] at this
      exact epi_of_epi (SimplexCategory.σ i) β
    change (coneApp Z m b).app p ((matchingLift Z s).app p y) = _
    rw [coneApp_apply Z m b p _ i β h]
    exact congrArg (fun φ => φ.app p y) (cone_π_comp Z s (σObj m i) b β this h)
  uniq s f' w := by
    ext p y
    apply Subtype.ext
    funext i
    have := congrArg (fun φ => φ.app p y) (w (σObj m i))
    have key := coneApp_apply Z m (σObj m i) p (f'.app p y) i (𝟙 _) (Category.comp_id _).symm
    rw [show Z.map (𝟙 ⦋m⦌) = 𝟙 _ from Z.map_id _] at key
    exact key.symm.trans this

/-- **Identification of matching objects** in degree `m + 1`. -/
def matchFIso (m : ℕ) : StableAdams.ArithmeticFractureSquare.Reedy.matchingSSet Z m ≅ matchF reedy Z ⦋m + 1⦌ :=
  (matchingConeIsLimit Z m).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc (attr := simp)]
lemma matchFIso_hom_π (m : ℕ) (b : MatchObj (epimorphisms SimplexCategory) ⦋m + 1⦌) :
    (matchFIso Z m).hom ≫ matchπ reedy (restr reedy Z _) le_rfl b = coneApp Z m b :=
  (matchingConeIsLimit Z m).conePointUniqueUpToIso_hom_comp (limit.isLimit _) b

/-- **Identification of matching maps**: the concrete matching map `z ↦ (s^0 z, …, s^m z)`
followed by `matchFIso` is the categorical matching map. -/
theorem matchingMapSSet_matchFIso (m : ℕ) :
    StableAdams.ArithmeticFractureSquare.Reedy.matchingMapSSet Z m ≫ (matchFIso Z m).hom = matchMap reedy Z ⦋m + 1⦌ := by
  refine matching_hom_ext reedy _ le_rfl fun b => ?_
  rw [Category.assoc, matchFIso_hom_π, matchMap_matchπ]
  ext p z
  obtain ⟨i, β, h⟩ := StableAdams.ArithmeticFractureSquare.Reedy.exists_σ_factor b.hom (MatchObj.len_le b)
  change (coneApp Z m b).app p ((StableAdams.ArithmeticFractureSquare.Reedy.matchingMapSSet Z m).app p z) = _
  rw [coneApp_apply Z m b p _ i β h]
  change (Z.map β).app p ((Z.map (SimplexCategory.σ i)).app p z) = (Z.map b.hom).app p z
  rw [h, Z.map_comp]
  rfl

/-- In degree `0`, the categorical matching object is terminal (there are no proper surjections out of
`[0]`). -/
def isTerminalMatchFZero : IsTerminal (matchF reedy Z ⦋0⦌) :=
  IsTerminal.ofUniqueHom
    (fun Y => limit.lift _
      { pt := Y
        π :=
          { app := fun b => absurd (b.deg_lt (r := reedy)) (Nat.not_lt_zero _)
            naturality := fun b => absurd (b.deg_lt (r := reedy)) (Nat.not_lt_zero _) } })
    (fun _ _ => limit.hom_ext fun b => absurd (b.deg_lt (r := reedy)) (Nat.not_lt_zero _))

/-- Degreewise comparison of the two fibrancy conditions. -/
theorem fibration_matchingMap_iff (n : ℕ) :
    Fibration (StableAdams.ArithmeticFractureSquare.Reedy.matchingMap Z n) ↔ Fibration (matchMap reedy Z ⦋n⦌) := by
  rw [fibration_iff, fibration_iff]
  rcases n with _ | m
  · exact ((fibrations SSet.{u}).arrow_mk_iso_iff
      (Arrow.isoMk (Iso.refl _) (terminalIsTerminal.uniqueUpToIso (isTerminalMatchFZero Z))
        ((isTerminalMatchFZero Z).hom_ext _ _)))
  · exact ((fibrations SSet.{u}).arrow_mk_iso_iff
      (Arrow.isoMk (Iso.refl _) (matchFIso Z m)
        (by
          simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
            CategoryTheory.Arrow.mk_hom, Iso.refl_hom, Category.id_comp]
          exact (matchingMapSSet_matchFIso Z m).symm)))

/-- **The local predicate is fibrancy of all of the categorical matching maps.** -/
theorem reedyFibrant_iff_matchMap :
    StableAdams.ArithmeticFractureSquare.Reedy.ReedyFibrant Z ↔ ∀ x : SimplexCategory, Fibration (matchMap reedy Z x) :=
  ⟨fun h x => (fibration_matchingMap_iff Z x.len).1 (h x.len),
    fun h n => (fibration_matchingMap_iff Z n).2 (h ⦋n⦌)⟩

def isTerminal_terminal_obj (y : SimplexCategory) :
    IsTerminal ((⊤_ (SimplexCategory ⥤ SSet.{u})).obj y) :=
  IsTerminal.isTerminalObj ((evaluation SimplexCategory SSet.{u}).obj y) _ terminalIsTerminal

/-- **The local predicate is categorical Reedy fibrancy of `Z ⟶ *`.** -/
theorem reedyFibrant_iff_reedyFib :
    StableAdams.ArithmeticFractureSquare.Reedy.ReedyFibrant Z ↔
      reedyFib reedy SSet.{u} (terminal.from (Z : SimplexCategory ⥤ SSet.{u})) := by
  rw [reedyFibrant_iff_matchMap]
  refine forall_congr' fun x => ?_
  exact (fibration_iff _).trans (fibration_relMatch_iff_of_isTerminal reedy
    (terminal.from (Z : SimplexCategory ⥤ SSet.{u})) isTerminal_terminal_obj x).symm

/-- `Z` as an object of the Reedy diagram category. -/
abbrev toReedy : ReedyDiagram reedy SSet.{u} := Z

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

/-- **The local predicate is fibrancy in the Reedy model structure** on cosimplicial simplicial
sets (`StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory` for `SimplexReedy.reedy`). -/
theorem reedyFibrant_iff_isFibrant :
    StableAdams.ArithmeticFractureSquare.Reedy.ReedyFibrant Z ↔ IsFibrant (toReedy Z) := by
  rw [reedyFibrant_iff_reedyFib, isFibrant_iff, HomotopicalAlgebra.fibration_iff]
  rfl

end Simplex

/-! ### The affine resolution in the categorical interface -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

/-- **Fibrant affine resolution, in the categorical Reedy interface.** For a pointed simplicial set `(X, x₀)` and any commutative
ring `R`, the cosimplicial simplicial set `C^n = A_R^{n+1} X` is Reedy fibrant in the Reedy
model structure on `ReedyDiagram SimplexReedy.reedy SSet`, and each `A_R^{n+1} X` is Kan. -/
theorem affine_resolution_reedy_fibrancy_gamma (R : Type u) [CommRing R] (X : SSet.{u})
    (x₀ : X _⦋0⦌) :
    reedyFib reedy SSet.{u} (terminal.from
        (StableAdams.ArithmeticFractureSquare.MonadResolution.resolution (StableAdams.ArithmeticFractureSquare.Affine.simplicialMonad R) X :
          SimplexCategory ⥤ SSet.{u})) ∧
    IsFibrant (toReedy
        (StableAdams.ArithmeticFractureSquare.MonadResolution.resolution (StableAdams.ArithmeticFractureSquare.Affine.simplicialMonad R) X)) ∧
    ∀ n, SSet.KanComplex
        ((StableAdams.ArithmeticFractureSquare.MonadResolution.resolution
          (StableAdams.ArithmeticFractureSquare.Affine.simplicialMonad R) X).obj ⦋n⦌) :=
  ⟨(reedyFibrant_iff_reedyFib _).1 (StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution.reedyFibrant R X x₀),
    (reedyFibrant_iff_isFibrant _).1 (StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution.reedyFibrant R X x₀),
    StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution.kanComplex R X x₀⟩

end StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy

end
