module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.BottomHomologyIso
public import StableAdams.Topology.Grassmannian.Infinite
public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryRankGrading
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.DegreeZero
import StableAdams.AlgebraicTopology.KTheory.Telescope.TrivialPlane
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroupProduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank `KGeom ⟶ Γ(ℕ)` is bijective on `π₀`

* `IsPiZeroBij φ`: `φ` is bijective on connected components of every `B(X)`; stable under shifts;
* `nablaZeroIso`: `∇(B)₀ ≅ B(𝟏)`; **`isIso_redHomology_of_isPiZeroBij`**: a `π₀`-bijective Γ-map induces
  isomorphisms `H̃ₙ(∇(B)ₙ; R) ≅ H̃ₙ(∇(B')ₙ; R)` for **every** `n` (level-`0` start of the shift induction,
  `isIso_redHomology_nablaLevelMap_of_zero`);
* **`isPiZeroBij_rankHom`**: the actual rank `KGeom ⟶ Γ(ℕ)` is `π₀`-bijective: `KGeom(𝟏) ≅ Σₙ singBar U(n)`
  (`kgeomOneIso`) with the summand index equal to the rank (`rank_kgeomOne`), every bar has a single vertex
  (`subsingleton_singBar_zero`), and the Segal bijections of the special Γ-spaces `KGeom`, `Γ(ℕ)` transport this
  to every `𝐧`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.KGeom

section Class

universe u

/-- Bijectivity on connected components of every `B(X)`. -/
def IsPiZeroBij {B B' : GammaSpace.{u}} (φ : B ⟶ B') : Prop :=
  ∀ X : FinPt, Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (φ.hom.app X)))

theorem IsPiZeroBij.shift {B B' : GammaSpace.{u}} (φ : B ⟶ B') (a : SimplexCategoryᵒᵖ) (h : IsPiZeroBij φ) :
    IsPiZeroBij (gammaShiftHom φ a) := fun X => h _

theorem bijective_mapπ₀_iso {X Y : SSet.{u}} (e : X ≅ Y) : Function.Bijective (SSet.mapπ₀ e.hom) := by
  refine Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ e.inv, fun x => ?_, fun y => ?_⟩
  · rw [← SSet.mapπ₀_comp_apply, e.hom_inv_id, SSet.mapπ₀_id_apply]
  · rw [← SSet.mapπ₀_comp_apply, e.inv_hom_id, SSet.mapπ₀_id_apply]

/-- `∇(B)₀ ≅ B(𝟏)`. -/
def nablaZeroIso (B : GammaSpace.{u}) : B.nablaLevel 0 ≅ B.obj.obj (FinPt.of 1) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {K L} θ => by
    change (B.obj.map (𝟙 (FinPt.of 1))).app K ≫ ((B.obj.obj (FinPt.of 1)).map θ) ≫ 𝟙 _ =
      𝟙 _ ≫ (B.obj.obj (FinPt.of 1)).map θ
    rw [B.obj.map_id]
    simp)

theorem nablaZeroIso_square {B B' : GammaSpace.{u}} (φ : B ⟶ B') :
    (nablaZeroIso B).hom ≫ φ.hom.app (FinPt.of 1) = GammaSpace.nablaLevelMap φ 0 ≫ (nablaZeroIso B').hom := by
  refine NatTrans.ext (funext fun K => ?_)
  change 𝟙 _ ≫ (φ.hom.app (FinPt.of 1)).app K = (φ.hom.app (FinPt.of 1)).app K ≫ 𝟙 _
  simp

theorem bijective_mapπ₀_nablaLevelMap_zero {B B' : GammaSpace.{u}} (φ : B ⟶ B') (h : IsPiZeroBij φ) :
    Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ 0))) := by
  have hsq := congrArg (fun f => SSet.mapπ₀ (PtSSet.toSSet.map f)) (nablaZeroIso_square φ)
  simp only [Functor.map_comp] at hsq
  have hc : SSet.mapπ₀ (PtSSet.toSSet.map (nablaZeroIso B').hom) ∘
      SSet.mapπ₀ (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ 0)) =
      SSet.mapπ₀ (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) ∘
        SSet.mapπ₀ (PtSSet.toSSet.map (nablaZeroIso B).hom) := by
    funext x
    simp only [Function.comp_apply, ← SSet.mapπ₀_comp_apply]
    rw [hsq]
  have hl := bijective_mapπ₀_iso (PtSSet.toSSet.mapIso (nablaZeroIso B'))
  have hr := bijective_mapπ₀_iso (PtSSet.toSSet.mapIso (nablaZeroIso B))
  refine (Function.Bijective.of_comp_iff' hl _).1 ?_
  change Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (nablaZeroIso B').hom) ∘
    SSet.mapπ₀ (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ 0)))
  rw [hc]
  exact (h _).comp hr

/-- **`π₀`-bijective Γ-maps induce isomorphisms on `H̃ₙ(∇(B)ₙ; R)` for every `n`.** -/
theorem isIso_redHomology_of_isPiZeroBij (R : ModuleCat.{u} ℤ) (n : ℕ) {B B' : GammaSpace.{u}} (φ : B ⟶ B')
    (h : IsPiZeroBij φ) :
    IsIso (homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ n)) n) :=
  isIso_redHomology_nablaLevelMap_of_zero R (fun φ => IsPiZeroBij φ) (fun φ a h => h.shift φ a)
    (fun φ h => isIso_redHomology_zero_of_bijective_π₀ _ (bijective_mapπ₀_nablaLevelMap_zero φ h)) n φ h

end Class

section Rank

instance subsingleton_singBar_zero (n : ℕ) : Subsingleton ((singBar (UG (Fin n))).obj (op ⦋0⦌)) := by
  constructor
  intro a b
  apply (barEvalG (UG (Fin n)) (op ⦋0⦌)).injective
  ext t
  exact barLevel_ext _ _ (Subsingleton.elim _ _)

/-- The rank of a vertex of `KGeom(𝟏)`. -/
abbrev rankV (x : (KGeom.obj.obj (FinPt.of 1)).obj (op ⦋0⦌)) : Vec ℕ (FinPt.of 1) :=
  ((rankHom.hom.app (FinPt.of 1)).app (op ⦋0⦌)).toFun x

theorem rankV_injective : Function.Injective rankV := by
  intro x y h
  have hx := rank_kgeomOne x
  have hy := rank_kgeomOne y
  have hidx : (kgeomOneIso.hom.app (op ⦋0⦌) x).1 = (kgeomOneIso.hom.app (op ⦋0⦌) y).1 := by
    rw [← hx, ← hy]
    exact congrArg (fun v : Vec ℕ (FinPt.of 1) => v.1 1) h
  have key : ∀ p q : (Σ n, (singBar (UG (Fin n))).obj (op ⦋0⦌)), p.1 = q.1 → p = q := by
    rintro ⟨i, p⟩ ⟨j, q⟩ hij
    obtain rfl : i = j := hij
    rw [Subsingleton.elim p q]
  have heq : kgeomOneIso.hom.app (op ⦋0⦌) x = kgeomOneIso.hom.app (op ⦋0⦌) y := key _ _ hidx
  exact (mono_iff_injective (kgeomOneIso.hom.app (op ⦋0⦌))).1 inferInstance heq

theorem rankV_surjective : Function.Surjective rankV := by
  intro v
  exact ⟨kgPt (v.1 1) 0, MonoidGamma.vec_one_ext (M := ℕ) (a := rankV (kgPt (v.1 1) 0)) (b := v) (rank_kgPt (v.1 1) 0)⟩

theorem eq_of_π₀_mk_natGamma (X : FinPt) {a b : (natGammaSpace.obj.obj X).obj (op ⦋0⦌)}
    (h : SSet.π₀.mk (X := PtSSet.toSSet.obj (natGammaSpace.obj.obj X)) a = SSet.π₀.mk b) : a = b := by
  have h' := (SSet.π₀.mk_eq_mk_iff (X := PtSSet.toSSet.obj (natGammaSpace.obj.obj X)) a b).1 h
  clear h
  induction h' with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    exact e.src_eq.symm.trans e.tgt_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem bijective_mapπ₀_rankHom_one :
    Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app (FinPt.of 1)))) := by
  constructor
  · intro a b h
    induction a using SSet.π₀.rec with | mk x => ?_
    induction b using SSet.π₀.rec with | mk y => ?_
    have := eq_of_π₀_mk_natGamma (FinPt.of 1) h
    rw [rankV_injective this]
  · intro c
    induction c using SSet.π₀.rec with | mk v => ?_
    obtain ⟨x, hx⟩ := rankV_surjective v
    exact ⟨SSet.π₀.mk x, congrArg SSet.π₀.mk hx⟩

theorem piZeroSegal_rankHom (n : ℕ) (a : (KGeom.level n).π₀) :
    natGammaSpace.piZeroSegal n (SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app (FinPt.of n))) a) =
      fun i => SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app (FinPt.of 1))) (KGeom.piZeroSegal n a i) := by
  funext i
  induction a using SSet.π₀.rec with | mk x => ?_
  have hn := congrArg (fun f => (f.app (op ⦋0⦌)).toFun x) (rankHom.hom.naturality (FinPt.proj n i))
  exact congrArg SSet.π₀.mk hn.symm

/-- **The actual rank is bijective on components of every `KGeom(𝐧)`.** -/
theorem isPiZeroBij_rankHom : IsPiZeroBij rankHom := by
  intro X
  change Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app (FinPt.of X.n))))
  have hS := GammaSpace.piZeroSegal_bijective KGeom_isSpecial X.n
  have hS' := GammaSpace.piZeroSegal_bijective natGammaSpace_isSpecial X.n
  refine (Function.Bijective.of_comp_iff' hS' _).1 ?_
  have : natGammaSpace.piZeroSegal X.n ∘ SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app (FinPt.of X.n))) =
      (fun g i => SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app (FinPt.of 1))) (g i)) ∘
        KGeom.piZeroSegal X.n := funext (piZeroSegal_rankHom X.n)
  rw [this]
  refine Function.Bijective.comp ?_ hS
  have hb := bijective_mapπ₀_rankHom_one
  exact (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hb).bijective

end Rank

end StableAdams.ConnectiveComplexKTheory.HZ
