module

public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.TelescopeAcyclic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict two-sided bar of a simplicial monoid action

Universe `0`, integral coefficients.

* **`quasiIso_of_weak`**: a weak equivalence of simplicial sets is an integral quasi-isomorphism (through the
  unit `K → Sing |K|` and `isIso_homologyMap_of_kanW`); `acyclic_of_wcontr`;
* `SAct`: a simplicial monoid `M : Δᵒᵖ ⥤ MonCat` acting degreewise and naturally on a simplicial set `X`;
* `ActCat A n`: the action category in degree `n` (objects `X_n`, arrows `x ⟶ a • x`); `actCatF A : Δᵒᵖ ⥤ Cat`;
* **`barB A`**: the two-sided bar `(p, n) ↦ N_p(ActCat A n)`, outer index the bar degree `p`; its row `p` is the
  simplicial set of `p`-strings `x → a₁x → ⋯`;
* **`acyclic_diag_barB_self`**: for the action of `M` on itself by left multiplication, every `ActCat` has the
  initial object `1`, so `diag (barB)` is integrally acyclic.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.TelAcyc

/-! ### Weak equivalences are integral quasi-isomorphisms -/

/-- **A weak equivalence is an integral quasi-isomorphism.** -/
theorem quasiIso_of_weak {K L : SSet.{0}} (f : K ⟶ L) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    QuasiIso (SSet.chainComplexMap f Zc) := by
  have hW : StableAdams.GammaSpaceHomotopyTheory.KanW (TopCat.toSSet.map (SSet.toTop.map f)) := (StableAdams.GammaSpaceHomotopyTheory.kanW_sing_iff _).2 hf
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h2 := Connectivity.isIso_homologyMap_of_kanW Zc _ hW n
  have u1 := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ K n
  have u2 := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ L n
  have sq := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.chainComplexMap_unit_naturality ℤ f)
  simp only [HomologicalComplex.homologyMap_comp] at sq
  have : IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap f Zc) n ≫
      HomologicalComplex.homologyMap (SSet.chainComplexMap (sSetTopAdj.unit.app L) Zc) n) := by
    erw [sq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ u1 h2
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ u2 this

theorem acyclic_of_wcontr {K : SSet.{0}} (h : WContr K) : Acyclic K := quasiIso_of_weak _ h

/-! ### Simplicial monoid actions and their action categories -/

/-- A simplicial monoid acting degreewise and naturally on a simplicial set. -/
structure SAct where
  M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}
  X : SSet.{0}
  act : ∀ n, M.obj n → X.obj n → X.obj n
  one_act : ∀ n x, act n 1 x = x
  mul_act : ∀ n a b x, act n (a * b) x = act n a (act n b x)
  nat : ∀ {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (a : M.obj n) (x : X.obj n),
    X.map θ (act n a x) = act n' (M.map θ a) (X.map θ x)

variable (A : SAct)

/-- **The action category** in degree `n`. -/
abbrev ActCat (_n : SimplexCategoryᵒᵖ) : Type := A.X.obj _n

instance (n : SimplexCategoryᵒᵖ) : SmallCategory (ActCat A n) where
  Hom x y := {a : A.M.obj n // A.act n a x = y}
  id x := ⟨1, A.one_act n x⟩
  comp f g := ⟨g.1 * f.1, by rw [A.mul_act, f.2, g.2]⟩
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _).symm

lemma eqToHom_val {n : SimplexCategoryᵒᵖ} {x y : ActCat A n} (h : x = y) :
    (eqToHom h : x ⟶ y).1 = 1 := by subst h; rfl

lemma comp_val {n : SimplexCategoryᵒᵖ} {x y z : ActCat A n} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = g.1 * f.1 := rfl

/-- The functor of action categories induced by a simplicial operator. -/
def actMap {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') : ActCat A n ⥤ ActCat A n' where
  obj x := A.X.map θ x
  map {x y} f := ⟨A.M.map θ f.1, by rw [← A.nat, f.2]⟩
  map_id x := Subtype.ext (map_one (A.M.map θ).hom)
  map_comp f g := Subtype.ext (map_mul (A.M.map θ).hom _ _)

/-- **The action categories as a simplicial category.** -/
def actCatF : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj n := Cat.of (ActCat A n)
  map θ := (actMap A θ).toCatHom
  map_id n := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · change A.X.map (𝟙 n) x = x
      rw [A.X.map_id]; rfl
    · apply Subtype.ext
      rw [comp_val, comp_val, eqToHom_val, eqToHom_val, one_mul, mul_one]
      change A.M.map (𝟙 n) f.1 = f.1
      rw [A.M.map_id]; rfl
  map_comp θ θ' := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · change A.X.map (θ ≫ θ') x = A.X.map θ' (A.X.map θ x)
      rw [A.X.map_comp]; rfl
    · apply Subtype.ext
      rw [comp_val, comp_val, eqToHom_val, eqToHom_val, one_mul, mul_one]
      change A.M.map (θ ≫ θ') f.1 = A.M.map θ' (A.M.map θ f.1)
      rw [A.M.map_comp]; rfl

/-- The bar, outer index the action degree `n`. -/
def barN : SimplexCategoryᵒᵖ ⥤ SSet.{0} := actCatF A ⋙ nerveFunctor

/-- **The two-sided bar** `(p, n) ↦ N_p(ActCat A n)`, outer index the bar degree. -/
def barB : BisimpSet := (barN A).flip

/-- The diagonals of `barB` and `barN` agree. -/
def diagFlipIso : diagSSet (barB A) ≅ diagSSet (barN A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {K L} θ => by
    simp only [Iso.refl_hom]
    exact (((barN A).map θ).naturality θ).symm)

/-! ### Equivariant maps -/

/-- An equivariant map of simplicial monoid actions. -/
structure SActHom (A B : SAct) where
  φ : A.M ⟶ B.M
  g : A.X ⟶ B.X
  equiv : ∀ n a x, g.app n (A.act n a x) = B.act n (φ.app n a) (g.app n x)

variable {A} {B : SAct}

/-- The functor of action categories in degree `n`. -/
def actFun (h : SActHom A B) (n : SimplexCategoryᵒᵖ) : ActCat A n ⥤ ActCat B n where
  obj x := h.g.app n x
  map {x y} f := ⟨h.φ.app n f.1, by rw [← h.equiv, f.2]⟩
  map_id _ := Subtype.ext (map_one (h.φ.app n).hom)
  map_comp _ _ := Subtype.ext (map_mul (h.φ.app n).hom _ _)

/-- The map of action categories, natural in the degree. -/
def actNat (h : SActHom A B) : actCatF A ⟶ actCatF B where
  app n := (actFun h n).toCatHom
  naturality n n' θ := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · change h.g.app n' (A.X.map θ x) = B.X.map θ (h.g.app n x)
      exact ConcreteCategory.congr_hom (h.g.naturality θ) x
    · apply Subtype.ext
      erw [comp_val (A := B), comp_val (A := B), eqToHom_val (A := B), eqToHom_val (A := B), one_mul, mul_one]
      change h.φ.app n' (A.M.map θ f.1) = B.M.map θ (h.φ.app n f.1)
      exact ConcreteCategory.congr_hom (h.φ.naturality θ) f.1

/-- **The induced map of bars.** -/
def barMap (h : SActHom A B) : barB A ⟶ barB B :=
  (flipFunctor _ _ _).map (Functor.whiskerRight (actNat h) nerveFunctor)

variable (A)

/-! ### The bar of `M` acting on itself -/

/-- `M` acting on itself by left multiplication. -/
def selfAct (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) : SAct where
  M := M
  X := M ⋙ forget MonCat
  act n a x := a * (show M.obj n from x)
  one_act n x := one_mul (show M.obj n from x)
  mul_act n a b x := mul_assoc a b (show M.obj n from x)
  nat θ a _ := map_mul (M.map θ).hom a _

/-- `1` is initial in the action category of left multiplication. -/
def isInitial_one (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) (n : SimplexCategoryᵒᵖ) :
    IsInitial (C := ActCat (selfAct M) n) (show ActCat (selfAct M) n from (1 : M.obj n)) :=
  IsInitial.ofUniqueHom (fun y => ⟨show M.obj n from y, mul_one (show M.obj n from y)⟩)
    (fun y f => Subtype.ext (by
      have h := f.2
      change (show M.obj n from f.1) * (1 : M.obj n) = (show M.obj n from y) at h
      rw [mul_one] at h
      exact h))

/-- The map of the self bar to the point (outer index the action degree). -/
def barNToPt (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) : barN (selfAct M) ⟶ (Functor.const _).obj (Δ[0] : SSet.{0}) where
  app _ := toPt _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **The bar of `M` acting on itself is integrally acyclic.** -/
theorem acyclic_diag_barB_self (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) : Acyclic (diagSSet (barB (selfAct M))) := by
  have hcol : ∀ p : ℕ, QuasiIso (SSet.chainComplexMap ((barNToPt M).app (op ⦋p⦌)) Zc) := fun p =>
    acyclic_of_wcontr (toPoint_weak_of_initial (isInitial_one M (op ⦋p⦌)))
  have hd := HZ.ConeBar.quasiIso_diagSSetMap_cols _ hcol
  have hpt : Acyclic (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0}))) := by
    have hZ : ∀ K : SimplexCategoryᵒᵖ, Subsingleton ((Δ[0] : SSet.{0}).obj K) := fun _ =>
      ⟨fun a b => SSet.stdSimplex.objEquiv.injective (by
        rw [SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv a),
          SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv b)])⟩
    have : IsIso (toPt (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})))) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro K
      rw [isIso_iff_bijective]
      have := hZ K
      exact ⟨fun a b _ => Subsingleton.elim (α := (Δ[0] : SSet.{0}).obj K) a b,
        fun b => ⟨b, Subsingleton.elim (α := (Δ[0] : SSet.{0}).obj K) _ _⟩⟩
    unfold Acyclic; infer_instance
  have hN : Acyclic (diagSSet (barN (selfAct M))) := acyclic_of_comp' _ hd hpt
  exact acyclic_of_comp' (diagFlipIso (selfAct M)).hom inferInstance hN

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar
