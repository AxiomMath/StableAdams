module

public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.Adjunction
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiniteDimensionalLifting
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.LiftingConnectivity
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.BoundaryExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative mapping spaces into simplicial modules

For a simplicial module `N` and `s : ℕ`, `RelMap N s` is the simplicial set whose `r`-simplices are
the maps `Δ[r] ⊗ Δ[s+1] ⟶ U N` vanishing on `Δ[r] ⊗ ∂Δ[s+1]` (a subcomplex of
`Map(Δ[s+1], U N)`); it is the fibre of the Tot-tower map `Tot_{s+1} ⟶ Tot_s` of a linear
cosimplicial simplicial set with normalized piece `N` (`Ω^{s+1}` of `N`).

* `toRelMap`, `fromRelMap`: maps `K ⟶ RelMap N s` are the maps `K ⊗ Δ[s+1] ⟶ U N` vanishing on
  `K ⊗ ∂Δ[s+1]`;
* `hasLiftingProperty_relMap`: `RelMap N s ⟶ *` lifts against `A ⟶ X` whenever `U N ⟶ *` lifts
  against the pushout-product `(X ⊗ ∂Δ[s+1]) ∪ (A ⊗ Δ[s+1]) ⟶ X ⊗ Δ[s+1]`;
* **`kanComplex_relMap`**: `RelMap N s` is a Kan complex;
* **`subsingleton_π_relMap`** (T1, vanishing form): if `H_j(N) = 0` for all `j ≤ k + s + 1`,
  then `π_k(RelMap N s, v)` is trivial at every vertex `v`.

The single-degree statement `π_k(RelMap N s) ≅ H_{k+s+1}(N)` is not proved here; the
cumulative vanishing form is what the connectivity of the Tot tower uses.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  HomotopicalAlgebra

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  SSet.modelCategoryQuillen

variable {R : Type u} [Ring R] (N : SimplicialObject (ModuleCat.{u} R)) (s : ℕ)

/-- The maps `Δ[r] ⊗ Δ[s+1] ⟶ U N` vanishing on `Δ[r] ⊗ ∂Δ[s+1]`. -/
def relMapS : (mapS Δ[s + 1] (U N)).Subcomplex where
  obj r := {y | SSet.stdSimplex.obj r.unop ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫
    (y : SSet.stdSimplex.obj r.unop ⊗ Δ[s + 1] ⟶ U N) = SSet.const (zeroV N)}
  map {r r'} f y hy := by
    let y' : SSet.stdSimplex.obj r.unop ⊗ Δ[s + 1] ⟶ U N := y
    have hy' : SSet.stdSimplex.obj r.unop ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫
        y' = SSet.const (zeroV N) := hy
    show SSet.stdSimplex.obj r'.unop ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫
      SSet.stdSimplex.map f.unop ▷ Δ[s + 1] ≫ y' = SSet.const (zeroV N)
    rw [whisker_exchange_assoc, hy', comp_const]

/-- **The relative mapping space** `Ω^{s+1} N`. -/
abbrev RelMap : SSet.{u} := (relMapS N s : SSet.{u})

variable {N s} {K : SSet.{u}}

/-- A map `K ⊗ Δ[s+1] ⟶ U N` vanishing on `K ⊗ ∂Δ[s+1]` gives `K ⟶ RelMap N s`. -/
def toRelMap (g : K ⊗ Δ[s + 1] ⟶ U N)
    (hg : K ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫ g = SSet.const (zeroV N)) :
    K ⟶ RelMap N s :=
  Subcomplex.lift (toMapS g) (by
    rintro r _ ⟨σ, rfl⟩
    change SSet.stdSimplex.obj r.unop ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫
      yonedaEquiv.symm σ ▷ Δ[s + 1] ≫ g = SSet.const (zeroV N)
    rw [whisker_exchange_assoc, hg, comp_const])

lemma toRelMap_ι (g : K ⊗ Δ[s + 1] ⟶ U N)
    (hg : K ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫ g = SSet.const (zeroV N)) :
    toRelMap g hg ≫ (relMapS N s).ι = toMapS g := rfl

/-- A map `K ⟶ RelMap N s` gives `K ⊗ Δ[s+1] ⟶ U N`. -/
abbrev fromRelMap (ψ : K ⟶ RelMap N s) : K ⊗ Δ[s + 1] ⟶ U N :=
  fromMapS (ψ ≫ (relMapS N s).ι)

lemma fromRelMap_vanish (ψ : K ⟶ RelMap N s) :
    K ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫ fromRelMap ψ =
      SSet.const (zeroV N) := by
  ext k z
  have h := (ψ.app k z.1).2
  change SSet.stdSimplex.obj k.unop ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫
    ((ψ.app k z.1).1 : SSet.stdSimplex.obj k.unop ⊗ Δ[s + 1] ⟶ U N) =
      SSet.const (zeroV N) at h
  exact congrArg (fun g => g.app k (idSimp k, z.2)) h

/-- **Lifting for the relative mapping space**: `RelMap N s ⟶ *` lifts against `A.ι` whenever
`U N ⟶ *` lifts against the pushout-product inclusion `A.unionProd ∂Δ[s+1]`. -/
theorem hasLiftingProperty_relMap {X : SSet.{u}} (A : X.Subcomplex)
    (h : HasLiftingProperty (A.unionProd (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex)).ι
      (terminal.from (U N))) :
    HasLiftingProperty A.ι (terminal.from (RelMap N s)) := by
  refine ⟨fun {t b} sq => ?_⟩
  let T := fromRelMap t
  have hT := fromRelMap_vanish t
  have PU := Subcomplex.unionProd.isPushout A (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex)
  let d := PU.desc (SSet.const (zeroV N)) T (by rw [comp_const, hT])
  have sqU : CommSq d (A.unionProd (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex)).ι
      (terminal.from (U N)) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let Y := sqU.lift
  have hY₁ : X ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫ Y = SSet.const (zeroV N) := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, sqU.fac_left, PU.inl_desc]
  have hY₂ : A.ι ▷ Δ[s + 1] ≫ Y = T := by
    rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sqU.fac_left, PU.inr_desc]
  refine ⟨⟨{ l := toRelMap Y hY₁, fac_left := ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
  rw [← cancel_mono (relMapS N s).ι, Category.assoc, toRelMap_ι]
  apply fromMapS_injective
  rw [fromMapS_comp_left, fromMapS_toMapS, hY₂]

/-- **`RelMap N s` is a Kan complex.** -/
theorem kanComplex_relMap : KanComplex (RelMap N s) :=
  kanComplex_of_hornFilling _ fun m k => by
    have : Fibration (terminal.from (U N)) := (isFibrant_iff _).1 inferInstance
    have ha := prodStdSimplex.anodyneExtensions_unionProd_ι.{u} k (s + 1)
    have := ha _ (mem_fibrations (terminal.from (U N)))
    exact hasLiftingProperty_relMap _ this

/-- `RelMap N s ⟶ *` lifts against `∂Δ[d]` when `H_j(N) = 0` for `j < d + s + 1`. -/
theorem hasLiftingProperty_boundary_relMap (d : ℕ)
    (hN : ∀ j, j + 1 ≤ d + (s + 1) → Subsingleton ((moore N).homology j)) :
    HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι (terminal.from (RelMap N s)) :=
  hasLiftingProperty_relMap _ (hasLiftingProperty_of_mono_of_hasDimensionLE _ (d + (s + 1)) _
    fun e he => hasLiftingProperty_boundary_U e fun j hj => hN j (by omega))

lemma subsingleton_π_stdSimplex_zero (k : ℕ) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Subsingleton (KanCx.π (Δ[0] : SSet.{u}) k x) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := KanCx.π.mk_surjective a
  obtain ⟨q, rfl⟩ := KanCx.π.mk_surjective b
  have : p = q := by
    ext : 1
    exact (stdSimplex.isTerminalObj₀.{u}).hom_ext _ _
  rw [this]

/-- **(T1, vanishing form)** If `H_j(N) = 0` for every `j ≤ k + s + 1`, then the homotopy set
`π_k(RelMap N s, v)` is trivial at every vertex `v`. -/
theorem subsingleton_π_relMap (k : ℕ)
    (hN : ∀ j ≤ k + s + 1, Subsingleton ((moore N).homology j)) (v : (RelMap N s) _⦋0⦌) :
    letI := kanComplex_relMap (N := N) (s := s)
    Subsingleton (KanCx.π (RelMap N s) k v) := by
  let _ := kanComplex_relMap (N := N) (s := s)
  let p : RelMap N s ⟶ Δ[0] :=
    terminal.from (RelMap N s) ≫ (terminalIsoIsTerminal (stdSimplex.isTerminalObj₀.{u})).hom
  have hp : HasLiftingProperty (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι p := by
    have h := hasLiftingProperty_boundary_relMap (N := N) (s := s) (k + 1)
      fun j hj => hN j (by omega)
    infer_instance
  have hinj := mapπ_injective_of_hasLiftingProperty p k hp v
  have := subsingleton_π_stdSimplex_zero.{u} k (p.app _ v)
  exact ⟨fun a b => hinj (Subsingleton.elim _ _)⟩

end StableAdams.ArithmeticFractureSquare.BKCompleteness
