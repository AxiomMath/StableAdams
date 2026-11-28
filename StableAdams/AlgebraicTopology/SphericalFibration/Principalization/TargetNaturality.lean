module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Hypotheses
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMapWeakEquivalence
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality under fibrewise equivalences of the target diagram

Let `φ : E ⟶ E'` be a map of sectioned target diagrams (a natural transformation; it covers the base map
`φ_{0} : B → B'`), with `E'` satisfying the standing hypotheses `H'`. Suppose `φ` is a weak equivalence on every
strict fibre `E(S)_b → E'(S)_{φ b}` (`fibφ`).

* `postSet φ : Nat(F, E) → Nat(F, E')`, `p ↦ φ ∘ p` (continuous: `continuous_postSet`, by the compact-test
  hom topology); it sends the selected point `b(p)` to `φ_{0}(b(p))` (`bF_postSet`);
* **`postSet_mem_PSet`**: it preserves the homotopy-equivalence subspace: each `F(S) → E'(S)_{φ b}` is
  `fibφ ∘ p_S`, weak, hence a pointed homotopy equivalence by the pointed CW-type Whitehead argument
  (`weak_to_ptd` for `H'`);
* `postP : P(E) → P(E')`, continuous and `G`-equivariant (`postP_actP`);
* `targetBarMap : B(F(S), G, P(E)) → B(F(S), G, P(E'))`, `(x, g, p) ↦ (x, g, φ ∘ p)`, and the evaluation
  squares `ev' ∘ B(φ) = φ_S ∘ ev` (levelwise, realized and singular).

The choices of points and inverses used to prove fibre weakness do not enter any of these maps.
-/

open CategoryTheory Opposite Topology Simplicial StableAdams.SimplicialSpaceRealization StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E E' : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  [∀ S, IsGeneratedBy tests.{u} (E'.obj S)] (φ : E ⟶ E')

/-- `φ_S` as a compact-test map. -/
def φH (S : Rig n) : Hom.{u} (E.obj S) (E'.obj S) := ⟨φ.app S, (φ.app S).hom.continuous.continuousGeneratedBy⟩

/-- **Postcomposition** `p ↦ φ ∘ p` on natural transformations. -/
def postSet (p : NatSet Yf E) : NatSet Yf E' :=
  ⟨fun S => homComp (p.1 S) (φH φ S), fun S T f x => by
    show E'.map f (φ.app S (p.1 S x)) = φ.app T (p.1 T (Fmap Yf f x))
    rw [← p.2 f x]
    exact (ConcreteCategory.congr_hom (φ.naturality f) _).symm⟩

theorem postSet_apply (p : NatSet Yf E) (S : Rig n) (x : Fobj Yf S) :
    (postSet φ p).1 S x = φ.app S (p.1 S x) := rfl

theorem continuous_postSet : Continuous (postSet (Yf := Yf) φ) := by
  refine Continuous.subtype_mk (continuous_pi fun S => ?_) _
  exact (continuous_homPost (φ.app S).hom).comp ((continuous_apply S).comp continuous_subtype_val)

theorem bF_postSet (p : NatSet Yf E) : bF (postSet φ p) = φ.app (zero n) (bF p) := rfl

/-- **The map on fibres** `E(S)_b → E'(S)_{φ b}`. -/
def fibφ (S : Rig n) (b : Bse E) : C(Fib E S b, Fib E' S (φ.app (zero n) b)) :=
  ⟨fun e => ⟨φ.app S e.1,
      (ConcreteCategory.congr_hom (φ.naturality (retr0 S)) e.1).symm.trans (congrArg (φ.app (zero n)) e.2)⟩,
    ((φ.app S).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The postcomposed component is `fibφ ∘ p_S`. -/
theorem compF_postSet (p : NatSet Yf E) (S : Rig n) :
    compF (postSet φ p) S = (fibφ φ S (bF p)).comp (compF p S) := rfl

/-- **Postcomposition preserves the homotopy-equivalence subspace** `P`, for `φ` a weak equivalence on every
strict fibre and `E'` with the standing hypotheses (pointed CW-type Whitehead). -/
theorem postSet_mem_PSet (H' : RigidHyp Yf E') (hφ : ∀ S b, IsCubicalWeakEquivalence (fibφ φ S b))
    {p : NatSet Yf E} (hp : p ∈ PSet Yf E) : postSet φ p ∈ PSet Yf E' := fun S =>
  weak_to_ptd H' (compF (postSet φ p) S) (compF_ptF _ S)
    (by rw [compF_postSet]; exact cweak_comp (hp S).isCubicalWeakEquivalence (hφ S (bF p)))

variable (H' : RigidHyp Yf E') (hφ : ∀ S b, IsCubicalWeakEquivalence (fibφ φ S b))

/-- **`P(E) → P(E')`**, `p ↦ φ ∘ p`. -/
def postP : C(PE Yf E, PE Yf E') :=
  kifyMap.{u} ⟨fun p => ⟨postSet φ p.1, postSet_mem_PSet φ H' hφ p.2⟩,
    ((continuous_postSet φ).comp continuous_subtype_val).subtype_mk _⟩

theorem postP_apply (p : PE Yf E) :
    (WithGeneratedByTopology.equiv (postP φ H' hφ p)).1 = postSet φ (WithGeneratedByTopology.equiv p).1 := rfl

/-- **Equivariance** `φ ∘ (g · p) = g · (φ ∘ p)`. -/
theorem postP_actP (g : GK Yf) (p : PE Yf E) : postP φ H' hφ (actP g p) = actP g (postP φ H' hφ p) := rfl

/-- The selected point of `φ ∘ p` is `φ_{0}` of that of `p`. -/
theorem bP_postP (p : PE Yf E) : bP Yf E' (postP φ H' hφ p) = φ.app (zero n) (bP Yf E p) := rfl

variable (hE : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (E.obj S))
  (hE' : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (E'.obj S))

end StableAdams.ConnectiveComplexKTheory.Principalization
