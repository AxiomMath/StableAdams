module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.FiniteProduct
public import Mathlib.Algebra.Ring.BooleanRing
public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarHomology
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Algebra.Homology.BarComplex.TorsionAcyclic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Acyclic homogeneous bars and products

For a commutative ring `R` and an abelian group `A`, `HCAcyclic R A` says that the homogeneous bar complex
`HC R A` (the chains of the homogeneous bar model `B A` of `K(A, 1)`) has vanishing homology in every positive
degree.

* `isConnected_B`: `B A` has a single vertex;
* `chainQI_τ_iff`: `A` is acyclic iff the bar map `τ_A : B A ⟶ B 0` of the zero homomorphism is a
  quasi-isomorphism on `R`-chains (degree zero through the natural augmentation);
* `prodCmp`, `isIso_prodCmp`: `B (A × A') ≅ B A × B A'` (the bar maps of the projections);
* **`HCAcyclic.prod`**: a product of acyclic groups is acyclic (`Bar.chainQI_prodMap`);
* `HCAcyclic.of_addEquiv`, `HCAcyclic.of_torsion`, `HCAcyclic.pi`: invariance under isomorphisms,
  torsion groups of `R`-invertible exponents, finite products indexed by `Fin n` (the empty product
  included).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

open StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.Bar

variable (R : Type u) [CommRing R]

/-- **Acyclicity of `K(A, 1)` with coefficients in `R`**: positive-degree homology of `HC R A` vanishes. -/
def HCAcyclic (A : Type u) [AddCommGroup A] : Prop := ∀ q : ℕ, IsZero ((HC R A).homology (q + 1))

variable {R}

section Basic

variable (A : Type u) [AddCommGroup A]

instance isConnected_B : (B A).IsConnected :=
  (SSet.isConnected_iff _).2 ⟨⟨fun a b => by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    rw [Subsingleton.elim x y]⟩, ⟨default⟩⟩

/-- The bar map of the zero homomorphism to the trivial group. -/
abbrev τ : B A ⟶ B PUnit.{u + 1} := BMap (0 : A →+ PUnit.{u + 1})

theorem isZero_homology_iff (q : ℕ) :
    IsZero ((HC R A).homology q) ↔ IsZero ((B A).homology (ModuleCat.of R R) q) :=
  ⟨fun h => h.of_iso (HomologicalComplex.homologyMapIso (freeChainIso R (B A)) q).symm,
    fun h => h.of_iso (HomologicalComplex.homologyMapIso (freeChainIso R (B A)) q)⟩

theorem HCAcyclic.of_torsion (htors : ∀ a : A, ∃ n : ℕ, n • a = 0 ∧ IsUnit (n : R)) : HCAcyclic R A :=
  fun q => STorsionEM.isZero_homology_succ_of_torsion R htors q

theorem HCAcyclic.punit : HCAcyclic R PUnit.{u + 1} :=
  HCAcyclic.of_torsion _ fun _ => ⟨1, Subsingleton.elim _ _, by simp⟩

/-- **Acyclicity is the quasi-isomorphism of the bar map to the point.** -/
theorem chainQI_τ_iff : ChainQI R (τ A) ↔ HCAcyclic R A := by
  constructor
  · intro h q
    have hq : IsIso (SSet.homologyMap (τ A) (ModuleCat.of R R) (q + 1)) :=
      (quasiIsoAt_iff_isIso_homologyMap _ (q + 1)).1 (h.quasiIsoAt (q + 1))
    have h0 : IsZero ((B PUnit.{u + 1}).homology (ModuleCat.of R R) (q + 1)) :=
      (isZero_homology_iff (R := R) _ _).1 (HCAcyclic.punit q)
    exact (isZero_homology_iff (R := R) _ _).2
      (h0.of_iso (asIso (SSet.homologyMap (τ A) (ModuleCat.of R R) (q + 1))))
  · intro h
    refine (quasiIso_iff _).2 fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 ?_
    rcases n with _ | q
    · have e := SSet.homologyMap_homology₀ε (ModuleCat.of R R) (τ A)
      have : SSet.homologyMap (τ A) (ModuleCat.of R R) 0 =
          (B A).homology₀ε (ModuleCat.of R R) ≫ inv ((B PUnit.{u + 1}).homology₀ε (ModuleCat.of R R)) := by
        rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      change IsIso (SSet.homologyMap (τ A) (ModuleCat.of R R) 0)
      rw [this]
      infer_instance
    · have h1 := (isZero_homology_iff (R := R) _ _).1 (h q)
      have h2 := (isZero_homology_iff (R := R) _ _).1 (HCAcyclic.punit (R := R) q)
      change IsIso (SSet.homologyMap (τ A) (ModuleCat.of R R) (q + 1))
      rw [h1.eq_of_src (SSet.homologyMap (τ A) (ModuleCat.of R R) (q + 1)) (h1.iso h2).hom]
      infer_instance

end Basic

section Iso

variable {A A' : Type u} [AddCommGroup A] [AddCommGroup A']

theorem HCAcyclic.of_addEquiv (e : A ≃+ A') (h : HCAcyclic R A) : HCAcyclic R A' := fun q => by
  have i : HC R A ≅ HC R A' :=
    { hom := HCMap R e.toAddMonoidHom
      inv := HCMap R e.symm.toAddMonoidHom
      hom_inv_id := by
        rw [← HCMap_comp, ← HCMap_id]
        congr 1; ext a; simp
      inv_hom_id := by
        rw [← HCMap_comp, ← HCMap_id]
        congr 1; ext a; simp }
  exact (h q).of_iso (HomologicalComplex.homologyMapIso i (q + 1)).symm

end Iso

section Prod

variable (A A' : Type u) [AddCommGroup A] [AddCommGroup A']

/-- `B (A × A') ⟶ B A × B A'`: the bar maps of the two projections. -/
def prodCmp : B (A × A') ⟶ prodSSet (B A) (B A') where
  app n := TypeCat.ofHom fun z =>
    ((BMap (AddMonoidHom.fst A A')).app n z, (BMap (AddMonoidHom.snd A A')).app n z)
  naturality m n g := by
    ext z
    all_goals (obtain ⟨x, rfl⟩ := quot_surjective m z; rfl)

theorem bijective_prodCmp (n : SimplexCategoryᵒᵖ) : Function.Bijective ((prodCmp A A').app n) := by
  constructor
  · intro z₁ z₂ h
    obtain ⟨x₁, rfl⟩ := quot_surjective n z₁
    obtain ⟨x₂, rfl⟩ := quot_surjective n z₂
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change (quot A).app n (Prod.fst ∘ x₁) = (quot A).app n (Prod.fst ∘ x₂) at h1
    change (quot A').app n (Prod.snd ∘ x₁) = (quot A').app n (Prod.snd ∘ x₂) at h2
    obtain ⟨a, ha⟩ := (quot_eq_iff _ _).1 h1
    obtain ⟨a', ha'⟩ := (quot_eq_iff _ _).1 h2
    refine (quot_eq_iff _ _).2 ⟨(a, a'), funext fun i => Prod.ext ?_ ?_⟩
    · exact congrFun ha i
    · exact congrFun ha' i
  · rintro ⟨z, z'⟩
    obtain ⟨y, rfl⟩ := quot_surjective n z
    obtain ⟨y', rfl⟩ := quot_surjective n z'
    exact ⟨(quot (A × A')).app n (fun i => (y i, y' i)), rfl⟩

instance isIso_prodCmp : IsIso (prodCmp A A') := by
  have : ∀ n, IsIso ((prodCmp A A').app n) := fun n =>
    (isIso_iff_bijective _).2 (bijective_prodCmp A A' n)
  exact NatIso.isIso_of_isIso_app _

theorem prodCmp_τ : BMap ((0 : A →+ PUnit.{u + 1}).prodMap (0 : A' →+ PUnit.{u + 1})) ≫
    prodCmp PUnit.{u + 1} PUnit.{u + 1} = prodCmp A A' ≫ prodMap (τ A) (τ A') := by
  ext n z
  all_goals (obtain ⟨x, rfl⟩ := quot_surjective n z; rfl)

theorem chainQI_cancel_iso {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) [IsIso g] (h : ChainQI R (f ≫ g)) :
    ChainQI R f := by
  have e : f = (f ≫ g) ≫ inv g := by simp
  rw [e]
  exact chainQI_comp R h (chainQI_of_isIso R _)

variable {A A'}

/-- **A product of acyclic groups is acyclic.** -/
theorem HCAcyclic.prod (h : HCAcyclic R A) (h' : HCAcyclic R A') : HCAcyclic R (A × A') := by
  have h1 : ChainQI R (BMap ((0 : A →+ PUnit.{u + 1}).prodMap (0 : A' →+ PUnit.{u + 1}))) := by
    refine chainQI_cancel_iso _ (prodCmp PUnit.{u + 1} PUnit.{u + 1}) ?_
    rw [prodCmp_τ]
    exact chainQI_comp R (chainQI_of_isIso R _) (chainQI_prodMap R ((chainQI_τ_iff A).2 h)
      ((chainQI_τ_iff A').2 h'))
  have h2 : ChainQI R (τ (PUnit.{u + 1} × PUnit.{u + 1})) :=
    (chainQI_τ_iff _).2 (HCAcyclic.of_torsion _ fun _ => ⟨1, Subsingleton.elim _ _, by simp⟩)
  have e : τ (A × A') = BMap ((0 : A →+ PUnit.{u + 1}).prodMap (0 : A' →+ PUnit.{u + 1})) ≫
      τ (PUnit.{u + 1} × PUnit.{u + 1}) := by
    rw [← BMap_comp]
    congr 1
  exact (chainQI_τ_iff (A × A')).1 (e ▸ chainQI_comp R h1 h2)

end Prod

section Pi

/-- `G 0 × ∏_i G i.succ ≃+ ∏_i G i`. -/
def finConsAddEquiv {n : ℕ} (G : Fin (n + 1) → Type u) [∀ i, AddCommGroup (G i)] :
    (G 0 × ∀ i : Fin n, G i.succ) ≃+ ∀ i, G i where
  toFun x := Fin.cons x.1 x.2
  invFun y := (y 0, fun i => y i.succ)
  left_inv _ := rfl
  right_inv y := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_add' x y := funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- **Finite products of acyclic groups are acyclic** (`Fin n`-indexed, the empty product included). -/
theorem HCAcyclic.pi (n : ℕ) : ∀ (G : Fin n → Type u) [∀ i, AddCommGroup (G i)],
    (∀ i, HCAcyclic R (G i)) → HCAcyclic R (∀ i, G i) := by
  induction n with
  | zero => intro G _ _; exact HCAcyclic.of_torsion _ fun _ => ⟨1, Subsingleton.elim _ _, by simp⟩
  | succ n ih =>
    intro G _ h
    have h' := ih (fun i : Fin n => G i.succ) (fun i => h i.succ)
    exact HCAcyclic.of_addEquiv (finConsAddEquiv G) ((h 0).prod h')

end Pi

end StableAdams.ArithmeticFractureSquare.SerreLocal
