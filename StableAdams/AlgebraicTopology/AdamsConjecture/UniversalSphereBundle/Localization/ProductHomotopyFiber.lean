module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.SingletonProjection
public import StableAdams.Topology.Homotopy.HomotopyGroup.Product
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ProductFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLadderCospan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localized homotopy-fibre map of the actual product projection

* `weq_piMap` (generic support): a product `∏_i f_i` of cubical weak equivalences is a cubical weak equivalence
  (any index type; components and every homotopy group at every base point, through `piHomotopyGroupEquiv_map`);
* **`weq_lsHofibPair`**: for the actual bundle `E(I, S) → B_I` and an enumeration `s : Fin k ≃ S`, the map
  `hofib(L E(I,S) → L B_I) → ∏_r hofib(L E(i_{s_r}, 1) → L B_{i_{s_r}})` whose coordinates are the localized fibre maps
  of the actual singleton projection squares (`lsHofibMap … (proj_hp S (s r))`) is a cubical weak equivalence, for
  every submonoid `L`. Inputs: the actual comparisons `isCubicalWeakEquivalence_rigidLocalization`, their naturality
  `localized_proj_square`, the localized finite product `weq_lsFibPair` and two-out-of-three.
-/

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Pi

universe uι uA uB

variable {ι : Type uι} {A : ι → Type uA} {B : ι → Type uB} [∀ i, TopologicalSpace (A i)]
  [∀ i, TopologicalSpace (B i)]

/-- **A product of cubical weak equivalences is a cubical weak equivalence.** -/
theorem weq_piMap (f : ∀ i, C(A i, B i)) (hf : ∀ i, IsCubicalWeakEquivalence (f i)) :
    IsCubicalWeakEquivalence (StableAdams.ArithmeticFractureSquare.Serre.piMap f) := by
  refine ⟨fun b => ?_, fun a a' j => ?_, fun m a => ?_⟩
  · choose a ha using fun i => (hf i).1 (b i)
    exact ⟨a, ⟨Path.pi fun i => (ha i).somePath⟩⟩
  · exact ⟨Path.pi fun i => ((hf i).2.1 (a i) (a' i) (j.map (continuous_apply i))).somePath⟩
  · let e := piHomotopyGroupEquiv A a (Fin m)
    let e' := piHomotopyGroupEquiv B (fun i => f i (a i)) (Fin m)
    have key : ∀ x, e' (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) (StableAdams.ArithmeticFractureSquare.Serre.piMap f)
        (rfl : StableAdams.ArithmeticFractureSquare.Serre.piMap f a = StableAdams.ArithmeticFractureSquare.Serre.piMap f a) x) =
        Pi.map (fun i => StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) (f i) (rfl : f i (a i) = f i (a i))) (e x) :=
      fun x => piHomotopyGroupEquiv_map f (fun _ => rfl) x
    have hP : Function.Bijective (Pi.map fun i => StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) (f i)
        (rfl : f i (a i) = f i (a i))) :=
      ⟨fun x y h => funext fun i => ((hf i).2.2 m (a i)).1 (congrFun h i),
        fun y => ⟨fun i => (((hf i).2.2 m (a i)).2 (y i)).choose,
          funext fun i => (((hf i).2.2 m (a i)).2 (y i)).choose_spec⟩⟩
    have hc : e' ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) (StableAdams.ArithmeticFractureSquare.Serre.piMap f)
        (rfl : StableAdams.ArithmeticFractureSquare.Serre.piMap f a = StableAdams.ArithmeticFractureSquare.Serre.piMap f a) =
        Pi.map (fun i => StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) (f i) (rfl : f i (a i) = f i (a i))) ∘ e :=
      funext key
    have h2 : Function.Bijective (e' ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) (StableAdams.ArithmeticFractureSquare.Serre.piMap f)
        (rfl : StableAdams.ArithmeticFractureSquare.Serre.piMap f a = StableAdams.ArithmeticFractureSquare.Serre.piMap f a)) := by
      rw [hc]; exact hP.comp e.bijective
    exact (Function.Bijective.of_comp_iff' e'.bijective _).1 h2

end Pi

variable {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n)) {k : ℕ} (s : Fin k ≃ {t // t ∈ S}) (L : Submonoid ℤ)

/-- The localized fibre map of the actual singleton projection square for `t`. -/
abbrev lsHofibProj (t : Fin n) :=
  lsHofibMap ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S))
    ((rigidUntwist 1 (singI (I := I) t) Finset.univ).pPt (y₀ 1 (singI (I := I) t))
      (bpt 1 (singI (I := I) t) Finset.univ)) L
    (realPt (rigidProjGL (I := I) S t) (projGL_bpt S t)) (realPt (dBase (I := I) t) (dBase_y₀ t))
    (proj_hp S t)

/-- The actual localized comparison `c : L_S F → hofib(L_S p)`. -/
abbrev cmpRigid (n : ℕ) (I : Fin n → ℕ) (S : Finset (Fin n)) :=
  comparison ((rigidUntwist n I S).jPt (y₀ n I) (bpt n I S)) ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)) L
    (rigid_zero n I S)

/-- **The localized fibre map of the actual product projection** (the pairing of the singleton localized fibre maps)
is a cubical weak equivalence. -/
theorem weq_lsHofibPair :
    IsCubicalWeakEquivalence (ContinuousMap.pi fun r => lsHofibProj (I := I) S L (s r).1) := by
  have hsq : (ContinuousMap.pi fun r => lsHofibProj (I := I) S L (s r).1).comp (cmpRigid L n I S) =
      (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => cmpRigid L 1 (singI (I := I) (s r).1) Finset.univ).comp
        (lsPairC L (Fpt n I S) (fun r => Fpt 1 (singI (I := I) (s r).1) Finset.univ)
          (fun r => fibPr S (s r).1)) :=
    ContinuousMap.ext fun z => funext fun r =>
      DFunLike.congr_fun (localized_proj_square S (s r).1 L) z
  have h1 : IsCubicalWeakEquivalence ((StableAdams.ArithmeticFractureSquare.Serre.piMap fun r =>
      cmpRigid L 1 (singI (I := I) (s r).1) Finset.univ).comp
        (lsPairC L (Fpt n I S) (fun r => Fpt 1 (singI (I := I) (s r).1) Finset.univ)
          (fun r => fibPr S (s r).1))) :=
    (weq_piMap _ fun r => isCubicalWeakEquivalence_rigidLocalization 1 _ Finset.univ L).comp
      (weq_lsFibPair S s L)
  rw [← hsq] at h1
  exact StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right
    (isCubicalWeakEquivalence_rigidLocalization n I S L) h1

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
