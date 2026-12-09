module

public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.FiveLemma
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fiber preservation for an abstract localization

For an arbitrary map of pointed maps `η : (F → E → B) ⟶ (F' → E' → B')`:

* `cmp₀`, `cmp'`: the comparisons `F → hofib(p)`, `F' → hofib(p')` in the mapping-path models, and `cmp_square`;
* **`weq_cmp'`**: if all six spaces are simply connected, `F → hofib(p)` is a weak equivalence, `π_{≥2}` of `F'`,
  `E'`, `B'` are `S`-local and `R ⊗ η_*` is bijective on `π_{≥2}` of `F`, `E`, `B`, then `F' → hofib(p')` is a weak
  equivalence.
-/

open TensorProduct
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib

variable (S : Submonoid ℤ)
  {F E B F' E' B' : Type u} [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace F'] [TopologicalSpace E'] [TopologicalSpace B']
  (j : C(F, E)) (p : C(E, B)) (j' : C(F', E')) (p' : C(E', B'))
  (ηF : C(F, F')) (ηE : C(E, E')) (ηB : C(B, B')) (b₀ : B) (f₀ : F)
  (hpj : ∀ z, p (j z) = b₀) (hpj' : ∀ z, p' (j' z) = ηB b₀)
  (hj : ηE.comp j = j'.comp ηF) (hp : p'.comp ηE = ηB.comp p)

/-- `F → p_p⁻¹(b₀)`, `z ↦ (j z, const)`. -/
def cmp₀ : C(F, fiber (endpointMap p) b₀) :=
  ⟨fun z => ⟨⟨(j z, ContinuousMap.const I (p (j z))), rfl⟩, hpj z⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((j.continuous).prodMk ?_) _) _
    exact (ContinuousMap.continuous_const').comp (p.continuous.comp j.continuous)⟩

/-- `F' → p'_{p'}⁻¹(η b₀)`. -/
def cmp' : C(F', fiber (endpointMap p') (ηB b₀)) :=
  ⟨fun z => ⟨⟨(j' z, ContinuousMap.const I (p' (j' z))), rfl⟩, hpj' z⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((j'.continuous).prodMk ?_) _) _
    exact (ContinuousMap.continuous_const').comp (p'.continuous.comp j'.continuous)⟩

abbrev uTot : C(mappingPath p, mappingPath p') := mappingPathMap ηE ηB hp

abbrev uFib : C(fiber (endpointMap p) b₀, fiber (endpointMap p') (ηB b₀)) :=
  mappingPathFiberMap ηE ηB hp b₀

include hj in
theorem cmp_square : (cmp' j' p' ηB b₀ hpj').comp ηF = (uFib p p' ηE ηB b₀ hp).comp (cmp₀ j p b₀ hpj) := by
  ext z
  · exact (DFunLike.congr_fun hj z).symm
  · change p' (j' (ηF z)) = ηB (p (j z))
    have h1 : j' (ηF z) = ηE (j z) := (DFunLike.congr_fun hj z).symm
    rw [h1]
    exact DFunLike.congr_fun hp (j z)

variable [SimplyConnectedSpace F] [SimplyConnectedSpace E] [SimplyConnectedSpace B]
  [SimplyConnectedSpace F'] [SimplyConnectedSpace E'] [SimplyConnectedSpace B']

theorem bij_uTot (hTE : ∀ (x : E), x = j f₀ → ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηE (rfl : ηE x = ηE x))))
    (q : mappingPath p) (hq : q.1.1 = j f₀) (k : ℕ) :
    Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (uTot p p' ηE ηB hp)
      (rfl : uTot p p' ηE ηB hp q = uTot p p' ηE ηB hp q))) := by
  have hM : (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (mappingPathPr p')
      (rfl : mappingPathPr p' (uTot p p' ηE ηB hp q) = mappingPathPr p' (uTot p p' ηE ηB hp q))).comp
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (uTot p p' ηE ηB hp)
        (rfl : uTot p p' ηE ηB hp q = uTot p p' ηE ηB hp q)) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηE (rfl : ηE q.1.1 = ηE q.1.1)).comp
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (mappingPathPr p)
        (rfl : mappingPathPr p q = mappingPathPr p q)) :=
    MonoidHom.ext fun x => by
      induction x using Quotient.inductionOn
      rfl
  have key := congrArg DFunLike.coe (tens_square S hM)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at key
  refine (Function.Bijective.of_comp_iff' (bijective_tens_of_weq S _
    (isCubicalWeakEquivalence_mappingPathPr p') _ k) _).1 ?_
  rw [key]
  exact (hTE q.1.1 hq k).comp (bijective_tens_of_weq S _ (isCubicalWeakEquivalence_mappingPathPr p) q k)

theorem loc_mappingPath (hLE : ∀ (x : E'), x = ηE (j f₀) → ∀ k,
      IsLocalMul S (HomotopyGroup (Fin (k + 2)) E' x))
    (q : mappingPath p') (hq : q.1.1 = ηE (j f₀)) (k : ℕ) :
    IsLocalMul S (HomotopyGroup (Fin (k + 2)) (mappingPath p') q) :=
  IsLocalMul.of_bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
    (mappingPathPr p') (rfl : mappingPathPr p' q = q.1.1))
    ((isCubicalWeakEquivalence_mappingPathPr p').2.2 (k + 2) q) (hLE q.1.1 hq k)

abbrev fPt : fiber (endpointMap p') (ηB b₀) := uFib p p' ηE ηB b₀ hp (cmp₀ j p b₀ hpj f₀)

theorem loc_fPt (hLE : ∀ (x : E'), x = ηE (j f₀) → ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) E' x))
    (hLB : ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) B' (ηB b₀))) (k : ℕ) :
    IsLocalMul S (HomotopyGroup (Fin (k + 2)) (fiber (endpointMap p') (ηB b₀)) (fPt j p p' ηE ηB b₀ f₀ hpj hp)) :=
  isLocalMul_fiber (fPt j p p' ηE ηB b₀ f₀ hpj hp) (isSerreFibration_endpointMap p') S k
    (loc_mappingPath S j p' ηE f₀ hLE _ rfl (k + 1)) (hLB (k + 1))
    (loc_mappingPath S j p' ηE f₀ hLE _ rfl k) (hLB k)

theorem bij_uFib (hTE : ∀ (x : E), x = j f₀ → ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηE (rfl : ηE x = ηE x))))
    (hTB : ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηB (rfl : ηB b₀ = ηB b₀)))) (k : ℕ) :
    Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (uFib p p' ηE ηB b₀ hp)
      (rfl : uFib p p' ηE ηB b₀ hp (cmp₀ j p b₀ hpj f₀) = uFib p p' ηE ηB b₀ hp (cmp₀ j p b₀ hpj f₀)))) :=
  bijective_tens_fiberMapOver S (isSerreFibration_endpointMap p) (isSerreFibration_endpointMap p')
    (uTot p p' ηE ηB hp) ηB (endpointMap_mappingPathMap _ _ _) (cmp₀ j p b₀ hpj f₀) k
    (bij_uTot S j p p' ηE ηB f₀ hp hTE _ rfl (k + 1)) (hTB (k + 1))
    (bij_uTot S j p p' ηE ηB f₀ hp hTE _ rfl k) (hTB k)

theorem surj_two (hfib : IsCubicalWeakEquivalence (cmp₀ j p b₀ hpj))
    (hTB : ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηB (rfl : ηB b₀ = ηB b₀))))
    (hLE : ∀ (x : E'), x = ηE (j f₀) → ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) E' x))
    (hLB : ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) B' (ηB b₀))) :
    Function.Surjective (projHom (fPt j p p' ηE ηB b₀ f₀ hpj hp) 1) := by
  set e₀ := cmp₀ j p b₀ hpj f₀
  have : Subsingleton (HomotopyGroup (Fin 1) F f₀) :=
    StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected f₀
  have h1 : Subsingleton (HomotopyGroup (Fin 1) (fiber (endpointMap p) b₀) e₀) :=
    StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.subsingleton_of_surjective (hfib.2.2 1 f₀).2
  have hs₀ : Function.Surjective (projHom e₀ 1) := fun y =>
    ((mulExact_proj_boundary e₀ (isSerreFibration_endpointMap p) 0) y).1 (Subsingleton.elim _ _)
  have hc : (projHom (fPt j p p' ηE ηB b₀ f₀ hpj hp) 1).comp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin 2)
      (uTot p p' ηE ηB hp) (rfl : uTot p p' ηE ηB hp e₀.1 = (fPt j p p' ηE ηB b₀ f₀ hpj hp).1)) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin 2) ηB (rfl : ηB b₀ = ηB b₀)).comp (projHom e₀ 1) :=
    MonoidHom.ext fun α => map_proj_over (uTot p p' ηE ηB hp) ηB (endpointMap_mappingPathMap _ _ _) e₀ 2 α
  have key := congrArg DFunLike.coe (tens_square S hc)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at key
  have ht : Function.Surjective (tens S (projHom (fPt j p p' ηE ηB b₀ f₀ hpj hp) 1)) := by
    have hs := (hTB 0).2.comp (surjective_tens S _ hs₀)
    exact ((congrArg Function.Surjective key).mpr hs).of_comp
  exact surjective_of_surjective_tens (loc_mappingPath S j p' ηE f₀ hLE _ rfl 0) (hLB 0) _ ht

include hp in
theorem sc_fiber (hfib : IsCubicalWeakEquivalence (cmp₀ j p b₀ hpj))
    (hTB : ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηB (rfl : ηB b₀ = ηB b₀))))
    (hLE : ∀ (x : E'), x = ηE (j f₀) → ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) E' x))
    (hLB : ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) B' (ηB b₀))) :
    SimplyConnectedSpace (fiber (endpointMap p') (ηB b₀)) := by
  have hX : ∀ x : E', Subsingleton (HomotopyGroup (Fin 1) E' x) :=
    fun x => StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected x
  have hY : ∀ y : B', Subsingleton (HomotopyGroup (Fin 1) B' y) :=
    fun y => StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected y
  have hpc := (mappingPathFiber_simple p' hX hY (ηB b₀)).1
  have hinj : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1)
      (endpointMap p') (fiber_spec (fPt j p p' ηE ηB b₀ f₀ hpj hp))) := by
    have := subsingleton_pi1_mappingPath p' hX (fPt j p p' ηE ηB b₀ f₀ hpj hp).1
    exact Function.injective_of_subsingleton _
  have h1 := StableAdams.ArithmeticFractureSquare.PostnikovFibers.subsingleton_fiber_of_injective_of_surjective
    (isSerreFibration_endpointMap p') (fPt j p p' ηE ηB b₀ f₀ hpj hp) 1 hinj
    (surj_two S j p p' ηE ηB b₀ f₀ hpj hp hfib hTB hLE hLB)
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun x =>
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.subsingleton_homotopyGroup_of_joined
      (PathConnectedSpace.joined (fPt j p p' ηE ηB b₀ f₀ hpj hp) x) 1 h1

include hj hpj' hp in
/-- **The abstract fiber-preservation theorem.** Let `η : (F → E → B) ⟶ (F' → E' → B')` be a map of pointed maps
with strict zero composites, all six spaces simply connected, `F → hofib(p)` a weak equivalence, the homotopy groups
`π_{≥2}` of `F'`, `E'`, `B'` `S`-local at the images of the base points, and `R ⊗ η_*` bijective on `π_{≥2}` of
`F`, `E`, `B`. Then `F' → hofib(p')` is a weak equivalence. -/
theorem weq_cmp' (hfib : IsCubicalWeakEquivalence (cmp₀ j p b₀ hpj))
    (hTE : ∀ (x : E), x = j f₀ → ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηE (rfl : ηE x = ηE x))))
    (hTB : ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηB (rfl : ηB b₀ = ηB b₀))))
    (hTF : ∀ k, Function.Bijective (tens S
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηF (rfl : ηF f₀ = ηF f₀))))
    (hLE : ∀ (x : E'), x = ηE (j f₀) → ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) E' x))
    (hLB : ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) B' (ηB b₀)))
    (hLF : ∀ k, IsLocalMul S (HomotopyGroup (Fin (k + 2)) F' (ηF f₀))) :
    IsCubicalWeakEquivalence (cmp' j' p' ηB b₀ hpj') := by
  have := sc_fiber S j p p' ηE ηB b₀ f₀ hpj hp hfib hTB hLE hLB
  have hsq := cmp_square j p j' p' ηF ηE ηB b₀ hpj hpj' hj hp
  -- `R ⊗ (c' ∘ η_F)_*` is bijective
  have hG : ∀ (g : C(F, fiber (endpointMap p') (ηB b₀))),
      g = (uFib p p' ηE ηB b₀ hp).comp (cmp₀ j p b₀ hpj) → ∀ k,
      Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) g (rfl : g f₀ = g f₀))) ∧
      IsLocalMul S (HomotopyGroup (Fin (k + 2)) (fiber (endpointMap p') (ηB b₀)) (g f₀)) := by
    intro g hg k
    subst hg
    have e : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ((uFib p p' ηE ηB b₀ hp).comp (cmp₀ j p b₀ hpj))
        (rfl : _ = ((uFib p p' ηE ηB b₀ hp).comp (cmp₀ j p b₀ hpj)) f₀) =
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (uFib p p' ηE ηB b₀ hp)
          (rfl : uFib p p' ηE ηB b₀ hp (cmp₀ j p b₀ hpj f₀) = uFib p p' ηE ηB b₀ hp (cmp₀ j p b₀ hpj f₀))).comp
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (cmp₀ j p b₀ hpj)
          (rfl : cmp₀ j p b₀ hpj f₀ = cmp₀ j p b₀ hpj f₀)) :=
      MonoidHom.ext fun x => by
        induction x using Quotient.inductionOn
        rfl
    refine ⟨?_, loc_fPt S j p p' ηE ηB b₀ f₀ hpj hp hLE hLB k⟩
    rw [e, tens_comp]
    exact (bij_uFib S j p p' ηE ηB b₀ f₀ hpj hp hTE hTB k).comp (bijective_tens_of_weq S _ hfib f₀ k)
  refine StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.isCubicalWeakEquivalence_of_simplyConnected _ (ηF f₀) fun k => ?_
  obtain ⟨hb, hl⟩ := hG _ hsq k
  let α := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (cmp' j' p' ηB b₀ hpj')
    (rfl : cmp' j' p' ηB b₀ hpj' (ηF f₀) = cmp' j' p' ηB b₀ hpj' (ηF f₀))
  let β := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ηF (rfl : ηF f₀ = ηF f₀)
  have hcomp : α.comp β = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ((cmp' j' p' ηB b₀ hpj').comp ηF)
      (rfl : _ = ((cmp' j' p' ηB b₀ hpj').comp ηF) f₀) :=
    MonoidHom.ext fun x => by
      induction x using Quotient.inductionOn
      rfl
  have hα : Function.Bijective (tens S α) := by
    have h2 : Function.Bijective ((tens S α).comp (tens S β)) := by
      rw [← tens_comp, hcomp]; exact hb
    exact (Function.Bijective.of_comp_iff _ (hTF k)).1 h2
  exact bijective_of_bijective_tens (hLF k) hl α hα

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
