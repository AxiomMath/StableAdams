module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystem
public import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.StageCollapse
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.PointedKanCospanFibration
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.NatIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped unitInterval Topology Topology.Homotopy Simplicial
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.Whitehead
open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.FiberQuotientStableEquivalence

theorem fiber_level_mono {P E T B : Spectrum.{u}}
    (i : P ⟶ E) (t : P ⟶ T) (p : E ⟶ B) (b : T ⟶ B)
    (hT : IsTerminal T) (h : IsPullback i t p b) (n : ℕ) :
    Mono (PtSSet.toSSet.map (i.f n)) := by
  let L := Spectrum.level n ⋙ PtSSet.toSSet
  have : PreservesLimit (cospan p b) L := by dsimp [L]; infer_instance
  have : PreservesLimit (Functor.empty Spectrum.{u}) L := by dsimp [L]; infer_instance
  have ht := hT.isTerminalObj L _
  have : Mono (L.map b) := ⟨by intro Z g h he; exact ht.hom_ext g h⟩
  exact (h.map L).mono_fst_of_mono

variable {P E T Q : Spectrum.{u}} (i : P ⟶ E) (t : P ⟶ T) (j : E ⟶ Q) (c : T ⟶ Q)
  (hT : IsTerminal T) (hw : i ≫ j = t ≫ c)

theorem stageCollapse_surjective_of_excision
    (n d k : ℕ)
    (hs : Function.Surjective
      (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.mapHom d (eS i t c j hw n k))) :
    Function.Surjective (stageCollapse i t j c hT hw n d k) := by
  intro z
  have hid : ∀ x ∈ Set.range ((gHom c n).iter k).1,
      (ContinuousMap.id ((realPtSp Q n).iter k).X) x = ((realPtSp Q n).iter k).base := by
    rintro _ ⟨v, rfl⟩
    exact from_terminal_iter_const c hT n k v
  let K := collapse _ (ptR ((gHom c n).iter k)) ((realPtSp Q n).iter k).base
    (ContinuousMap.id _) hid (n := d + 2)
  have hK : ∀ a : RelativeStage i n d k,
      K (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.mapHom d (eS i t c j hw n k) a) =
        (stageCollapse i t j c hT hw n d k a).toMul := by
    intro a
    induction a using Quotient.inductionOn with
    | h a => rfl
  let w := RelHomotopyGroup.jStar (d + 2) ((realPtSp Q n).iter k).X
    (Set.range ((gHom c n).iter k).1) (ptR ((gHom c n).iter k)) z.toMul
  have hkw : K w = z.toMul := by
    induction z using Quotient.inductionOn with
    | h z => rfl
  obtain ⟨a, ha⟩ := hs w
  refine ⟨a, ?_⟩
  exact congrArg Additive.ofMul ((hK a).symm.trans ((congrArg K ha).trans hkw))

theorem stageCollapse_surjective_valid
    [hm : ∀ n, Mono (PtSSet.toSSet.map (i.f n))]
    (h : IsPushout i t j c) (q : ℤ) (n m : ℕ) (hv : (n, m) ∈ Vq q) :
    Function.Surjective (stageCollapse i t j c hT hw n (triDeg q m) (m - n)) := by
  have hlevel : ∀ n, IsPushout (t.f n) (i.f n) (c.f n) (j.f n) :=
    fun n ↦ h.flip.map (Spectrum.level n)
  have hs := (eS_range i t c j hlevel hw n (m - n) (Vq_stage hv).1).1
    ((q + m).toNat - 3) (by have := (Vq_stage hv).2.1; omega)
  have hd := (Vq_stage hv).2.2.2.1
  have he : Function.Surjective
      (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.mapHom (triDeg q m)
        (eS i t c j hw n (m - n))) := by
    rw [hd]
    exact hs.2
  exact stageCollapse_surjective_of_excision i t j c hT hw n (triDeg q m) (m - n) he

variable {B : Spectrum.{u}} (p : E ⟶ B) (b : T ⟶ B) (r : Q ⟶ B)
  (hpb : IsPullback i t p b) (hr : j ≫ r = p)

include hr in
theorem stageCollapse_comparison (n d k : ℕ) (a : RelativeStage i n d k) :
    Additive.ofMul (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.HomotopyGroup.map ((gHom r n).iter k).1 ((gHom r n).iter k).2
      (stageCollapse i t j c hT hw n d k a).toMul) =
      stageCollapse i t p b hT hpb.w n d k a := by
  have hc : ∀ x, ((gHom r n).iter k).1 (((gHom j n).iter k).1 x) =
      ((gHom p n).iter k).1 x := by
    have he := iter_comm j (𝟙 E) p r (by simpa using hr) n k
    intro x
    simpa only [iter_id_pt (gHom (𝟙 E) n) (gHom_id_pt n)] using he x
  induction a using Quotient.inductionOn with
  | h a =>
    apply congrArg Additive.ofMul
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact ContinuousMap.ext (fun x ↦ hc (a.val x))

end StableAdams.FiberQuotientStableEquivalence
