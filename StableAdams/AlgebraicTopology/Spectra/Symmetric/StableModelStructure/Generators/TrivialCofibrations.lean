module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The families `J` and `J_p` and their finite presentability

* `J = J₀ ∪ {c_n □ (∂Δ[m]₊ → Δ[m]₊)}` where `c_n : F_{n+1}C ⟶ Cyl(λ_n)` is the bottom inclusion of
  the tensor mapping cylinder of `λ_n : F_{n+1}C ⟶ F_n S⁰`, and `□` is the pushout product for the
  simplicial tensor `spTensor` (not the relative smash of modules).
* `C_s` (`s ≥ 1`) is the simplicial circle with `s` consecutive edges, pointed at the initial
  vertex of edge `0`; `d_s : C_s ⟶ C` sends every edge to the nondegenerate circle edge.
* `J_p = J ∪ {c(F_n d_s) □ (∂Δ[m]₊ → Δ[m]₊) : n, m ≥ 0, s > 0 prime to p}`.

All sources and targets are finitely presentable spectra.  The proof tracks the class `TensFP`
of spectra all of whose tensors with finite pointed simplicial sets are finitely presentable: it
contains the free spectra on finite pointed simplicial sets (`F_a B ⊗ K ≅ F_a (B ∧ K)`), and is
closed under tensors with finite pointed simplicial sets (`(E ⊗ L) ⊗ K ≅ E ⊗ (L ∧ K)`), pushouts
(tensoring preserves pushouts) and isomorphisms.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Pushouts of finitely presentable spectra are finitely presentable. -/
theorem isFinitelyPresentable_of_isPushout {X Y Z P : SymmetricSpectrum} {f : X ⟶ Y} {g : X ⟶ Z}
    {inl : Y ⟶ P} {inr : Z ⟶ P} (h : IsPushout f g inl inr) [IsFinitelyPresentable.{0} X]
    [IsFinitelyPresentable.{0} Y] [IsFinitelyPresentable.{0} Z] :
    IsFinitelyPresentable.{0} P := by
  have : ∀ k, IsCardinalPresentable.{0} ((span f g).obj k) Cardinal.aleph0.{0} := by
    rintro (_ | _ | _) <;> assumption
  exact isCardinalPresentable_of_isColimit' _ h.isColimit _
    (hasCardinalLT_of_finite _ _ (by rfl))

/-- `(E ⊗ L) ⊗ K ≅ E ⊗ (L ∧ K)`. -/
noncomputable def spTensorAssoc (E : SymmetricSpectrum) (L K : PointedSSet.{0}) :
    (spTensor.obj ((spTensor.obj E).obj L)).obj K ≅ (spTensor.obj E).obj (L ⊗ K) :=
  ModLim.rtModAssocIso SymmetricSequence.sphere E _ _ ≪≫
    ((ModLim.rtModFunctor SymmetricSequence.sphere).obj E).mapIso (freeTensorIso 0 0 L K)

/-- Spectra all of whose tensors with finite pointed simplicial sets are finitely presentable. -/
def TensFP (E : SymmetricSpectrum) : Prop :=
  ∀ (K : PointedSSet.{0}) [PFin K], IsFinitelyPresentable.{0} ((spTensor.obj E).obj K)

theorem TensFP.isFinitelyPresentable {E : SymmetricSpectrum} (h : TensFP E) :
    IsFinitelyPresentable.{0} E :=
  have := h (𝟙_ PointedSSet.{0})
  isCardinalPresentable_of_iso (tensorUnitIso E) _

theorem tensFP_free (a : ℕ) (B : PointedSSet.{0}) [PFin B] : TensFP ((freeSpectrum a).obj B) :=
  fun K _ =>
    have : IsFinitelyPresentable.{0} (B ⊗ K) := pfin_isFinitelyPresentable _
    have := freeSpectrum_isFinitelyPresentable a (B ⊗ K)
    isCardinalPresentable_of_iso (freeSpTensorIso a B K).symm _

theorem TensFP.tensor {E : SymmetricSpectrum} (h : TensFP E) (L : PointedSSet.{0}) [PFin L] :
    TensFP ((spTensor.obj E).obj L) :=
  fun K _ =>
    have := h (L ⊗ K)
    isCardinalPresentable_of_iso (spTensorAssoc E L K).symm _

theorem TensFP.of_isPushout {X Y Z P : SymmetricSpectrum} {f : X ⟶ Y} {g : X ⟶ Z}
    {inl : Y ⟶ P} {inr : Z ⟶ P} (h : IsPushout f g inl inr) (hX : TensFP X) (hY : TensFP Y)
    (hZ : TensFP Z) : TensFP P :=
  fun K _ =>
    have : IsFinitelyPresentable.{0} ((spTensor.flip.obj K).obj X) := hX K
    have : IsFinitelyPresentable.{0} ((spTensor.flip.obj K).obj Y) := hY K
    have : IsFinitelyPresentable.{0} ((spTensor.flip.obj K).obj Z) := hZ K
    isFinitelyPresentable_of_isPushout (h.map (spTensor.flip.obj K))

theorem tensFP_cyl {A B : SymmetricSpectrum} (f : A ⟶ B) (hA : TensFP A) (hB : TensFP B) :
    TensFP (Cyl f) :=
  TensFP.of_isPushout (IsPushout.of_hasPushout _ _) (hA.tensor _) (hA.tensor _) hB

/-- The source and target of a pushout product `c □ (∂Δ[m]₊ → Δ[m]₊)` are finitely presentable when
the source and target of `c` lie in `TensFP`. -/
theorem pushoutProduct_isFinitelyPresentable {A Y : SymmetricSpectrum} (c : A ⟶ Y) (hA : TensFP A)
    (hY : TensFP Y) (m : ℕ) :
    IsFinitelyPresentable.{0} (Functor.PushoutObjObj.ofHasPushout spTensor c (bdryPlus m)).pt ∧
      IsFinitelyPresentable.{0} ((spTensor.obj Y).obj (plus.obj Δ[m])) :=
  ⟨(TensFP.of_isPushout (IsPushout.of_hasPushout _ _) (hA.tensor _) (hY.tensor _)
      (hA.tensor _)).isFinitelyPresentable, (hY.tensor _).isFinitelyPresentable⟩

/-! ### The family `J` -/

/-- `c_n : F_{n+1}C ⟶ Cyl(λ_n)`. -/
noncomputable abbrev cn (n : ℕ) := cylIncl (lam n)

/-- The arrows `c_n □ (∂Δ[m]₊ → Δ[m]₊)`, indexed by `(n, m)`. -/
noncomputable def arrJc (p : ℕ × ℕ) :
    (Functor.PushoutObjObj.ofHasPushout spTensor (cn p.1) (bdryPlus p.2)).pt ⟶
      (spTensor.obj (Cyl (lam p.1))).obj (plus.obj Δ[p.2]) :=
  (Functor.PushoutObjObj.ofHasPushout spTensor (cn p.1) (bdryPlus p.2)).ι

/-- `J = J₀ ∪ {c_n □ (∂Δ[m]₊ → Δ[m]₊)}`. -/
noncomputable def genJ : MorphismProperty SymmetricSpectrum := genJ0 ⊔ ofHoms arrJc

theorem tensFP_lamSource (n : ℕ) : TensFP ((freeSpectrum (n + 1)).obj PointedSSet.circle) :=
  tensFP_free _ _

theorem tensFP_lamTarget (n : ℕ) : TensFP ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})) :=
  tensFP_free _ _

/-- Sources and targets of `J` are finitely presentable. -/
theorem genJ_isFinitelyPresentable {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : genJ f) :
    IsFinitelyPresentable.{0} X ∧ IsFinitelyPresentable.{0} Y := by
  rcases hf with hf | hf
  · exact genJ0_isFinitelyPresentable hf
  · induction hf with
    | mk p =>
      exact pushoutProduct_isFinitelyPresentable _ (tensFP_lamSource p.1)
        (tensFP_cyl _ (tensFP_lamSource p.1) (tensFP_lamTarget p.1)) p.2

/-! ### The polygonal circles `C_s` and the family `J_p` -/

/-- The left gluing map: end of edge `i`. -/
noncomputable def polyU (s : ℕ) :
    (∐ fun _ : Fin s => (Δ[0] : SSet.{0})) ⟶ ∐ fun _ : Fin s => (Δ[1] : SSet.{0}) :=
  Sigma.desc fun i => SSet.stdSimplex.δ 0 ≫ Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) i

/-- The right gluing map: start of edge `i + 1` (cyclically). -/
noncomputable def polyV (s : ℕ) :
    (∐ fun _ : Fin s => (Δ[0] : SSet.{0})) ⟶ ∐ fun _ : Fin s => (Δ[1] : SSet.{0}) :=
  Sigma.desc fun i => SSet.stdSimplex.δ 1 ≫
    Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) (finRotate s i)

/-- The simplicial circle with `s` consecutive edges. -/
noncomputable abbrev polySSet (s : ℕ) : SSet.{0} := coequalizer (polyU s) (polyV s)

/-- The pointed circle `C_s`, pointed at the initial vertex of edge `0`. -/
noncomputable def Cpoly (s : ℕ) (hs : 0 < s) : PointedSSet.{0} :=
  Under.mk (SSet.stdSimplex.δ 1 ≫ Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) ⟨0, hs⟩ ≫
    coequalizer.π (polyU s) (polyV s))

instance (s : ℕ) (hs : 0 < s) : PFin (Cpoly s hs) := by
  change (coequalizer (polyU s) (polyV s)).Finite
  exact SSet.finite_of_isColimit (colimit.isColimit _) (fun j => by
    rcases j with _ | _ <;> dsimp <;> infer_instance)

/-- The underlying map of `d_s`. -/
noncomputable def dPolyR (s : ℕ) : polySSet s ⟶ SSet.S1 :=
  coequalizer.desc (Sigma.desc fun _ => SSet.S1.quotient) (by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [polyU, polyV, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Category.assoc,
      Sigma.ι_desc, Sigma.ι_desc, SSet.S1.δ_quotient, SSet.S1.δ_quotient])

lemma ι_π_dPolyR (s : ℕ) (i : Fin s) :
    Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) i ≫ coequalizer.π (polyU s) (polyV s) ≫
      dPolyR s = SSet.S1.quotient := by
  rw [dPolyR, coequalizer.π_desc, Sigma.ι_desc]

/-- `d_s : C_s ⟶ C`, sending every edge to the nondegenerate circle edge. -/
noncomputable def dPoly (s : ℕ) (hs : 0 < s) : Cpoly s hs ⟶ PointedSSet.circle :=
  Under.homMk (dPolyR s) (by
    have e : (SSet.stdSimplex.δ 1 ≫ Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) ⟨0, hs⟩ ≫
        coequalizer.π (polyU s) (polyV s)) ≫ dPolyR s = SSet.S1.basepoint := by
      rw [Category.assoc, Category.assoc, ι_π_dPolyR, SSet.S1.δ_quotient]
    exact e)

/-- The `J_p` index: `(n, m, s)` with `s` positive and prime to `p`. -/
abbrev JpIdx (p : ℕ) := ℕ × ℕ × {s : ℕ // 0 < s ∧ Nat.Coprime s p}

/-- The arrows `c(F_n d_s) □ (∂Δ[m]₊ → Δ[m]₊)`. -/
noncomputable def arrJp (p : ℕ) (q : JpIdx p) :
    (Functor.PushoutObjObj.ofHasPushout spTensor
        (cylIncl ((freeSpectrum q.1).map (dPoly q.2.2.1 q.2.2.2.1))) (bdryPlus q.2.1)).pt ⟶
      (spTensor.obj (Cyl ((freeSpectrum q.1).map (dPoly q.2.2.1 q.2.2.2.1)))).obj
        (plus.obj Δ[q.2.1]) :=
  (Functor.PushoutObjObj.ofHasPushout spTensor
    (cylIncl ((freeSpectrum q.1).map (dPoly q.2.2.1 q.2.2.2.1))) (bdryPlus q.2.1)).ι

/-- `J_p = J ∪ {c(F_n d_s) □ (∂Δ[m]₊ → Δ[m]₊)}`. -/
noncomputable def genJp (p : ℕ) : MorphismProperty SymmetricSpectrum := genJ ⊔ ofHoms (arrJp p)

/-- Sources and targets of `J_p` are finitely presentable. -/
theorem genJp_isFinitelyPresentable (p : ℕ) {X Y : SymmetricSpectrum} {f : X ⟶ Y}
    (hf : genJp p f) : IsFinitelyPresentable.{0} X ∧ IsFinitelyPresentable.{0} Y := by
  rcases hf with hf | hf
  · exact genJ_isFinitelyPresentable hf
  · induction hf with
    | mk q =>
      exact pushoutProduct_isFinitelyPresentable _ (tensFP_free _ _)
        (tensFP_cyl _ (tensFP_free _ _) (tensFP_free _ _)) q.2.1

end StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra MorphismProperty

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

theorem isSmall_sup {C : Type*} [Category C] (P Q : MorphismProperty C) [IsSmall.{0} P]
    [IsSmall.{0} Q] : IsSmall.{0} (P ⊔ Q) := by
  have : ∀ b : Bool, IsSmall.{0} (cond b P Q) := fun b => by cases b <;> assumption
  rw [sup_eq_iSup]
  exact isSmall_iSup _

instance : IsSmall.{0} genJ := isSmall_sup _ _

instance (p : ℕ) : IsSmall.{0} (genJp p) := isSmall_sup _ _

instance : genJ.IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} :=
  isCardinalForSmallObjectArgument_of_fp _ fun hf => (genJ_isFinitelyPresentable hf).1

instance (p : ℕ) : (genJp p).IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} :=
  isCardinalForSmallObjectArgument_of_fp _ fun hf => (genJp_isFinitelyPresentable p hf).1

instance : HasSmallObjectArgument.{0} genJ := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance (p : ℕ) : HasSmallObjectArgument.{0} (genJp p) :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

end StableAdams.SectionedFibrationClassification.SymSp
