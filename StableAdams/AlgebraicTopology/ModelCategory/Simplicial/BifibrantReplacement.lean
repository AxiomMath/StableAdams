module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Ordinary bifibrant replacement zigzags

For the prescribed
replacements (`SimplicialModelFunctionComplex.Q`, `SimplicialModelFunctionComplex.R`, `SimplicialModelFunctionComplex.Crep`,
built from chosen functorial factorizations `F₁`, `F₂`):

* `weakEquivalence_Q_map`, `weakEquivalence_R_map`, `weakEquivalence_Crep_map`: `Q`, `R` and
  `C = R Q` preserve weak maps, so `CrepCf : M ⥤ M_cf` is an ordinary relative functor;
* `qNat : Q ⟶ 𝟭`, `jQNat : Q ⟶ C ⋙ I` with weak components: the natural weak zigzag
  `I C ← Q → 1_M`;
* `QcfFunctor : M_cf ⥤ M_cf` (the restriction of `Q`, which really lands in `M_cf`), with
  `qcfNat : Q|_{M_cf} ⟶ 𝟭` and `jcfNat : Q|_{M_cf} ⟶ I ⋙ C`, componentwise weak: the zigzag
  `C I ← Q|_{M_cf} → 1_{M_cf}`.

All maps are the original factorization maps; only ordinary naturality is used.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open SimplicialModelFunctionComplex

variable {M : Type u} [Category.{v} M] [ModelCategory M]
  (F₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (F₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))

/-- `q : Q ⟶ 𝟭`. -/
noncomputable def qNat : Q F₁ ⟶ 𝟭 M where
  app := q F₁
  naturality _ _ f := q_naturality F₁ f

instance weakEquivalence_q (A : M) : WeakEquivalence (q F₁ A) :=
  (weakEquivalence_iff _).2 (q_trivialFibration F₁ A).2

instance weakEquivalence_j (X : M) : WeakEquivalence (j F₂ X) :=
  (weakEquivalence_iff _).2 (j_trivialCofibration F₂ X).2

/-- `Q` preserves weak maps. -/
theorem weakEquivalence_Q_map {A B : M} (f : A ⟶ B) [WeakEquivalence f] :
    WeakEquivalence ((Q F₁).map f) :=
  weakEquivalence_of_postcomp_of_fac (q_naturality F₁ f)

/-- `R` preserves weak maps. -/
theorem weakEquivalence_R_map {X Y : M} (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence ((R F₂).map f) :=
  weakEquivalence_of_precomp_of_fac (j_naturality F₂ f).symm

/-- **`C = R Q` preserves weak maps**: `CrepCf : M ⥤ M_cf` is an ordinary relative functor. -/
theorem weakEquivalence_Crep_map {A B : M} (f : A ⟶ B) [WeakEquivalence f] :
    WeakEquivalence ((Crep F₁ F₂).map f) := by
  have := weakEquivalence_Q_map F₁ f
  exact weakEquivalence_R_map F₂ ((Q F₁).map f)

lemma weakEquivalence_CrepCf_map {A B : M} (f : A ⟶ B) [WeakEquivalence f] :
    WeakEquivalence ((CrepCf F₁ F₂).map f).hom :=
  weakEquivalence_Crep_map F₁ F₂ f

/-- `j_Q : Q ⟶ I C`, the left leg of the zigzag `I C ← Q → 1_M`. -/
noncomputable def jQNat : Q F₁ ⟶ CrepCf F₁ F₂ ⋙ (cfProperty M).ι where
  app A := j F₂ ((Q F₁).obj A)
  naturality _ _ f := j_naturality F₂ ((Q F₁).map f)

instance weakEquivalence_jQNat_app (A : M) : WeakEquivalence ((jQNat F₁ F₂).app A) :=
  weakEquivalence_j F₂ _

instance weakEquivalence_qNat_app (A : M) : WeakEquivalence ((qNat F₁).app A) :=
  weakEquivalence_q F₁ A

/-- For bifibrant `A`, `Q A` is again bifibrant. -/
lemma cfProperty_Q (A : Mcf M) : cfProperty M ((Q F₁).obj A.obj) := by
  refine ⟨isCofibrant_Q F₁ A.obj, ?_⟩
  have : IsFibrant A.obj := A.property.2
  have : Fibration (q F₁ A.obj) := (fibration_iff _).2 (q_trivialFibration F₁ A.obj).1
  have : Fibration (terminal.from A.obj) := (isFibrant_iff A.obj).1 inferInstance
  rw [isFibrant_iff]
  have e : terminal.from ((Q F₁).obj A.obj) = q F₁ A.obj ≫ terminal.from A.obj :=
    terminal.hom_ext _ _
  rw [e]
  infer_instance

/-- **The restricted `Q` really takes values in `M_cf`.** -/
noncomputable def QcfFunctor : Mcf M ⥤ Mcf M :=
  (cfProperty M).lift ((cfProperty M).ι ⋙ Q F₁) (cfProperty_Q F₁)

/-- `q : Q|_{M_cf} ⟶ 𝟭_{M_cf}`. -/
noncomputable def qcfNat : QcfFunctor F₁ ⟶ 𝟭 (Mcf M) where
  app A := ObjectProperty.homMk (q F₁ A.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (q_naturality F₁ f.hom)

/-- `j_Q : Q|_{M_cf} ⟶ C I`. -/
noncomputable def jcfNat : QcfFunctor F₁ ⟶ (cfProperty M).ι ⋙ CrepCf F₁ F₂ where
  app A := ObjectProperty.homMk (j F₂ ((Q F₁).obj A.obj))
  naturality _ _ f := ObjectProperty.hom_ext _ (j_naturality F₂ ((Q F₁).map f.hom))

instance weakEquivalence_qcfNat_app (A : Mcf M) : WeakEquivalence ((qcfNat F₁).app A).hom :=
  weakEquivalence_q F₁ A.obj

instance weakEquivalence_jcfNat_app (A : Mcf M) :
    WeakEquivalence ((jcfNat F₁ F₂).app A).hom :=
  weakEquivalence_j F₂ _

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
