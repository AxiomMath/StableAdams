module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functorial factorizations for the `Q`-local model structure

In the setting `PuncturedCellRetraction.QLocalData` (`q-local-model-class-conventions`) under (A4), (A5), (A6):
the Bousfield–Friedlander second factorization of `q-local-second-factorization` is functorial.
For `f : X ⟶ Y`, with the chosen functorial factorization `Q f = v_f ∘ u_f` (old trivial
cofibration, old fibration), the comparison `c_f : X → Y ×_{QY} Z_f` is functorial in `f`
(`cArrow`), and the chosen functorial (cofibration, trivial fibration) factorization of `c_f`
gives `f = (pr ∘ k_f) ∘ i_f` with `i_f ∈ Cof ∩ W_Q` and `pr ∘ k_f ∈ Fib_Q`.

* `qFactTrivCof`: `FunctorialFactorizationData (Cof ∩ W_Q) Fib_Q`;
* `qLocFactCof`, `qLocFactTrivCof`: the two functorial factorizations of the model
  `TwoSidedNerveBarComparison.QLocalModel.modelCategory`, in its own classes.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

namespace QFact

/-- The resolution arrow `Q f`. -/
noncomputable abbrev qa (f : Arrow C) : Arrow C := D.Q.mapArrow.obj f

/-- The middle object `Z_f` of the chosen factorization of `Q f`. -/
noncomputable def Zf (f : Arrow C) : C := D.factTrivCof.Z.obj (qa D f)

/-- `u_f : Q X ⟶ Z_f`. -/
noncomputable def u (f : Arrow C) : D.Q.obj f.left ⟶ Zf D f := D.factTrivCof.i.app (qa D f)

/-- `v_f : Z_f ⟶ Q Y`. -/
noncomputable def v (f : Arrow C) : Zf D f ⟶ D.Q.obj f.right := D.factTrivCof.p.app (qa D f)

/-- `Z_φ`. -/
noncomputable def zMap {f g : Arrow C} (φ : f ⟶ g) : Zf D f ⟶ Zf D g :=
  D.factTrivCof.Z.map (D.Q.mapArrow.map φ)

lemma u_v (f : Arrow C) : u D f ≫ v D f = D.Q.map f.hom :=
  FunctorialFactorizationData.fac_app _

lemma u_nat {f g : Arrow C} (φ : f ⟶ g) : D.Q.map φ.left ≫ u D g = u D f ≫ zMap D φ :=
  D.factTrivCof.i.naturality (D.Q.mapArrow.map φ)

lemma v_nat {f g : Arrow C} (φ : f ⟶ g) : zMap D φ ≫ v D g = v D f ≫ D.Q.map φ.right :=
  D.factTrivCof.p.naturality (D.Q.mapArrow.map φ)

lemma zMap_id (f : Arrow C) : zMap D (𝟙 f) = 𝟙 _ := by
  unfold zMap
  rw [(D.Q.mapArrow).map_id, D.factTrivCof.Z.map_id]
  rfl

lemma zMap_comp {f g h : Arrow C} (φ : f ⟶ g) (ψ : g ⟶ h) :
    zMap D (φ ≫ ψ) = zMap D φ ≫ zMap D ψ := by
  unfold zMap
  rw [(D.Q.mapArrow).map_comp, D.factTrivCof.Z.map_comp]
  rfl

/-- The pullback `Y ×_{QY} Z_f`. -/
noncomputable abbrev P (f : Arrow C) : C := pullback (D.η.app f.right) (v D f)

lemma c_w (f : Arrow C) :
    f.hom ≫ D.η.app f.right = (D.η.app f.left ≫ u D f) ≫ v D f := by
  rw [Category.assoc, u_v]
  exact unit_square D f.hom

/-- The comparison `c_f : X ⟶ Y ×_{QY} Z_f`. -/
noncomputable def c (f : Arrow C) : f.left ⟶ P D f :=
  pullback.lift f.hom (D.η.app f.left ≫ u D f) (c_w D f)

@[reassoc (attr := simp)]
lemma c_fst (f : Arrow C) : c D f ≫ pullback.fst _ _ = f.hom := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma c_snd (f : Arrow C) : c D f ≫ pullback.snd _ _ = D.η.app f.left ≫ u D f :=
  pullback.lift_snd _ _ _

/-- The induced map of pullbacks. -/
noncomputable def pMap {f g : Arrow C} (φ : f ⟶ g) : P D f ⟶ P D g :=
  pullback.map _ _ _ _ φ.right (zMap D φ) (D.Q.map φ.right)
    (D.η.naturality φ.right).symm (v_nat D φ).symm

@[reassoc (attr := simp)]
lemma pMap_fst {f g : Arrow C} (φ : f ⟶ g) :
    pMap D φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.right := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma pMap_snd {f g : Arrow C} (φ : f ⟶ g) :
    pMap D φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ zMap D φ := pullback.lift_snd _ _ _

lemma c_naturality {f g : Arrow C} (φ : f ⟶ g) : φ.left ≫ c D g = c D f ≫ pMap D φ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, c_fst, pMap_fst, c_fst_assoc]
    exact Arrow.w φ
  · simp only [Category.assoc, c_snd, pMap_snd, c_snd_assoc]
    have h1 : φ.left ≫ D.η.app g.left = D.η.app f.left ≫ D.Q.map φ.left := D.η.naturality φ.left
    rw [reassoc_of% h1, u_nat]

/-- The comparison arrows `c_f`, as a functor. -/
noncomputable def cArrow : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (c D f)
  map φ := Arrow.homMk φ.left (pMap D φ) (c_naturality D φ)
  map_id f := by
    ext
    · rfl
    · apply pullback.hom_ext
      · simp
      · simp [zMap_id]
  map_comp φ ψ := by
    ext
    · rfl
    · apply pullback.hom_ext
      · simp
      · simp [zMap_comp]

/-- The middle object `U_f` of the chosen factorization of `c_f`. -/
noncomputable def U (f : Arrow C) : C := D.factCof.Z.obj ((cArrow D).obj f)

/-- `i_f : X ⟶ U_f`. -/
noncomputable def ii (f : Arrow C) : f.left ⟶ U D f := D.factCof.i.app ((cArrow D).obj f)

/-- `k_f : U_f ⟶ Y ×_{QY} Z_f`. -/
noncomputable def kk (f : Arrow C) : U D f ⟶ P D f := D.factCof.p.app ((cArrow D).obj f)

/-- `U_φ`. -/
noncomputable def uMap {f g : Arrow C} (φ : f ⟶ g) : U D f ⟶ U D g :=
  D.factCof.Z.map ((cArrow D).map φ)

lemma ii_kk (f : Arrow C) : ii D f ≫ kk D f = c D f := FunctorialFactorizationData.fac_app _

lemma ii_nat {f g : Arrow C} (φ : f ⟶ g) : φ.left ≫ ii D g = ii D f ≫ uMap D φ :=
  D.factCof.i.naturality ((cArrow D).map φ)

lemma kk_nat {f g : Arrow C} (φ : f ⟶ g) : uMap D φ ≫ kk D g = kk D f ≫ pMap D φ :=
  D.factCof.p.naturality ((cArrow D).map φ)

end QFact

open QFact

/-- **The functorial Bousfield–Friedlander second factorization** into `Cof ∩ W_Q` followed by
`Fib_Q`. -/
noncomputable def qFactTrivCof (h4 : D.A4) (h5 : D.A5) (h6 : D.A6) :
    FunctorialFactorizationData (cofibrations C ⊓ D.WQ) D.FibQ where
  Z := cArrow D ⋙ D.factCof.Z
  i := { app f := ii D f
         naturality _ _ φ := ii_nat D φ }
  p := { app f := kk D f ≫ pullback.fst _ _
         naturality f g φ := by
           change uMap D φ ≫ kk D g ≫ pullback.fst _ _ = (kk D f ≫ pullback.fst _ _) ≫ φ.right
           rw [reassoc_of% (kk_nat D φ), pMap_fst, Category.assoc] }
  fac := by
    ext f
    change ii D f ≫ kk D f ≫ pullback.fst _ _ = f.hom
    rw [reassoc_of% (ii_kk D f), c_fst]
  hi f := by
    obtain ⟨-, -, hi, hiQ, -⟩ := q_local_second_factorization_of D h4 h5 (A6Pullback_of_A6 D h6)
      f.hom (u D f) (v D f) (D.factTrivCof.hi _) (D.factTrivCof.hp _) (u_v D f)
      (c D f) (c_fst D f) (c_snd D f) (ii D f) (kk D f) (ii_kk D f)
      (D.factCof.hi _) (D.factCof.hp _)
    exact ⟨hi, hiQ⟩
  hp f := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hF, -⟩ := q_local_second_factorization_of D h4 h5
      (A6Pullback_of_A6 D h6)
      f.hom (u D f) (v D f) (D.factTrivCof.hi _) (D.factTrivCof.hp _) (u_v D f)
      (c D f) (c_fst D f) (c_snd D f) (ii D f) (kk D f) (ii_kk D f)
      (D.factCof.hi _) (D.factCof.hp _)
    exact hF

/-- The chosen (cofibration, trivial fibration) functorial factorization, in the classes of the
`Q`-local model structure. -/
noncomputable def qLocFactCof (h4 : D.A4) (h5 : D.A5) (h6 : D.A6) :
    letI := TwoSidedNerveBarComparison.QLocalModel.modelCategory h4 h5 h6
    FunctorialFactorizationData (cofibrations (TwoSidedNerveBarComparison.QLocalModel.QLoc D))
      (trivialFibrations (TwoSidedNerveBarComparison.QLocalModel.QLoc D)) :=
  letI := TwoSidedNerveBarComparison.QLocalModel.modelCategory h4 h5 h6
  { Z := D.factCof.Z
    i := D.factCof.i
    p := D.factCof.p
    fac := D.factCof.fac
    hi := D.factCof.hi
    hp := fun f => by
      have e : (trivialFibrations (TwoSidedNerveBarComparison.QLocalModel.QLoc D) : MorphismProperty C) =
          trivialFibrations C := QLocalData.fibQ_inf_wQ_eq D h4
      exact (congrArg (fun W : MorphismProperty C => W (D.factCof.p.app f)) e).mpr
        (D.factCof.hp f) }

/-- The functorial second factorization, in the classes of the `Q`-local model structure. -/
noncomputable def qLocFactTrivCof (h4 : D.A4) (h5 : D.A5) (h6 : D.A6) :
    letI := TwoSidedNerveBarComparison.QLocalModel.modelCategory h4 h5 h6
    FunctorialFactorizationData (trivialCofibrations (TwoSidedNerveBarComparison.QLocalModel.QLoc D))
      (fibrations (TwoSidedNerveBarComparison.QLocalModel.QLoc D)) :=
  qFactTrivCof D h4 h5 h6

end StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
