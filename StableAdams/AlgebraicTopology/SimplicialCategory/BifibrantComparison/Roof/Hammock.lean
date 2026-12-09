module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.RestrictedEnds
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.Concatenation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.NerveZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Roofs as `- + -` hammocks

For the retained categories
`ReducedFreeAlgebraMonad.MixedConv.Wq`, `Zq` with `C = 𝓜_cf`
(`SimplicialModelFunctionComplex.McfS M`), `W` the ordinary weak maps, `TF`, `TC` the trivial fibrations and trivial
cofibrations:

* `Phi : 𝒲_q(- + -; X, Y) ⥤ URoof` reads a hammock as a roof, `Psi : URoof ⥤ 𝒲_q(- + -; X, Y)`
  writes a roof as a hammock (`HammockWordSplitting.HSplit.mkPre`), and `eps : Phi ⋙ Psi ⟶ 𝟭` (components
  `eqToHom`); all three restrict to `Z_q(X, Y)` and restricted roofs;
* `isZigzagInverse_ι` / `weak_ι`: **the actual full inclusion `Z_q(X, Y) ⥤ 𝒲_q(- + -; X, Y)`
  induces a weak equivalence of nerves, with the inverse `N(Phi ⋙ R ⋙ Psi)` up to finite
  zigzags of simplicial homotopies.**
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.NZ
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

variable (M) in
/-- Ordinary weak maps of `𝓜_cf`. -/
def Wc : MorphismProperty (McfS M) := fun _ _ f => weakEquivalences M f.hom

variable (M) in
/-- Trivial fibrations of `𝓜_cf`. -/
def TFc : MorphismProperty (McfS M) := fun _ _ f => trivialFibrations M f.hom

variable (M) in
/-- Trivial cofibrations of `𝓜_cf`. -/
def TCc : MorphismProperty (McfS M) := fun _ _ f => trivialCofibrations M f.hom

instance : (Wc M).IsMultiplicative where
  id_mem X := (weakEquivalences M).id_mem X.obj
  comp_mem f g hf hg := (weakEquivalences M).comp_mem _ _ hf hg

/-- The constant-simplex functor of `𝓜_cf` is that of `M`. -/
lemma degF_McfS (q : ℕ) {A B : McfS M} (f : A ⟶ B) :
    ((degF (C := McfS M) q).map f : (sHom A.obj B.obj).obj (op ⦋q⦌)) =
      (degF (C := M) q).map f.hom := rfl

section Ham

variable (q : ℕ) (X Y : McfS M)

/-- The hammock category `𝒲_q(- + -; X, Y)`. -/
abbrev WH := ReducedFreeAlgebraMonad.MixedConv.Wq (Wc M) q mpm (toDeg q X) (toDeg q Y)

/-- The vertices `1` and `2`. -/
abbrev v1 : Vtx mpm := (⟨0, by decide⟩ : Fin mpm.n).succ
abbrev v2 : Vtx mpm := (⟨2, by decide⟩ : Fin mpm.n).castSucc

variable {q X Y}

/-- The middle forward column. -/
abbrev midF (A : WH q X Y) : A.G.obj v1 ⟶ A.G.obj v2 :=
  A.G.map (fwdGen mpm ⟨1, by decide⟩ rfl)

lemma hl (A : WH q X Y) : DegreewiseHammockComparison.Hammock.Wq (Wc M) q (leftBwd (Wc M) q A) :=
  A.bwd _ rfl

lemma hr (A : WH q X Y) : DegreewiseHammockComparison.Hammock.Wq (Wc M) q (rightBwd (Wc M) q A) :=
  A.bwd _ rfl

/-- The underlying left leg. -/
def a0 (A : WH q X Y) : unDeg (A.G.obj v1) ⟶ unDeg (A.G.obj (toV 0)) :=
  Classical.choose (show ∃ f : unDeg (A.G.obj v1) ⟶ unDeg (A.G.obj (toV 0)),
    (Wc M) f ∧ (degF (C := McfS M) q).map f = leftBwd (Wc M) q A from hl A)

/-- The underlying right leg. -/
def b0 (A : WH q X Y) : unDeg (A.G.obj (toV (Fin.last 3))) ⟶ unDeg (A.G.obj v2) :=
  Classical.choose (show ∃ f : unDeg (A.G.obj (toV (Fin.last 3))) ⟶ unDeg (A.G.obj v2),
    (Wc M) f ∧ (degF (C := McfS M) q).map f = rightBwd (Wc M) q A from hr A)

lemma a0_spec (A : WH q X Y) :
    (Wc M) (a0 A) ∧ (degF (C := McfS M) q).map (a0 A) = leftBwd (Wc M) q A :=
  Classical.choose_spec (show ∃ f : unDeg (A.G.obj v1) ⟶ unDeg (A.G.obj (toV 0)),
    (Wc M) f ∧ (degF (C := McfS M) q).map f = leftBwd (Wc M) q A from hl A)

lemma b0_spec (A : WH q X Y) :
    (Wc M) (b0 A) ∧ (degF (C := McfS M) q).map (b0 A) = rightBwd (Wc M) q A :=
  Classical.choose_spec (show ∃ f : unDeg (A.G.obj (toV (Fin.last 3))) ⟶ unDeg (A.G.obj v2),
    (Wc M) f ∧ (degF (C := McfS M) q).map f = rightBwd (Wc M) q A from hr A)

omit [SimplicialCategory M] in
lemma weak_eqToHom {A B : M} (h : A = B) : weakEquivalences M (eqToHom h) := by
  subst h; exact (weakEquivalences M).id_mem _

lemma eqToHom_hom_McfS {A B : McfS M} (h : A = B) :
    (eqToHom h).hom = eqToHom (congrArg (fun Z : McfS M => (Z.obj : M)) h) := by
  subst h; rfl

/-- The source equation in `𝓜_cf`. -/
abbrev srcE (A : WH q X Y) : unDeg (A.G.obj (toV 0)) = X := A.src

/-- The target equation in `𝓜_cf`. -/
abbrev tgtE (A : WH q X Y) : unDeg (A.G.obj (toV (Fin.last 3))) = Y := A.tgt

/-- **A hammock as a roof.** -/
def PhiObj (A : WH q X Y) : URoof q X.obj Y.obj where
  U := (unDeg (A.G.obj v1)).obj
  V := (unDeg (A.G.obj v2)).obj
  hU := (unDeg (A.G.obj v1)).property
  hV := (unDeg (A.G.obj v2)).property
  a := (a0 A ≫ eqToHom (srcE A)).hom
  ha := (weakEquivalences M).comp_mem _ _ (a0_spec A).1 (by
    rw [eqToHom_hom_McfS]; exact weak_eqToHom _)
  f := midF A
  b := (eqToHom (tgtE A).symm ≫ b0 A).hom
  hb := (weakEquivalences M).comp_mem _ _ (by
    rw [eqToHom_hom_McfS]; exact weak_eqToHom _) (b0_spec A).1

/-- The underlying vertical map at an inner vertex. -/
def vv {A B : WH q X Y} (h : A ⟶ B) (i : Vtx mpm) : unDeg (A.G.obj i) ⟶ unDeg (B.G.obj i) :=
  Classical.choose (show ∃ f : unDeg (A.G.obj i) ⟶ unDeg (B.G.obj i),
    (Wc M) f ∧ (degF (C := McfS M) q).map f = (h : HamHom A B).v i from (h : HamHom A B).mem i)

lemma vv_spec {A B : WH q X Y} (h : A ⟶ B) (i : Vtx mpm) :
    (Wc M) (vv h i) ∧ (degF (C := McfS M) q).map (vv h i) = (h : HamHom A B).v i :=
  Classical.choose_spec (show ∃ f : unDeg (A.G.obj i) ⟶ unDeg (B.G.obj i),
    (Wc M) f ∧ (degF (C := McfS M) q).map f = (h : HamHom A B).v i from (h : HamHom A B).mem i)

lemma Phi_wa {A B : WH q X Y} (h : A ⟶ B) :
    vv h v1 ≫ a0 B ≫ eqToHom (srcE B) = a0 A ≫ eqToHom (srcE A) := by
  apply DT.degF_injective (C := McfS M) q
  simp only [Functor.map_comp, eqToHom_map]
  rw [(vv_spec h v1).2, (a0_spec B).2, (a0_spec A).2]
  have hn := (h : HamHom A B).nat (bwdGen mpm ⟨0, by decide⟩ rfl)
  have hs := (h : HamHom A B).src
  change leftBwd (Wc M) q A ≫ (h : HamHom A B).v (toV 0) =
    (h : HamHom A B).v v1 ≫ leftBwd (Wc M) q B at hn
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn.symm)).trans
    ((Category.assoc _ _ _).trans (congrArg (leftBwd (Wc M) q A ≫ ·)
      ((congrArg (· ≫ _) hs).trans (eqToHom_trans _ _))))

lemma Phi_wb {A B : WH q X Y} (h : A ⟶ B) :
    (eqToHom (tgtE A).symm ≫ b0 A) ≫ vv h v2 = eqToHom (tgtE B).symm ≫ b0 B := by
  apply DT.degF_injective (C := McfS M) q
  simp only [Functor.map_comp, eqToHom_map]
  rw [(vv_spec h v2).2, (b0_spec B).2, (b0_spec A).2]
  have hn := (h : HamHom A B).nat (bwdGen mpm ⟨2, by decide⟩ rfl)
  have ht := (h : HamHom A B).tgt
  change rightBwd (Wc M) q A ≫ (h : HamHom A B).v v2 =
    (h : HamHom A B).v (toV (Fin.last 3)) ≫ rightBwd (Wc M) q B at hn
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ rightBwd (Wc M) q B)
      ((congrArg (_ ≫ ·) ht).trans (eqToHom_trans _ _))))

lemma Phi_wf {A B : WH q X Y} (h : A ⟶ B) :
    asDeg q (show (sHom (unDeg (A.G.obj v1)).obj (unDeg (A.G.obj v2)).obj).obj (op ⦋q⦌)
        from midF A) ≫ dq q (vv h v2).hom =
      dq q (vv h v1).hom ≫ asDeg q (show (sHom (unDeg (B.G.obj v1)).obj
        (unDeg (B.G.obj v2)).obj).obj (op ⦋q⦌) from midF B) := by
  have e1 := (vv_spec h v1).2
  have e2 := (vv_spec h v2).2
  change midF A ≫ (degF (C := McfS M) q).map (vv h v2) =
    (degF (C := McfS M) q).map (vv h v1) ≫ midF B
  exact ((congrArg (midF A ≫ ·) e2).trans ((h : HamHom A B).nat _)).trans
    (congrArg (· ≫ midF B) e1.symm)

lemma vv_id (A : WH q X Y) (i : Vtx mpm) : vv (𝟙 A) i = 𝟙 _ := by
  apply DT.degF_injective (C := McfS M) q
  exact (vv_spec (𝟙 A) i).2.trans ((degF (C := McfS M) q).map_id _).symm

lemma vv_comp {A B E : WH q X Y} (h : A ⟶ B) (h' : B ⟶ E) (i : Vtx mpm) :
    vv (h ≫ h') i = vv h i ≫ vv h' i := by
  apply DT.degF_injective (C := McfS M) q
  exact (vv_spec (h ≫ h') i).2.trans ((congrArg₂ (· ≫ ·) (vv_spec h i).2.symm
    (vv_spec h' i).2.symm).trans ((degF (C := McfS M) q).map_comp _ _).symm)

variable (q X Y) in
/-- **`Phi`: a `- + -` hammock read as a roof.** -/
def Phi : WH q X Y ⥤ URoof q X.obj Y.obj where
  obj := PhiObj
  map h :=
    { α := (vv h v1).hom
      β := (vv h v2).hom
      hα := (vv_spec h v1).1
      hβ := (vv_spec h v2).1
      wa := congrArg InducedCategory.Hom.hom (Phi_wa h)
      wb := congrArg InducedCategory.Hom.hom (Phi_wb h)
      wf := Phi_wf h }
  map_id A := URoof.hom_ext (by
      change (vv (𝟙 A) v1).hom = 𝟙 _
      rw [vv_id]; rfl) (by
      change (vv (𝟙 A) v2).hom = 𝟙 _
      rw [vv_id]; rfl)
  map_comp h h' := URoof.hom_ext (by
      change (vv (h ≫ h') v1).hom = (vv h v1).hom ≫ (vv h' v1).hom
      rw [vv_comp]; rfl) (by
      change (vv (h ≫ h') v2).hom = (vv h v2).hom ≫ (vv h' v2).hom
      rw [vv_comp]; rfl)

/-! ### Roofs as hammocks -/

/-- The bifibrant objects of a roof, in `𝓜_cf`. -/
abbrev cU (R : URoof q X.obj Y.obj) : McfS M := ⟨R.U, R.hU⟩
abbrev cV (R : URoof q X.obj Y.obj) : McfS M := ⟨R.V, R.hV⟩

/-- The vertex objects `X, U, V, Y`. -/
def ob (R : URoof q X.obj Y.obj) : Fin (mpm.n + 1) → Deg (McfS M) q :=
  ![toDeg q X, toDeg q (cU R), toDeg q (cV R), toDeg q Y]

/-- The forward column. -/
def cfR (R : URoof q X.obj Y.obj) :
    ∀ p : Fin mpm.n, mpm.s p = true → (ob R p.castSucc ⟶ ob R p.succ) := fun p h =>
  match p, h with
  | ⟨0, _⟩, h => absurd h (fun h' => by cases h')
  | ⟨1, _⟩, _ => R.f
  | ⟨2, _⟩, h => absurd h (fun h' => by cases h')

/-- The backward columns. -/
def cbR (R : URoof q X.obj Y.obj) :
    ∀ p : Fin mpm.n, mpm.s p = false → (ob R p.succ ⟶ ob R p.castSucc) := fun p h =>
  match p, h with
  | ⟨0, _⟩, _ => (degF (C := McfS M) q).map (InducedCategory.homMk R.a : cU R ⟶ X)
  | ⟨1, _⟩, h => absurd h (fun h' => by cases h')
  | ⟨2, _⟩, _ => (degF (C := McfS M) q).map (InducedCategory.homMk R.b : Y ⟶ cV R)

/-- The prefunctor of a roof. -/
def preR (R : URoof q X.obj Y.obj) : Vtx mpm ⥤q Deg (McfS M) q :=
  HammockWordSplitting.HSplit.mkPre (ob R) (cfR R) (cbR R)

lemma preR_bwd (R : URoof q X.obj Y.obj) {i j : Vtx mpm} (e : i ⟶ j) (he : sign e = false) :
    DegreewiseHammockComparison.Hammock.Wq (Wc M) q ((preR R).map e) := by
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · exact absurd (h.symm.trans he) (by decide)
  · rw [show (⟨p, Or.inr ⟨h, rfl, rfl⟩⟩ : Gen mpm p.succ p.castSucc) = bwdGen mpm p h from rfl,
      preR, HammockWordSplitting.HSplit.mkPre_map_bwd]
    match p, h with
    | ⟨0, _⟩, _ => exact ⟨InducedCategory.homMk R.a, R.ha, rfl⟩
    | ⟨1, _⟩, h => exact absurd h (fun h' => by cases h')
    | ⟨2, _⟩, _ => exact ⟨InducedCategory.homMk R.b, R.hb, rfl⟩

/-- **A roof as a `- + -` hammock.** -/
def PsiObj (R : URoof q X.obj Y.obj) : WH q X Y where
  G := preR R
  src := rfl
  tgt := rfl
  bwd e he := preR_bwd R e he

/-- The vertical maps of a map of roofs. -/
def vR {R R' : URoof q X.obj Y.obj} (m : R ⟶ R') : ∀ i : Fin (mpm.n + 1), ob R i ⟶ ob R' i :=
  fun i => match i with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => (degF (C := McfS M) q).map (InducedCategory.homMk m.α : cU R ⟶ cU R')
  | ⟨2, _⟩ => (degF (C := McfS M) q).map (InducedCategory.homMk m.β : cV R ⟶ cV R')
  | ⟨3, _⟩ => 𝟙 _
  | ⟨n + 4, h⟩ => absurd h (by change ¬ n + 4 < 4; omega)

lemma vR_mem {R R' : URoof q X.obj Y.obj} (m : R ⟶ R') (i : Fin (mpm.n + 1)) :
    DegreewiseHammockComparison.Hammock.Wq (Wc M) q (vR m i) := by
  match i with
  | ⟨0, _⟩ => exact (DegreewiseHammockComparison.Hammock.Wq (Wc M) q).id_mem _
  | ⟨1, _⟩ => exact ⟨InducedCategory.homMk m.α, m.hα, rfl⟩
  | ⟨2, _⟩ => exact ⟨InducedCategory.homMk m.β, m.hβ, rfl⟩
  | ⟨3, _⟩ => exact (DegreewiseHammockComparison.Hammock.Wq (Wc M) q).id_mem _
  | ⟨n + 4, h⟩ => exact absurd h (by change ¬ n + 4 < 4; omega)

lemma vR_nat {R R' : URoof q X.obj Y.obj} (m : R ⟶ R') {i j : Vtx mpm} (e : i ⟶ j) :
    (preR R).map e ≫ vR m j = vR m i ≫ (preR R').map e := by
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · rw [show (⟨p, Or.inl ⟨h, rfl, rfl⟩⟩ : Gen mpm p.castSucc p.succ) = fwdGen mpm p h from rfl,
      ]
    dsimp only [preR]
    rw [HammockWordSplitting.HSplit.mkPre_map_fwd, HammockWordSplitting.HSplit.mkPre_map_fwd]
    match p, h with
    | ⟨0, _⟩, h => exact absurd h (fun h' => by cases h')
    | ⟨1, _⟩, _ => exact m.wf
    | ⟨2, _⟩, h => exact absurd h (fun h' => by cases h')
  · rw [show (⟨p, Or.inr ⟨h, rfl, rfl⟩⟩ : Gen mpm p.succ p.castSucc) = bwdGen mpm p h from rfl,
      ]
    dsimp only [preR]
    rw [HammockWordSplitting.HSplit.mkPre_map_bwd, HammockWordSplitting.HSplit.mkPre_map_bwd]
    match p, h with
    | ⟨0, _⟩, _ =>
      change (degF (C := McfS M) q).map (InducedCategory.homMk R.a : cU R ⟶ X) ≫ 𝟙 _ =
        (degF (C := McfS M) q).map (InducedCategory.homMk m.α : cU R ⟶ cU R') ≫
          (degF (C := McfS M) q).map (InducedCategory.homMk R'.a : cU R' ⟶ X)
      rw [Category.comp_id]
      have e : (InducedCategory.homMk R.a : cU R ⟶ X) =
          (InducedCategory.homMk m.α : cU R ⟶ cU R') ≫ (InducedCategory.homMk R'.a : cU R' ⟶ X) := by
        ext; exact m.wa.symm
      exact (congrArg (degF (C := McfS M) q).map e).trans ((degF (C := McfS M) q).map_comp _ _)
    | ⟨1, _⟩, h => exact absurd h (fun h' => by cases h')
    | ⟨2, _⟩, _ =>
      change (degF (C := McfS M) q).map (InducedCategory.homMk R.b : Y ⟶ cV R) ≫
          (degF (C := McfS M) q).map (InducedCategory.homMk m.β : cV R ⟶ cV R') =
        𝟙 _ ≫ (degF (C := McfS M) q).map (InducedCategory.homMk R'.b : Y ⟶ cV R')
      rw [Category.id_comp]
      have e : (InducedCategory.homMk R.b : Y ⟶ cV R) ≫ (InducedCategory.homMk m.β : cV R ⟶ cV R') =
          (InducedCategory.homMk R'.b : Y ⟶ cV R') := by
        ext; exact m.wb
      exact ((degF (C := McfS M) q).map_comp _ _).symm.trans (congrArg (degF (C := McfS M) q).map e)

variable (q X Y) in
/-- **`Psi`: a roof written as a `- + -` hammock.** -/
def Psi : URoof q X.obj Y.obj ⥤ WH q X Y where
  obj := PsiObj
  map m :=
    { v := vR m
      mem := vR_mem m
      nat := vR_nat m
      src := (eqToHom_refl _ _).symm
      tgt := (eqToHom_refl _ _).symm }
  map_id R := by
    apply StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord.hom_ext
    intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact (degF (C := McfS M) q).map_id _
    | ⟨2, _⟩ => exact (degF (C := McfS M) q).map_id _
    | ⟨3, _⟩ => rfl
    | ⟨n + 4, h⟩ => exact absurd h (by change ¬ n + 4 < 4; omega)
  map_comp {R R' R''} m m' := by
    apply StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord.hom_ext
    intro i
    match i with
    | ⟨0, _⟩ => exact (Category.comp_id _).symm
    | ⟨1, _⟩ => exact (degF (C := McfS M) q).map_comp (InducedCategory.homMk m.α : cU R ⟶ cU R') (InducedCategory.homMk m'.α : cU R' ⟶ cU R'')
    | ⟨2, _⟩ => exact (degF (C := McfS M) q).map_comp (InducedCategory.homMk m.β : cV R ⟶ cV R') (InducedCategory.homMk m'.β : cV R' ⟶ cV R'')
    | ⟨3, _⟩ => exact (Category.comp_id _).symm
    | ⟨n + 4, h⟩ => exact absurd h (by change ¬ n + 4 < 4; omega)

/-! ### The comparison `Phi ⋙ Psi ⟶ 𝟭` -/

lemma hob (A : WH q X Y) : ∀ i : Fin (mpm.n + 1), ob (PhiObj A) i = A.G.obj i := fun i =>
  match i with
  | ⟨0, _⟩ => A.src.symm
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => A.tgt.symm
  | ⟨n + 4, h⟩ => absurd h (by change ¬ n + 4 < 4; omega)

lemma Wq_eqToHom {a b : Deg (McfS M) q} (h : a = b) :
    DegreewiseHammockComparison.Hammock.Wq (Wc M) q (eqToHom h) := by
  subst h; exact (DegreewiseHammockComparison.Hammock.Wq (Wc M) q).id_mem _

lemma homMk_hom {A B : McfS M} (f : A ⟶ B) : InducedCategory.homMk f.hom = f := rfl

lemma eps_nat (A : WH q X Y) {i j : Vtx mpm} (e : i ⟶ j) :
    (preR (PhiObj A)).map e ≫ eqToHom (hob A j) = eqToHom (hob A i) ≫ A.G.map e := by
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · rw [show (⟨p, Or.inl ⟨h, rfl, rfl⟩⟩ : Gen mpm p.castSucc p.succ) = fwdGen mpm p h from rfl]
    dsimp only [preR]
    rw [HammockWordSplitting.HSplit.mkPre_map_fwd]
    match p, h with
    | ⟨0, _⟩, h => exact absurd h (fun h' => by cases h')
    | ⟨1, _⟩, _ => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | ⟨2, _⟩, h => exact absurd h (fun h' => by cases h')
  · rw [show (⟨p, Or.inr ⟨h, rfl, rfl⟩⟩ : Gen mpm p.succ p.castSucc) = bwdGen mpm p h from rfl]
    dsimp only [preR]
    rw [HammockWordSplitting.HSplit.mkPre_map_bwd]
    match p, h with
    | ⟨0, _⟩, _ =>
      have e1 : (degF (C := McfS M) q).map (a0 A ≫ eqToHom (srcE A)) =
          leftBwd (Wc M) q A ≫ eqToHom (srcE A) := by
        rw [Functor.map_comp, eqToHom_map, (a0_spec A).2]; rfl
      change (degF (C := McfS M) q).map (a0 A ≫ eqToHom (srcE A)) ≫ eqToHom A.src.symm =
        eqToHom rfl ≫ leftBwd (Wc M) q A
      rw [e1]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
        ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
    | ⟨1, _⟩, h => exact absurd h (fun h' => by cases h')
    | ⟨2, _⟩, _ =>
      have e1 : (degF (C := McfS M) q).map (eqToHom (tgtE A).symm ≫ b0 A) =
          eqToHom A.tgt.symm ≫ rightBwd (Wc M) q A := by
        rw [Functor.map_comp, eqToHom_map, (b0_spec A).2]; rfl
      change (degF (C := McfS M) q).map (eqToHom (tgtE A).symm ≫ b0 A) ≫ eqToHom rfl =
        eqToHom A.tgt.symm ≫ rightBwd (Wc M) q A
      rw [e1]
      exact Category.comp_id _

variable (q X Y) in
/-- **`Phi ⋙ Psi ⟶ 𝟭`**, with `eqToHom` components. -/
def eps : Phi q X Y ⋙ Psi q X Y ⟶ 𝟭 (WH q X Y) where
  app A :=
    { v := fun i => eqToHom (hob A i)
      mem := fun i => Wq_eqToHom (hob A i)
      nat := fun e => eps_nat A e
      src := rfl
      tgt := rfl }
  naturality A B h := by
    apply StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord.hom_ext
    intro i
    match i with
    | ⟨0, _⟩ =>
      change 𝟙 _ ≫ eqToHom B.src.symm = eqToHom A.src.symm ≫ (h : HamHom A B).v (toV 0)
      rw [(h : HamHom A B).src, eqToHom_trans, Category.id_comp]
    | ⟨1, _⟩ =>
      change (degF (C := McfS M) q).map (vv h v1) ≫ eqToHom rfl =
        eqToHom rfl ≫ (h : HamHom A B).v v1
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, (vv_spec h v1).2]
    | ⟨2, _⟩ =>
      change (degF (C := McfS M) q).map (vv h v2) ≫ eqToHom rfl =
        eqToHom rfl ≫ (h : HamHom A B).v v2
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, (vv_spec h v2).2]
    | ⟨3, _⟩ =>
      change 𝟙 _ ≫ eqToHom B.tgt.symm =
        eqToHom A.tgt.symm ≫ (h : HamHom A B).v (toV (Fin.last mpm.n))
      rw [(h : HamHom A B).tgt, eqToHom_trans, Category.id_comp]
    | ⟨n + 4, h⟩ => exact absurd h (by change ¬ n + 4 < 4; omega)

/-! ### Restriction to `Z_q(X, Y)` -/

variable (q X Y) in
/-- `Z_q(X, Y) ⊆ 𝒲_q(- + -; X, Y)`. -/
abbrev ZH := ReducedFreeAlgebraMonad.MixedConv.Zq (Wc M) (TFc M) (TCc M) q (toDeg q X) (toDeg q Y)

variable (q X Y) in
/-- **The actual full inclusion** `Z_q(X, Y) ⥤ 𝒲_q(- + -; X, Y)`. -/
abbrev ιH : ZH q X Y ⥤ WH q X Y := (roofProp (Wc M) (TFc M) (TCc M) q (toDeg q X) (toDeg q Y)).ι

omit [SimplicialCategory M] in
lemma tf_comp_eqToHom {A B B' : M} (x : A ⟶ B) (e : B = B') (hx : trivialFibrations M x) :
    trivialFibrations M (x ≫ eqToHom e) := by
  subst e; simpa using hx

omit [SimplicialCategory M] in
lemma tc_eqToHom_comp {A A' B : M} (e : A' = A) (x : A ⟶ B) (hx : trivialCofibrations M x) :
    trivialCofibrations M (eqToHom e ≫ x) := by
  subst e; simpa using hx

lemma Phi_restricted (A : ZH q X Y) : restricted q X.obj Y.obj (PhiObj A.obj) := by
  obtain ⟨⟨f, hf, ef⟩, ⟨g, hg, eg⟩⟩ := A.property
  have e1 : a0 A.obj = f :=
    DT.degF_injective (C := McfS M) q ((a0_spec A.obj).2.trans ef.symm)
  have e2 : b0 A.obj = g :=
    DT.degF_injective (C := McfS M) q ((b0_spec A.obj).2.trans eg.symm)
  refine ⟨?_, ?_⟩
  · change trivialFibrations M ((a0 A.obj).hom ≫ (eqToHom (srcE A.obj)).hom)
    rw [eqToHom_hom_McfS, e1]
    exact tf_comp_eqToHom _ _ hf
  · change trivialCofibrations M ((eqToHom (tgtE A.obj).symm).hom ≫ (b0 A.obj).hom)
    rw [eqToHom_hom_McfS, e2]
    exact tc_eqToHom_comp _ _ hg

lemma Psi_roof (R : RRoof q X.obj Y.obj) :
    roofProp (Wc M) (TFc M) (TCc M) q (toDeg q X) (toDeg q Y) (PsiObj R.obj) := by
  refine ⟨⟨InducedCategory.homMk R.obj.a, R.property.1, ?_⟩,
    ⟨InducedCategory.homMk R.obj.b, R.property.2, ?_⟩⟩
  · exact (HammockWordSplitting.HSplit.mkPre_map_bwd (w := mpm) (ob R.obj) (cfR R.obj) (cbR R.obj)
      ⟨0, by decide⟩ rfl).symm
  · exact (HammockWordSplitting.HSplit.mkPre_map_bwd (w := mpm) (ob R.obj) (cfR R.obj) (cbR R.obj)
      ⟨2, by decide⟩ rfl).symm

variable (q X Y) in
/-- `Phi` on `Z_q(X, Y)`. -/
def Phiz : ZH q X Y ⥤ RRoof q X.obj Y.obj :=
  (restricted q X.obj Y.obj).lift (ιH q X Y ⋙ Phi q X Y) Phi_restricted

variable (q X Y) in
/-- `Psi` on restricted roofs. -/
def Psiz : RRoof q X.obj Y.obj ⥤ ZH q X Y :=
  (roofProp (Wc M) (TFc M) (TCc M) q (toDeg q X) (toDeg q Y)).lift
    (incl q X.obj Y.obj ⋙ Psi q X Y) Psi_roof

variable (q X Y) in
/-- `Phi ⋙ Psi ⟶ 𝟭` on `Z_q(X, Y)`. -/
def epsz : Phiz q X Y ⋙ Psiz q X Y ⟶ 𝟭 (ZH q X Y) where
  app A := ObjectProperty.homMk ((eps q X Y).app A.obj)
  naturality A B f := ObjectProperty.hom_ext _ ((eps q X Y).naturality f.hom)

variable (D : SimplicialModelData M)

variable (q X Y) in
/-- The inverse `Phi ⋙ R ⋙ Psi` of the inclusion. -/
def invH : WH q X Y ⥤ ZH q X Y := Phi q X Y ⋙ Rres D X.property Y.property ⋙ Psiz q X Y

/-- For every `q` and
bifibrant `X`, `Y` (objects of `𝓜_cf`), the actual full inclusion
`Z_q(X, Y) ⥤ 𝒲_q(- + -; X, Y)` has the inverse `N(Phi ⋙ R ⋙ Psi)` up to finite zigzags of
simplicial homotopies. -/
theorem isZigzagInverse_ιH :
    IsZigzagInverse (nerveMap (ιH q X Y)) (nerveMap (invH q X Y D)) := by
  obtain ⟨h1, h2⟩ := isZigzagInverse_incl (q := q) D X.property Y.property
  refine ⟨?_, ?_⟩
  · have e : nerveMap (ιH q X Y) ≫ nerveMap (invH q X Y D) =
        nerveMap (Phiz q X Y) ≫ ((nerveMap (incl q X.obj Y.obj) ≫
          nerveMap (Rres D X.property Y.property)) ≫ nerveMap (Psiz q X Y)) := rfl
    rw [e]
    have h3 := zigzag_comp_left (nerveMap (Phiz q X Y)) (zigzag_comp_right (nerveMap (Psiz q X Y)) h1)
    rw [Category.id_comp] at h3
    exact Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.rel _ _ (cyl_natHtpy (epsz q X Y)))
  · have e : nerveMap (invH q X Y D) ≫ nerveMap (ιH q X Y) =
        nerveMap (Phi q X Y) ≫ ((nerveMap (Rres D X.property Y.property) ≫
          nerveMap (incl q X.obj Y.obj)) ≫ nerveMap (Psi q X Y)) := rfl
    rw [e]
    have h3 := zigzag_comp_left (nerveMap (Phi q X Y)) (zigzag_comp_right (nerveMap (Psi q X Y)) h2)
    rw [Category.id_comp] at h3
    exact Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.rel _ _ (cyl_natHtpy (eps q X Y)))

include D in
/-- **The actual full inclusion `Z_q(X, Y) ⥤ 𝒲_q(- + -; X, Y)` induces a weak equivalence of
ordinary nerves.** -/
theorem weak_ιH : SSetW.IsWeakEquivalence (nerveMap (ιH q X Y)) :=
  weak_of_isZigzagInverse (isZigzagInverse_ιH D)

/-! ### Strict naturality of the inclusion in `q` -/

end Ham

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd
