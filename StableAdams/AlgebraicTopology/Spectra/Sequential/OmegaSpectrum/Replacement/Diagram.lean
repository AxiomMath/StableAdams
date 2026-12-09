module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Ω-spectrum replacement diagram `Q`

* Pointed topological spaces `PtTop`, the based loop functor `Ω Y = Path y y` (compact-open
  topology), and iterates `Ω⁰ Y = Y`, `Ωⁱ⁺¹ Y = Ωⁱ (Ω Y)`.
* The pointed singular complex `Sing : PtTop ⥤ PtSSet` (basepoint the constant simplices).
* For a simplicial spectrum `E`: the realized adjoints `αₙ` are pointed, so there is the diagram
  `A_{n,i} = Sing Ωⁱ |E_{n+i}|`, `t_{n,i} = Sing Ωⁱ α_{n+i} : A_{n,i} → A_{n,i+1}`, its colimit
  `Q E_n = colim_i A_{n,i}`, and the natural map `E_n → Sing |E_n| = A_{n,0} → Q E_n`.
-/

open CategoryTheory Limits Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-- Pointed topological spaces. -/
structure PtTop : Type (u + 1) where
  /-- the space -/
  X : TopCat.{u}
  /-- the basepoint -/
  pt : X

namespace PtTop

/-- Based continuous maps. -/
@[ext]
structure Hom (A B : PtTop.{u}) where
  /-- the map -/
  f : C(A.X, B.X)
  map_pt : f A.pt = B.pt

instance : Category PtTop.{u} where
  Hom := Hom
  id A := ⟨ContinuousMap.id _, rfl⟩
  comp g h := ⟨h.f.comp g.f, by simp [g.map_pt, h.map_pt]⟩

@[simp] lemma id_f (A : PtTop.{u}) : (𝟙 A : Hom A A).f = ContinuousMap.id _ := rfl
@[simp] lemma comp_f {A B C : PtTop.{u}} (g : A ⟶ B) (h : B ⟶ C) :
    (g ≫ h : Hom A C).f = h.f.comp g.f := rfl

@[ext] lemma hom_ext {A B : PtTop.{u}} {g h : A ⟶ B} (e : g.f = h.f) : g = h := Hom.ext e

/-- The based loop space `Ω (Y, y) = (Path y y, refl)`. -/
noncomputable def loop (A : PtTop.{u}) : PtTop.{u} :=
  ⟨TopCat.of (Path A.pt A.pt), Path.refl A.pt⟩

/-- `Ω` on based maps. -/
noncomputable def loopMap {A B : PtTop.{u}} (g : A ⟶ B) : loop A ⟶ loop B where
  f := ⟨fun γ => (γ.map g.f.continuous).cast g.map_pt.symm g.map_pt.symm,
    Path.continuous_uncurry_iff.1 (g.f.continuous.comp
      (continuous_eval.comp (continuous_fst.prodMk continuous_snd) :
        Continuous fun p : Path A.pt A.pt × unitInterval => p.1 p.2))⟩
  map_pt := by
    apply Path.ext
    funext t
    exact g.map_pt

/-- The loop functor. -/
@[simps]
noncomputable def loopFunctor : PtTop.{u} ⥤ PtTop.{u} where
  obj := loop
  map := loopMap
  map_id A := by ext γ; rfl
  map_comp g h := by ext γ; rfl

/-- Iterated loops `Ω⁰ = id`, `Ωⁱ⁺¹ = Ωⁱ ∘ Ω`. -/
noncomputable def iterLoopFunctor (i : ℕ) : PtTop.{u} ⥤ PtTop.{u} :=
  Nat.rec (motive := fun _ => PtTop.{u} ⥤ PtTop.{u}) (𝟭 _) (fun _ F => loopFunctor ⋙ F) i

lemma iterLoopFunctor_zero : iterLoopFunctor.{u} 0 = 𝟭 _ := rfl

lemma iterLoopFunctor_succ (i : ℕ) :
    iterLoopFunctor.{u} (i + 1) = loopFunctor ⋙ iterLoopFunctor i := rfl

/-- The pointed singular complex. -/
noncomputable def sing (A : PtTop.{u}) : PtSSet.{u} where
  obj K := ⟨(TopCat.toSSet.obj A.X).obj K, (A.X.toSSetObjEquiv K).symm (ContinuousMap.const _ A.pt)⟩
  map θ := ⟨(TopCat.toSSet.obj A.X).map θ, by
    obtain ⟨n⟩ := ‹SimplexCategoryᵒᵖ›
    rfl⟩
  map_id K := Pointed.Hom.ext (by
    change ⇑((TopCat.toSSet.obj A.X).map (𝟙 K)) = _
    rw [CategoryTheory.Functor.map_id]; rfl)
  map_comp f g := Pointed.Hom.ext (by
    change ⇑((TopCat.toSSet.obj A.X).map (f ≫ g)) = _
    rw [CategoryTheory.Functor.map_comp]; rfl)

/-- The pointed singular complex on based maps. -/
noncomputable def singMap {A B : PtTop.{u}} (g : A ⟶ B) : sing A ⟶ sing B where
  app K := ⟨(TopCat.toSSet.map (TopCat.ofHom g.f)).app K, by
    obtain ⟨n⟩ := K
    apply (B.X.toSSetObjEquiv _).injective
    ext z
    change g.f A.pt = B.pt
    exact g.map_pt⟩
  naturality K L θ := Pointed.Hom.ext (funext fun x =>
    NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom g.f)) θ x)

/-- The pointed singular functor. -/
@[simps]
noncomputable def singFunctor : PtTop.{u} ⥤ PtSSet.{u} where
  obj := sing
  map := singMap
  map_id A := rfl
  map_comp g h := rfl

end PtTop

namespace Spectrum

open RealizationPiZero ProdSimplex PtSSet PtTop

variable (E : Spectrum.{u})

/-- The realized level `(|Eₙ|, *)`. -/
noncomputable def realPt (n : ℕ) : PtTop.{u} := ⟨SSet.toTop.obj (toSSet.obj (E.E n)), realBase _⟩

lemma realStruct_base (n : ℕ) (t : unitInterval) :
    E.realStruct n (realBase (E.E n), t) = realBase (E.E (n + 1)) := by
  obtain ⟨m, y, s, hy⟩ := exists_simplex (intervalHomeo.{u} t)
  change SSet.toTop.map (E.structSimplicial n) ((coordEquiv _ _).symm (realBase (E.E n),
    intervalHomeo t)) = _
  rw [← hy, ← simplex_point (E.E n) 0 default, coordEquiv_symm_simplex,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  apply toTop_map_const_eq_realBase
  rintro K ⟨a, b⟩
  change ((E.σ n).app K).toFun (PointedSmash.mk _ ((SSet.yonedaEquiv.symm
    (ptSimplex (E.E n) 0)).app K a)) = _
  rw [yonedaEquiv_symm_point_app]
  exact (congrArg ((E.σ n).app K).toFun (PointedSmash.mk_point_right _)).trans
    ((E.σ n).app K).map_point

/-- The pointed adjoint structure map `αₙ : |Eₙ| → Ω|Eₙ₊₁|`. -/
noncomputable def alphaHom (n : ℕ) : E.realPt n ⟶ loop (E.realPt (n + 1)) where
  f := E.realAdjoint n
  map_pt := by
    apply Path.ext
    funext t
    exact E.realStruct_base n t

/-- `A_{n,i} = Sing Ωⁱ |E_{n+i}|`. -/
noncomputable def qTerm (n i : ℕ) : PtSSet.{u} :=
  sing ((iterLoopFunctor i).obj (E.realPt (n + i)))

/-- `t_{n,i} = Sing Ωⁱ α_{n+i}`. -/
noncomputable def qTrans (n i : ℕ) : E.qTerm n i ⟶ E.qTerm n (i + 1) :=
  singMap ((iterLoopFunctor i).map (E.alphaHom (n + i)))

/-- The diagram `i ↦ A_{n,i}`. -/
noncomputable def qDiagram (n : ℕ) : ℕ ⥤ PtSSet.{u} := Functor.ofSequence (E.qTrans n)

/-- `Q E_n = colim_i Sing Ωⁱ |E_{n+i}|`. -/
noncomputable def qLevel (n : ℕ) : PtSSet.{u} := colimit (E.qDiagram n)

set_option maxHeartbeats 1000000 in
/-- The pointed unit `Eₙ → Sing |Eₙ|`. -/
noncomputable def unitPt (n : ℕ) : E.E n ⟶ sing (E.realPt n) where
  app K := ⟨(sSetTopAdj.unit.app (toSSet.obj (E.E n))).app K, by
    obtain ⟨⟨m⟩⟩ := K
    apply (TopCat.toSSetObjEquivSet _ _).injective
    ext z
    exact simplex_point (E.E n) m z⟩
  naturality K L θ := by
    apply Pointed.Hom.ext
    funext x
    change (sSetTopAdj.unit.app (toSSet.obj (E.E n))).app L (((E.E n).map θ).toFun x) =
      ((E.realPt n).sing.map θ).toFun ((sSetTopAdj.unit.app (toSSet.obj (E.E n))).app K x)
    have h1 : ((E.E n).map θ).toFun x = (toSSet.obj (E.E n)).map θ x := rfl
    have h2 : ∀ y, ((E.realPt n).sing.map θ).toFun y =
        (TopCat.toSSet.obj |toSSet.obj (E.E n)|).map θ y := fun _ => rfl
    have h3 := NatTrans.naturality_apply (sSetTopAdj.unit.app (toSSet.obj (E.E n))) θ x
    have h4 := h2 ((sSetTopAdj.unit.app (toSSet.obj (E.E n))).app K x)
    rw [h1]
    exact h3.trans h4.symm

lemma qTerm_zero (n : ℕ) : E.qTerm n 0 = sing (E.realPt n) := rfl

/-- The natural map `Eₙ → Q Eₙ`. -/
noncomputable def qUnit (n : ℕ) : E.E n ⟶ E.qLevel n :=
  E.unitPt n ≫ eqToHom (E.qTerm_zero n).symm ≫ colimit.ι (E.qDiagram n) 0

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
