module

public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.AssemblyMapWeakEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.BarEdge
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level-one two-shift identity

For a Γ-space `A`, with `B_A(T) = ∇(A_T)₁`, `a : A ⟶ Ω̃B_A` the adjoint structure map and
`asm : |∇(Ω̃B_A)₁| → Ω|∇B_A₁|` the assembly map, the composite `asm ∘ |∇(a)₁|` adds the new loop
coordinate in the inner (second) circle slot of `∇B_A₁ = diag A((S¹ ∧ 𝟏) ∧ (S¹ ∧ 𝟏))`, while the
level-zero adjoint `α` of `∇B_A` adds it in the outer (first) slot. They agree after
the slot swap `τ = A(braid)` (`tauB`):

`asm ∘ |∇(a)₁| = Ω|τ| ∘ α ∘ |ν|` (`asm_nabla_aG`), with `ν : ∇A₁ ≅ ∇(A_𝟏)₁ = ∇B_A₀` (`nuB`).

The identity is checked on common product simplices and reduces to the based-map identity
`phi_eq` (`k ↦ f(k) ∧ g(1)` written two ways) through `core_el`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

/-- Three successive actions of based maps with equal composites agree. -/
lemma act_congr3 (A : GammaSpace.{u}) {X Y Y' Z Z' W : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) (f' : X ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ W) (e : f ≫ g ≫ h = f' ≫ g' ≫ h')
    (K : SimplexCategoryᵒᵖ) (b : (A.obj.obj X).obj K) :
    A.act h K (A.act g K (A.act f K b)) = A.act h' K (A.act g' K (A.act f' K b)) := by
  rw [← GammaSpace.act_comp, ← GammaSpace.act_comp, ← GammaSpace.act_comp,
    ← GammaSpace.act_comp, e]

/-- The swap commutes with `f ∧ f`. -/
lemma braid_square {X Y : FinPt} (f : X ⟶ Y) :
    FinPt.smashHom f (𝟙 X) ≫ FinPt.smashHom (𝟙 Y) f ≫ (FinPt.braid Y Y).hom =
      (FinPt.braid X X).hom ≫ FinPt.smashHom f (𝟙 X) ≫ FinPt.smashHom (𝟙 Y) f :=
  FinPt.smash_hom_ext fun i j => by simp

variable (A : GammaSpace.{u})

/-- The swap `τ : ∇(B_A)₁ → ∇(B_A)₁`, `A(braid)` on `A((S¹ₘ ∧ 𝟏) ∧ (S¹ₘ ∧ 𝟏))_m`. -/
def tauB : N1 (Bar A) ⟶ N1 (Bar A) where
  app K := TypeCat.ofHom fun y =>
    A.act (FinPt.braid ((sphere 1).obj K) ((sphere 1).obj K)).hom K y
  naturality K L θ := by
    ext y
    change A.act (FinPt.braid ((sphere 1).obj L) ((sphere 1).obj L)).hom L
        (((A.obj.obj (FinPt.smashObj ((sphere 1).obj L) ((sphere 1).obj L))).map θ).toFun
          (A.act (FinPt.smashHom (𝟙 ((sphere 1).obj L)) ((sphere 1).map θ)) K
            (A.act (FinPt.smashHom ((sphere 1).map θ) (𝟙 ((sphere 1).obj K))) K y))) =
      ((A.obj.obj (FinPt.smashObj ((sphere 1).obj L) ((sphere 1).obj L))).map θ).toFun
          (A.act (FinPt.smashHom (𝟙 ((sphere 1).obj L)) ((sphere 1).map θ)) K
            (A.act (FinPt.smashHom ((sphere 1).map θ) (𝟙 ((sphere 1).obj K))) K
              (A.act (FinPt.braid ((sphere 1).obj K) ((sphere 1).obj K)).hom K y)))
    rw [GammaSpace.act_naturality]
    congr 1
    exact act_congr3 A _ _ _ _ _ _ (braid_square ((sphere 1).map θ)) K y



/-- Four and five successive actions of based maps with equal composites agree. -/
lemma act_congr45 {X Y₁ Y₂ Y₃ W Z₁ Z₂ Z₃ Z₄ : FinPt} (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂)
    (f₃ : Y₂ ⟶ Y₃) (f₄ : Y₃ ⟶ W) (g₁ : X ⟶ Z₁) (g₂ : Z₁ ⟶ Z₂) (g₃ : Z₂ ⟶ Z₃) (g₄ : Z₃ ⟶ Z₄)
    (g₅ : Z₄ ⟶ W) (e : f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅)
    (K : SimplexCategoryᵒᵖ) (b : (A.obj.obj X).obj K) :
    A.act f₄ K (A.act f₃ K (A.act f₂ K (A.act f₁ K b))) =
      A.act g₅ K (A.act g₄ K (A.act g₃ K (A.act g₂ K (A.act g₁ K b)))) := by
  simp only [← GammaSpace.act_comp]
  simp only [Category.assoc]
  rw [e]

/-- The based-map identity behind the two-shift comparison at level one. -/
lemma phi_eq {T R : FinPt} (f : T ⟶ R) (g : FinPt.of 1 ⟶ R) :
    FinPt.smashRight T (FinPt.of 1) 1 ≫ FinPt.smashHom (𝟙 T) (𝟙 (FinPt.of 1)) ≫
        FinPt.smashHom (𝟙 T) g ≫ FinPt.smashHom f (𝟙 R) =
      (oneSmash T).inv ≫ FinPt.smashHom (𝟙 (FinPt.of 1)) (𝟙 T) ≫
        FinPt.smashHom (𝟙 (FinPt.of 1)) f ≫ FinPt.smashHom g (𝟙 R) ≫ (FinPt.braid R R).hom := by
  refine FinPt.hom_ext fun k => ?_
  change _ = (FinPt.braid R R).hom.toFun ((FinPt.smashHom g (𝟙 R)).toFun
    ((FinPt.smashHom (𝟙 (FinPt.of 1)) f).toFun ((FinPt.smashHom (𝟙 (FinPt.of 1)) (𝟙 T)).toFun
      (FinPt.smashPair (1 : Fin 2) k))))
  simp

/-- The level-one comparison `ν : ∇A₁ ≅ ∇(A_𝟏)₁ = ∇(B_A)₀`. -/
def nuB : toSSet.obj (A.nablaLevel 1) ⟶ toSSet.obj ((Bar A).nablaLevel 0) :=
  toSSet.map ((nablaFunctor.map (ComponentMonoidGroupCompletion.oneIso A).inv).f 1) ≫ toSSet.map (Bar A).nablaZeroIso.inv

lemma core_el (m r : ℕ) (β : (Δ[m] : SSet.{u}) _⦋r⦌) (e : (Δ[1] : SSet.{u}) _⦋r⦌)
    (y : (toSSet.obj (A.nablaLevel 1)) _⦋m⦌) :
    (ch (Bar A) m).app (op ⦋r⦌)
      (((nablaFunctor.obj (shift A ((sphere 1).obj (op ⦋m⦌)))).structSimplicial 0).app (op ⦋r⦌)
        ((toSSet.obj ((shift A ((sphere 1).obj (op ⦋m⦌))).nablaLevel 0)).map
          (SSet.stdSimplex.objEquiv β).op
          ((toSSet.map ((shift A ((sphere 1).obj (op ⦋m⦌))).nablaZeroIso.inv)).app _
            ((toSSet.map (sR A ((sphere 1).obj (op ⦋m⦌)))).app _ y)), e), β) =
    (tauB A).app (op ⦋r⦌) ((stB (Bar A)).app (op ⦋r⦌)
      ((toSSet.obj ((Bar A).nablaLevel 0)).map (SSet.stdSimplex.objEquiv β).op
        ((nuB A).app _ y), e)) := by
  change A.act (FinPt.smashHom ((sphere 1).map (SSet.stdSimplex.objEquiv β).op)
        (𝟙 ((sphere 1).obj (op ⦋r⦌)))) (op ⦋r⦌)
      (A.act (FinPt.smashHom (𝟙 ((sphere 1).obj (op ⦋m⦌)))
        (FinPt.smashLeft (circle.obj (op ⦋r⦌)) (CircleQuotient.quot.app (op ⦋r⦌) e).down
          ((sphere 0).obj (op ⦋r⦌)))) (op ⦋r⦌)
        (((A.obj.obj (FinPt.smashObj ((sphere 1).obj (op ⦋m⦌)) ((sphere 0).obj (op ⦋r⦌)))).map
          (SSet.stdSimplex.objEquiv β).op).toFun
          (A.act (FinPt.smashHom (𝟙 ((sphere 1).obj (op ⦋m⦌)))
            ((sphere 0).map (SSet.stdSimplex.objEquiv β).op)) (op ⦋m⦌)
            (A.act (FinPt.smashRight ((sphere 1).obj (op ⦋m⦌)) (FinPt.of 1) 1) (op ⦋m⦌) y)))) =
    A.act (FinPt.braid ((sphere 1).obj (op ⦋r⦌)) ((sphere 1).obj (op ⦋r⦌))).hom (op ⦋r⦌)
      (A.act (FinPt.smashHom (FinPt.smashLeft (circle.obj (op ⦋r⦌))
          (CircleQuotient.quot.app (op ⦋r⦌) e).down ((sphere 0).obj (op ⦋r⦌)))
          (𝟙 ((sphere 1).obj (op ⦋r⦌)))) (op ⦋r⦌)
        (((A.obj.obj (FinPt.smashObj (FinPt.of 1) ((sphere 1).obj (op ⦋r⦌)))).map
          (SSet.stdSimplex.objEquiv β).op).toFun
          (A.act (FinPt.smashHom (𝟙 (FinPt.of 1)) ((sphere 1).map (SSet.stdSimplex.objEquiv β).op))
            (op ⦋m⦌)
            (A.act (FinPt.smashHom ((sphere 0).map (SSet.stdSimplex.objEquiv β).op)
              (𝟙 ((sphere 1).obj (op ⦋m⦌)))) (op ⦋m⦌)
              (A.act (oneSmash ((sphere 1).obj (op ⦋m⦌))).inv (op ⦋m⦌) y)))))
  refine ((congrArg (A.act _ _) (A.act_naturality _ _ _)).trans
    (A.act_naturality _ _ _)).trans ?_
  refine Eq.trans ?_ ((congrArg (A.act _ _) (A.act_naturality _ _ _)).trans
    (A.act_naturality _ _ _)).symm
  congr 1
  exact act_congr45 A _ _ _ _ _ _ _ _ _
    (phi_eq ((sphere 1).map (SSet.stdSimplex.objEquiv β).op) _) _ y

/-! ### The level-one two-shift identity -/

/-- The realized structure map on a same-dimension pair of characteristic points. -/
lemma realStruct_simplex (E : Spectrum.{u}) (n : ℕ) {r : ℕ} (x : (toSSet.obj (E.E n)) _⦋r⦌)
    (e : (Δ[1] : SSet.{u}) _⦋r⦌) (w : stdSimplex ℝ (Fin (r + 1))) (t : I)
    (he : simplex e w = Spectrum.intervalHomeo t) :
    E.realStruct n (simplex x w, t) = simplex ((E.structSimplicial n).app _ (x, e)) w := by
  change SSet.toTop.map (E.structSimplicial n)
    ((coordEquiv _ _).symm (simplex x w, Spectrum.intervalHomeo t)) = _
  rw [← he]
  exact (congrArg (SSet.toTop.map (E.structSimplicial n))
    (coord_symm_simplex (K := toSSet.obj (E.E n)) (L := Δ[1])
      (show (toSSet.obj (E.E n) ⊗ Δ[1]) _⦋r⦌ from (x, e)) w)).trans (simplex_naturality _ _ _)

/-- Reparametrizing a characteristic point along a simplex of `Δ[m]`. -/
lemma simplex_reparam {K : SSet.{u}} {m r : ℕ} (x : K _⦋m⦌) (u : stdSimplex ℝ (Fin (m + 1)))
    (β : (Δ[m] : SSet.{u}) _⦋r⦌) (w : stdSimplex ℝ (Fin (r + 1)))
    (hβ : simplex β w = stdSimplexHomeo m u) :
    simplex x u = simplex (K.map (SSet.stdSimplex.objEquiv β).op x) w := by
  rw [simplex_eq_map, ← hβ, simplex_naturality]
  congr 1

/-- The realized level-zero adjoint of `∇B_A`, precomposed with `ν`. -/
def adjNu : C(|toSSet.obj (A.nablaLevel 1)|, Path (b1 (Bar A)) (b1 (Bar A))) :=
  ((Bar A).nabla.realAdjoint 0).comp (SSet.toTop.map (nuB A)).hom

/-- **The level-one two-shift identity**: `asm ∘ |∇(a)₁| = Ω|τ| ∘ α ∘ |ν|`, pointwise. -/
theorem asm_nabla_aG (z : |toSSet.obj (A.nablaLevel 1)|) (t : I) :
    asm (Bar A) (SSet.toTop.map (toSSet.map (GammaSpace.nablaLevelMap (aG A) 1)) z) t =
      SSet.toTop.map (tauB A) (adjNu A z t) := by
  obtain ⟨m, y, u, rfl⟩ := exists_simplex z
  obtain ⟨r, β, e, w, hβ, he⟩ := exists_common_simplex (stdSimplexHomeo m u)
    (Spectrum.intervalHomeo.{u} t)
  set T := (sphere 1).obj (op ⦋m⦌)
  set E := nablaFunctor.obj (shift A T)
  have h1 : (sEq (Bar A) m ((toSSet.map (GammaSpace.nablaLevelMap (aG A) 1)).app _ y) u) t =
      E.realStruct 0 (simplex (K := toSSet.obj (E.E 0))
        ((toSSet.map ((shift A T).nablaZeroIso.inv)).app _
          ((toSSet.map (sR A T)).app _ y)) u, t) := rfl
  have hR : SSet.toTop.map (tauB A) (adjNu A (simplex y u) t) =
      simplex ((tauB A).app _ ((stB (Bar A)).app _
        ((toSSet.obj ((Bar A).nablaLevel 0)).map (SSet.stdSimplex.objEquiv β).op
          ((nuB A).app _ y), e))) w := by
    change SSet.toTop.map (tauB A) ((Bar A).nabla.realStruct 0
      (SSet.toTop.map (nuB A) (simplex y u), t)) = _
    refine (congrArg (fun q => SSet.toTop.map (tauB A) ((Bar A).nabla.realStruct 0 (q, t)))
      ((simplex_naturality _ _ _).trans (simplex_reparam _ u β w hβ))).trans ?_
    refine (congrArg (SSet.toTop.map (tauB A)) (realStruct_simplex _ 0 _ e w t he)).trans ?_
    exact simplex_naturality _ _ _
  refine (congrArg (fun q => asm (Bar A) q t) (simplex_naturality _ _ _)).trans ?_
  refine (asm_simplex (Bar A) _ u t).trans ?_
  refine (congrArg (fun q => rc (Bar A) m (q, stdSimplexHomeo m u)) h1).trans ?_
  refine (congrArg (fun q => rc (Bar A) m (E.realStruct 0 (q, t), stdSimplexHomeo m u))
    (simplex_reparam _ u β w hβ)).trans ?_
  refine (congrArg (fun q => rc (Bar A) m (q, stdSimplexHomeo m u))
    (realStruct_simplex E 0 _ e w t he)).trans ?_
  refine (congrArg (fun v => rc (Bar A) m (simplex _ w, v)) hβ.symm).trans ?_
  refine (rc_simplex (Bar A) m _ β w).trans ?_
  exact (congrArg (fun q => simplex q w) (core_el A m r β e y)).trans hR.symm

end StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap
