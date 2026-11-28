module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.OrdinalSurjection
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The outer latching diagram is the proper-subset cube

For a bisimplicial set `E`
and `n`, `T ⊆ {1, …, n}` (`Finset (Fin n)`):

* `fullCube E n : Finset (Fin n) ⥤ SSet`, `T ↦ E_{|T|}`, with the arrow `E(ρ)` for the unique
  rank-counting surjection `ρ` with `σ_T = ρ σ_{T'}` (`SkeletalCoendPresentation.Cube.rho`); its value at
  `T = {1, …, n}` is `E_n` (`card_univ`);
* `Φ`: the functor from proper subsets to the latching index category
  `∂(Δᵒᵖ⁺ ↓ [n])` of the fixed Reedy convention (proper surjections out of `[n]`),
  `T ↦ σ_T`, is an equivalence of categories (every ordinal surjection is `σ_T` for its step set,
  `Cube.val_eq_cnt`; `T ⊆ T'` iff `σ_T` factors through `σ_{T'}`, `Cube.le_of_fac`);
* `cubeIsColimit`: hence the proper-subset cube `T ↦ E_{|T|}` (`cube E n = Φ ⋙` latching
  diagram, `cube_obj`, `cube_map`) has colimit the outer latching object `L_n E`, with legs
  composing with the (monomorphic) latching map to `E(σ_T)` (`cubeι_latchMap`).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

variable (n : ℕ)

/-- Proper subsets of `{1, …, n}`. -/
abbrev PS := {T : Finset (Fin n) // T ≠ Finset.univ}

lemma card_lt (T : PS n) : T.1.card < n := by
  have := (Finset.card_lt_iff_ne_univ T.1).2 T.2
  simpa using this

/-- The latching index category at `[n]`. -/
abbrev LI := LatchObj (epimorphisms SimplexCategory).op (op ⦋n⦌)

/-- The latching index category is thin. -/
lemma li_hom_ext {a b : LI n} (f g : a ⟶ b) : f = g := by
  have hb : Epi b.hom.unop := b.dir
  apply LatchHom.ext
  apply Quiver.Hom.unop_inj
  rw [← cancel_epi b.hom.unop]
  have h1 := congrArg Quiver.Hom.unop ((f : LatchHom a b).w.trans (g : LatchHom a b).w.symm)
  exact h1

/-- **`Φ : T ↦ σ_T`.** -/
noncomputable def Φ : PS n ⥤ LI n where
  obj T := Diagonal.latchOfEpi n (sig T.1) (epi_sig _) (card_lt n T)
  map {T T'} h :=
    { hom := (rho T.1 T'.1).op
      dir := epi_rho (leOfHom h)
      w := congrArg Quiver.Hom.op (sig_rho (leOfHom h)) }
  map_id _ := li_hom_ext n _ _
  map_comp _ _ := li_hom_ext n _ _

instance : (Φ n).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : (Φ n).Full where
  map_surjective {T T'} f := by
    have h : sig T'.1 ≫ (f : LatchHom _ _).hom.unop = sig T.1 :=
      congrArg Quiver.Hom.unop (f : LatchHom _ _).w
    exact ⟨homOfLE (le_of_fac _ h), li_hom_ext n _ _⟩

/-- The cast `[a] ⟶ [b]` for `a = b`. -/
def castHom {a b : ℕ} (h : a = b) : ⦋a⦌ ⟶ ⦋b⦌ :=
  SimplexCategory.Hom.mk ((Fin.castOrderIso (show a + 1 = b + 1 by omega)).toOrderEmbedding.toOrderHom)

@[simp] lemma castHom_val {a b : ℕ} (h : a = b) (i : Fin (a + 1)) :
    ((castHom h).toOrderHom i).val = i.val := rfl

lemma epi_castHom {a b : ℕ} (h : a = b) : Epi (castHom h) := by
  rw [SimplexCategory.epi_iff_surjective]
  intro i
  exact ⟨⟨i.val, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    Fin.ext rfl⟩

instance : (Φ n).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨⟨k⟩⟩, σo, hdir, hne⟩ := a
    have hσ : Epi σo.unop := hdir
    let σ : ⦋n⦌ ⟶ ⦋k⦌ := σo.unop
    have hk : k < n := Diagonal.latchObj_len_lt n ⟨⟨⟨k⟩⟩, σo, hdir, hne⟩
    let T := steps σ
    have hT : T.card = k := card_steps σ
    have hTne : T ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hT; omega
    have hcnt : ∀ j : Fin (n + 1), (σ.toOrderHom j).val = cnt T j.val := fun j =>
      val_eq_cnt σ j.val j.2
    have e1 : σ ≫ castHom hT.symm = sig T :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext (hcnt j)))
    have e2 : sig T ≫ castHom hT = σ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext (hcnt j).symm))
    let f : (Φ n).obj ⟨T, hTne⟩ ⟶ ⟨⟨⟨k⟩⟩, σo, hdir, hne⟩ :=
      ⟨(castHom hT.symm).op, epi_castHom hT.symm, congrArg Quiver.Hom.op e1⟩
    let g : (⟨⟨⟨k⟩⟩, σo, hdir, hne⟩ : LI n) ⟶ (Φ n).obj ⟨T, hTne⟩ :=
      ⟨(castHom hT).op, epi_castHom hT, congrArg Quiver.Hom.op e2⟩
    exact ⟨⟨T, hTne⟩, ⟨⟨f, g, li_hom_ext n _ _, li_hom_ext n _ _⟩⟩⟩

instance : (Φ n).IsEquivalence where

/-! ### The cube and its colimit -/

variable (E : BisSet.{u})

/-- The latching diagram `∂(Δᵒᵖ⁺ ↓ [n]) ⥤ SSet` of `E` at `[n]`. -/
noncomputable abbrev latchDiagE : LI n ⥤ SSet.{u} := Diagonal.latchG E n

/-- **The proper-subset cube** `T ↦ E_{|T|}`. -/
noncomputable def cube : PS n ⥤ SSet.{u} := Φ n ⋙ latchDiagE n E

lemma cube_obj (T : PS n) : (cube n E).obj T = E.obj (op ⦋T.1.card⦌) := rfl

lemma cube_map {T T' : PS n} (h : T ⟶ T') : (cube n E).map h = E.map (rho T.1 T'.1).op := rfl

/-- **The cube computes the outer latching object**: `colim_{T ⊊ {1,…,n}} E_{|T|} = L_n E`. -/
noncomputable def cubeIsColimit :
    IsColimit ((colimit.cocone (latchDiagE n E)).whisker (Φ n)) :=
  (Functor.Final.isColimitWhiskerEquiv (Φ n) _).symm (colimit.isColimit _)

/-- The legs of the cube cocone are `E(σ_T)` after the latching map. -/
lemma cubeι_latchMap (T : PS n) :
    ((colimit.cocone (latchDiagE n E)).whisker (Φ n)).ι.app T ≫ outerLatchMap E n =
      E.map (sig T.1).op :=
  latchι_latchMap reedyOp E (op ⦋n⦌) ((Φ n).obj T)

/-- **The full cube** `T ↦ E_{|T|}` on all subsets of `{1, …, n}`. -/
noncomputable def fullCube : Finset (Fin n) ⥤ SSet.{u} where
  obj T := E.obj (op ⦋T.card⦌)
  map {T T'} h := E.map (rho T T').op
  map_id T := by rw [rho_id]; exact E.map_id _
  map_comp {T T' T''} h h' := by
    rw [← rho_comp (leOfHom h) (leOfHom h'), op_comp, E.map_comp]

/-- The proper cube is the restriction of the full cube. -/
lemma cube_eq_restrict :
    cube n E = (show Monotone (Subtype.val : PS n → Finset (Fin n)) from fun _ _ h => h).functor ⋙
      fullCube n E := rfl

/-! ### All latching maps of the full cube are monomorphisms -/

lemma castHom_rfl (a : ℕ) : castHom (rfl : a = a) = 𝟙 _ := by
  ext : 3; rfl

lemma castHom_comp {a b : ℕ} (h : a = b) : castHom h ≫ castHom h.symm = 𝟙 _ := by
  subst h; rw [castHom_rfl]; exact Category.id_comp _

lemma nondeg_cast (X : SSet.{u}) {a b : ℕ} (h : a = b) (y : X.nonDegenerate b) :
    X.map (castHom h).op y.1 ∈ X.nonDegenerate a := by
  subst h
  rw [castHom_rfl, op_id, X.map_id]
  exact y.2

lemma ez_unique_heq (X : SSet.{u}) {N m₁ m₂ : ℕ} (f₁ : ⦋N⦌ ⟶ ⦋m₁⦌) [Epi f₁]
    (y₁ : X.nonDegenerate m₁) (f₂ : ⦋N⦌ ⟶ ⦋m₂⦌) [Epi f₂] (y₂ : X.nonDegenerate m₂)
    (h : X.map f₁.op y₁.1 = X.map f₂.op y₂.1) : m₁ = m₂ ∧ HEq f₁ f₂ ∧ HEq y₁ y₂ := by
  obtain rfl := X.unique_nonDegenerate_dim _ f₁ y₁ rfl f₂ y₂ h
  obtain rfl := X.unique_nonDegenerate_map _ f₁ y₁ rfl f₂ y₂ h
  obtain rfl := X.unique_nonDegenerate_simplex _ f₁ y₁ rfl f₁ y₂ h
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

lemma steps_heq {N m₁ m₂ : ℕ} (h : m₁ = m₂) (g : ⦋n⦌ ⟶ ⦋N⦌) (f₁ : ⦋N⦌ ⟶ ⦋m₁⦌)
    (f₂ : ⦋N⦌ ⟶ ⦋m₂⦌) (hf : HEq f₁ f₂) : steps (g ≫ f₁) = steps (g ≫ f₂) := by
  subst h; cases hf; rfl

/-- The strictly smaller subsets of `T`. -/
abbrev Below (T : Finset (Fin n)) := {T' : Finset (Fin n) // T' < T}

/-- The incoming diagram of the full cube at `T`. -/
noncomputable def belowDiag (T : Finset (Fin n)) : Below n T ⥤ SSet.{u} :=
  (show Monotone (Subtype.val : Below n T → Finset (Fin n)) from fun _ _ h => h).functor ⋙
    fullCube n E

/-- The cocone of the full cube at `T`. -/
noncomputable def belowCocone (T : Finset (Fin n)) : Cocone (belowDiag n E T) where
  pt := (fullCube n E).obj T
  ι :=
    { app := fun T' => (fullCube n E).map (homOfLE T'.2.le)
      naturality := fun T' T'' h =>
        ((fullCube n E).map_comp (homOfLE (show T'.1 ≤ T''.1 from leOfHom h))
          (homOfLE T''.2.le)).symm.trans (Category.comp_id _).symm }

/-- **The latching map of the full cube at `T`**: `colim_{T' ⊊ T} E_{|T'|} ⟶ E_{|T|}`. -/
noncomputable def cubeLatchMap (T : Finset (Fin n)) :
    colimit (belowDiag n E T) ⟶ (fullCube n E).obj T :=
  colimit.desc _ (belowCocone n E T)

lemma cubeLatchMap_ι (T : Finset (Fin n)) (S : Below n T) (r : SimplexCategoryᵒᵖ)
    (y : ((belowDiag n E T).obj S).obj r) :
    (cubeLatchMap n E T).app r ((colimit.ι (belowDiag n E T) S).app r y) =
      (E.map (rho S.1 T).op).app r y := by
  change ((colimit.ι (belowDiag n E T) S ≫ cubeLatchMap n E T).app r) y = _
  erw [cubeLatchMap, colimit.ι_desc]
  rfl

/-- Normal form of an element of the incoming colimit. -/
lemma below_normalForm (T : Finset (Fin n)) (r : SimplexCategoryᵒᵖ)
    (u : (colimit (belowDiag n E T)).obj r) :
    ∃ (S : Below n T) (y : (Diagonal.col E r).nonDegenerate S.1.card),
      u = (colimit.ι (belowDiag n E T) S).app r y.1 := by
  have hc : IsColimit (((evaluation _ _).obj r).mapCocone (colimit.cocone (belowDiag n E T))) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  obtain ⟨T', x, rfl⟩ := Types.jointly_surjective_of_isColimit hc u
  obtain ⟨m, e, he, y, hy⟩ := (Diagonal.col E r).exists_nonDegenerate (n := T'.1.card) x
  have : Epi (sig T'.1 ≫ e) := epi_comp _ _
  let τ := sig T'.1 ≫ e
  let S := steps τ
  have hS : S.card = m := card_steps τ
  have hcnt : ∀ j : Fin (n + 1), (τ.toOrderHom j).val = cnt S j.val := fun j =>
    val_eq_cnt τ j.val j.2
  have hfac : sig T'.1 ≫ (e ≫ castHom hS.symm) = sig S := by
    rw [← Category.assoc]
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext (hcnt j)))
  have hST' : S ≤ T'.1 := le_of_fac _ hfac
  have hrho : e ≫ castHom hS.symm = rho S T'.1 := rho_unique hST' _ hfac
  let S' : Below n T := ⟨S, lt_of_le_of_lt hST' T'.2⟩
  refine ⟨S', ⟨(Diagonal.col E r).map (castHom hS).op y.1, nondeg_cast _ hS y⟩, ?_⟩
  have hw := colimit.w (belowDiag n E T) (homOfLE hST' : S' ⟶ T')
  have hx : x = ((belowDiag n E T).map (homOfLE hST' : S' ⟶ T')).app r
      ((Diagonal.col E r).map (castHom hS).op y.1) := by
    rw [hy]
    change _ = (E.map (rho S T'.1).op).app r ((E.map (castHom hS).op).app r y.1)
    rw [← hrho]
    change _ = ((E.map (castHom hS).op ≫ E.map (e ≫ castHom hS.symm).op).app r) y.1
    rw [← E.map_comp, ← op_comp, Category.assoc, castHom_comp hS.symm, Category.comp_id]
    rfl
  change (colimit.ι (belowDiag n E T) T').app r x = _
  rw [hx, ← hw]
  rfl

/-- **Every latching map of the full cube is a monomorphism.** -/
theorem mono_cubeLatchMap (T : Finset (Fin n)) : Mono (cubeLatchMap n E T) := by
  rw [NatTrans.mono_iff_mono_app]
  intro r
  rw [mono_iff_injective]
  intro u₁ u₂ h
  obtain ⟨S₁, y₁, rfl⟩ := below_normalForm n E T r u₁
  obtain ⟨S₂, y₂, rfl⟩ := below_normalForm n E T r u₂
  have h' := (cubeLatchMap_ι n E T S₁ r y₁.1).symm.trans (h.trans (cubeLatchMap_ι n E T S₂ r y₂.1))
  have := epi_rho (n := n) S₁.2.le
  have := epi_rho (n := n) S₂.2.le
  obtain ⟨hm, hf, hy⟩ := ez_unique_heq (Diagonal.col E r) (rho S₁.1 T) y₁ (rho S₂.1 T) y₂ h'
  have hS : S₁ = S₂ := by
    apply Subtype.ext
    have e1 := steps_heq n hm (sig T) _ _ hf
    rw [sig_rho S₁.2.le, sig_rho S₂.2.le, steps_sig, steps_sig] at e1
    exact e1
  subst hS
  obtain rfl := eq_of_heq hy
  rfl

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube
