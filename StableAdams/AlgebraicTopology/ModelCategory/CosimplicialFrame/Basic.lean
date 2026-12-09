module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.SimplexCategory
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.LatchingObject
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Cosimplicial frames and weighted colimits in an ordinary model category

For a cosimplicial object `F` in `M` and a simplicial set `K`, `F ⊗ K = colim_{(Δ[n] → K)} F^n` over
the simplex category of `K`, and `H(F, T)_n = Hom(F^n, T)` with operators by precomposition. Maps
`F ⊗ K → T` are exactly simplicial maps `K → H(F, T)`. Since the identity simplex is terminal,
`F ⊗ Δ[n] = F^n`; since every simplex of `∂Δ[n]` factors initially through its proper image, the
inclusion of the latching index (proper injective faces) is final and `F ⊗ ∂Δ[n] = L^n F`.
A cosimplicial frame on a cofibrant `A` is a Reedy-cofibrant cosimplicial object with an objectwise
weak augmentation to `cA` which is the identity on `F^0 = A`; its structure maps are weak.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace Frame

universe v u

open SSet

variable {M : Type u} [Category.{v} M]

/-- The simplex category of `K`: simplices `Δ[n] → K`. -/
abbrev Simp (K : SSet.{v}) : Type v := K.Elementsᵒᵖ

/-- `(Δ[n] → K) ↦ [n]`. -/
def simpπ (K : SSet.{v}) : Simp K ⥤ SimplexCategory := (CategoryOfElements.π K).leftOp

lemma simpπ_obj (K : SSet.{v}) (e : Simp K) : (simpπ K).obj e = e.unop.1.unop := rfl

/-- **`H(F, T)_n = Hom(F^n, T)`**, operators by precomposition. -/
abbrev homObj (F : SimplexCategory ⥤ M) (T : M) : SSet.{v} := F.op ⋙ yoneda.obj T

lemma homObj_map (F : SimplexCategory ⥤ M) (T : M) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (φ : (homObj F T).obj U) : (homObj F T).map θ φ = F.map θ.unop ≫ φ := rfl

variable [HasColimitsOfSize.{0, v} M]

/-- **The weighted colimit** `F ⊗ K = colim_{Δ[n] → K} F^n`. -/
noncomputable abbrev tensor (F : SimplexCategory ⥤ M) (K : SSet.{v}) : M := colimit (simpπ K ⋙ F)

/-- Compatible cocones on the simplex category of `K` are simplicial maps `K → H(F, T)`. -/
def coconeEquiv (F : SimplexCategory ⥤ M) (K : SSet.{v}) (T : M) :
    (simpπ K ⋙ F ⟶ (Functor.const _).obj T) ≃ (K ⟶ homObj F T) where
  toFun τ :=
    { app := fun U => ↾fun x => τ.app (op (K.elementsMk U x))
      naturality := fun U V θ => by
        ext x
        have := τ.naturality (Quiver.Hom.op (⟨θ, rfl⟩ : K.elementsMk U x ⟶ K.elementsMk V (K.map θ x)))
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this
        exact this.symm }
  invFun g :=
    { app := fun e => g.app e.unop.1 e.unop.2
      naturality := fun e e' φ => by
        have h := congrArg (fun f => f e'.unop.2) (g.naturality φ.unop.1)
        simp only [types_comp_apply] at h
        rw [φ.unop.2] at h
        have h' : F.map φ.unop.1.unop ≫ g.app e'.unop.1 e'.unop.2 = g.app e.unop.1 e.unop.2 := h.symm
        exact h'.trans (Category.comp_id _).symm }
  left_inv τ := rfl
  right_inv g := rfl

/-- **`(F ⊗ K → T) ≃ (K → H(F, T))`.** -/
noncomputable def tensorHomEquiv (F : SimplexCategory ⥤ M) (K : SSet.{v}) (T : M) :
    (tensor F K ⟶ T) ≃ (K ⟶ homObj F T) :=
  (colimit.isColimit _).homEquiv.trans (coconeEquiv F K T)

/-! ### `F ⊗ Δ[n] = F^n` -/

/-- The identity simplex of `Δ[n]`. -/
def idSimplex (n : ℕ) : Simp (Δ[n] : SSet.{v}) := op ((Δ[n] : SSet.{v}).elementsMk (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 _)))

/-- The identity simplex is terminal in the simplex category of `Δ[n]`. -/
def isTerminalIdSimplex (n : ℕ) : IsTerminal (idSimplex.{v} n) :=
  IsTerminal.ofUniqueHom (fun e => Quiver.Hom.op (⟨(stdSimplex.objEquiv e.unop.2).op, by
      change stdSimplex.objEquiv.symm (stdSimplex.objEquiv e.unop.2 ≫ 𝟙 _) = e.unop.2
      rw [Category.comp_id, Equiv.symm_apply_apply]⟩ : (idSimplex.{v} n).unop ⟶ e.unop))
    (fun e φ => by
      apply Quiver.Hom.unop_inj
      apply CategoryOfElements.ext
      have h := φ.unop.2
      change stdSimplex.objEquiv.symm (φ.unop.1.unop ≫ 𝟙 _) = e.unop.2 at h
      rw [Category.comp_id] at h
      change φ.unop.1 = (stdSimplex.objEquiv e.unop.2).op
      have h2 := congrArg stdSimplex.objEquiv h
      rw [Equiv.apply_symm_apply] at h2
      exact congrArg Quiver.Hom.op h2)

/-- **`F ⊗ Δ[n] = F^n`.** -/
noncomputable def tensorStdSimplexIso (F : SimplexCategory ⥤ M) (n : ℕ) : tensor F (Δ[n] : SSet.{v}) ≅ F.obj ⦋n⦌ :=
  colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal (isTerminalIdSimplex n) (simpπ _ ⋙ F)⟩

/-! ### `F ⊗ ∂Δ[n] = L^n F` -/

local notation "R" => SimplexReedy.reedy

lemma mem_boundary_of_latch {n : ℕ} (a : Reedy.LatchObj (monomorphisms SimplexCategory) ⦋n⦌) :
    (stdSimplex.objEquiv.symm a.hom : (Δ[n] : SSet.{v}).obj (op a.src)) ∈ (boundary n).obj (op a.src) := by
  obtain ⟨s, f, hf, hne⟩ := a
  have : Mono f := hf
  change stdSimplex.objEquiv.symm f ∈ (boundary n).obj (op s)
  obtain ⟨d⟩ := s
  rw [mem_boundary_iff_notMem_range]
  by_contra h
  push_neg at h
  apply hne
  have hsurj : Function.Surjective f.toOrderHom := fun j => by
    obtain ⟨i, hi⟩ := h j
    exact ⟨i, hi⟩
  have : Epi f := SimplexCategory.epi_iff_surjective.2 hsurj
  have hlen := le_antisymm (SimplexCategory.len_le_of_mono f) (SimplexCategory.len_le_of_epi f)
  change d = n at hlen
  subst hlen
  rw [SimplexCategory.eq_id_of_mono f]
  exact MorphismProperty.ofHoms.mk _

section Latching

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

/-- `∂Δ[n]` as a simplicial set. -/
abbrev bdry (n : ℕ) : SSet.{v} := (boundary.{v} n : SSet.{v})

/-- The latching index (proper injective faces) inside the simplex category of `∂Δ[n]`. -/
def latchToSimp (n : ℕ) : Reedy.LatchObj (monomorphisms SimplexCategory) ⦋n⦌ ⥤ Simp (bdry.{v} n) where
  obj a := op ((bdry n).elementsMk (op a.src)
    ⟨(stdSimplex.objEquiv.symm a.hom : (Δ[n] : SSet.{v}).obj (op a.src)), mem_boundary_of_latch a⟩)
  map {a b} f := Quiver.Hom.op (⟨f.hom.op, Subtype.ext (by
      change (stdSimplex.objEquiv.symm (f.hom ≫ b.hom) : (Δ[n] : SSet.{v}).obj (op a.src)) =
        stdSimplex.objEquiv.symm a.hom
      rw [f.w])⟩ : (bdry n).elementsMk (op b.src)
        ⟨(stdSimplex.objEquiv.symm b.hom : (Δ[n] : SSet.{v}).obj (op b.src)), mem_boundary_of_latch b⟩ ⟶
        (bdry n).elementsMk (op a.src)
          ⟨(stdSimplex.objEquiv.symm a.hom : (Δ[n] : SSet.{v}).obj (op a.src)), mem_boundary_of_latch a⟩)
  map_id a := by apply Quiver.Hom.unop_inj; apply CategoryOfElements.ext; rfl
  map_comp f g := by apply Quiver.Hom.unop_inj; apply CategoryOfElements.ext; rfl

/-- The structured arrow attached to an epi–mono factorization of a boundary simplex. -/
def factorArrow {n : ℕ} (d : Simp (bdry.{v} n))
    (G : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory)
      (stdSimplex.objEquiv d.unop.2.1)) : StructuredArrow d (latchToSimp.{v} n) :=
  StructuredArrow.mk (Y := ⟨G.Z, G.p, G.hp, fun hid => by
      have hb := d.unop.2.2
      rw [mem_boundary_iff_notMem_range] at hb
      obtain ⟨j, hj⟩ := hb
      obtain ⟨X, hX⟩ := (MorphismProperty.ofHoms_iff _ _).1 hid
      have hZ : G.Z.len = n := by
        have h1 := congrArg (fun a => a.left.len) hX
        have h2 := congrArg (fun a => a.right.len) hX
        simp only [Arrow.mk_left, Arrow.mk_right] at h1 h2
        change n = X.len at h2
        omega
      have : Epi G.i := G.hi
      have : Mono G.p := G.hp
      have hinj := SimplexCategory.mono_iff_injective.1 this
      have hpsurj : Function.Surjective G.p.toOrderHom := by
        have hc : Fintype.card (Fin (G.Z.len + 1)) = Fintype.card (Fin (n + 1)) := by simp [hZ]
        exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩ |>.2
      obtain ⟨s, hs⟩ := hpsurj j
      obtain ⟨t, ht⟩ := SimplexCategory.epi_iff_surjective.1 ‹Epi G.i› s
      apply hj
      refine ⟨t, ?_⟩
      have h := congrArg (fun f => f.toOrderHom t) G.fac
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, ht, hs] at h
      exact h.symm⟩)
    (Quiver.Hom.op (⟨G.i.op, Subtype.ext (by
      change stdSimplex.objEquiv.symm (G.i ≫ G.p) = d.unop.2.1
      rw [G.fac, Equiv.symm_apply_apply])⟩ : (bdry n).elementsMk _ _ ⟶ d.unop))

instance latchToSimp_final (n : ℕ) : (latchToSimp.{v} n).Final := by
  classical
  refine ⟨fun d => ?_⟩
  haveI := SimplexReedy.factorization_subsingleton (stdSimplex.objEquiv d.unop.2.1)
  haveI : Nonempty (StructuredArrow d (latchToSimp.{v} n)) :=
    ⟨factorArrow d (SimplexReedy.imageFactorization _)⟩
  -- every object receives a map from the arrow of its own factorization
  have key : ∀ j : StructuredArrow d (latchToSimp.{v} n), ∃ G, Nonempty (factorArrow d G ⟶ j) := by
    intro j
    let θ : d.unop.1.unop ⟶ j.right.src := j.hom.unop.1.unop
    have hθ : θ ≫ j.right.hom = stdSimplex.objEquiv d.unop.2.1 := by
      have h := congrArg Subtype.val j.hom.unop.2
      change stdSimplex.objEquiv.symm (θ ≫ j.right.hom) = d.unop.2.1 at h
      rw [← h, Equiv.apply_symm_apply]
    let I := SimplexReedy.imageFactorization θ
    have : Mono I.p := I.hp
    have : Mono j.right.hom := j.right.dir
    let G : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory)
        (stdSimplex.objEquiv d.unop.2.1) :=
      { Z := I.Z, i := I.i, p := I.p ≫ j.right.hom
        fac := by rw [← Category.assoc, I.fac, hθ]
        hi := I.hi
        hp := monomorphisms.infer_property _ }
    refine ⟨G, ⟨StructuredArrow.homMk ⟨I.p, I.hp, rfl⟩ ?_⟩⟩
    apply Quiver.Hom.unop_inj
    apply CategoryOfElements.ext
    change I.p.op ≫ I.i.op = j.hom.unop.1
    rw [← op_comp, I.fac]
    rfl
  refine zigzag_isConnected fun j₁ j₂ => ?_
  obtain ⟨G₁, ⟨f₁⟩⟩ := key j₁
  obtain ⟨G₂, ⟨f₂⟩⟩ := key j₂
  rw [Subsingleton.elim G₁ G₂] at f₁
  exact (Zigzag.of_inv f₁).trans (Zigzag.of_hom f₂)

/-- **`F ⊗ ∂Δ[n] = L^n F`**: the latching object of `F` at `[n]`. -/
noncomputable def tensorBoundaryIso (F : SimplexCategory ⥤ M) (n : ℕ) :
    tensor F (bdry.{v} n) ≅ Reedy.latchF SimplexReedy.reedy F ⦋n⦌ :=
  (Functor.Final.colimitIso (latchToSimp.{v} n) (simpπ _ ⋙ F)).symm ≪≫
    HasColimit.isoOfNatIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      simp only [Iso.refl_hom]
      erw [Category.comp_id, Category.id_comp]
      rfl))

end Latching

/-! ### Cosimplicial frames -/

section Frames

variable [ModelCategory M] [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

/-- Reedy-cofibrant cosimplicial objects: every latching map `L^n F → F^n` is a cofibration. -/
def IsReedyCofibrant (F : SimplexCategory ⥤ M) : Prop :=
  ∀ x, Cofibration (Reedy.latchMap SimplexReedy.reedy F x)

/-- **A cosimplicial frame** on a cofibrant `A`: a Reedy-cofibrant cosimplicial object, an
objectwise weak augmentation `F → cA`, and `F^0 = A` under which the augmentation is the identity. -/
structure CosimplicialFrame (A : M) [IsCofibrant A] where
  F : SimplexCategory ⥤ M
  reedyCofibrant : IsReedyCofibrant F
  ε : F ⟶ (Functor.const SimplexCategory).obj A
  weak : ∀ x, WeakEquivalence (ε.app x)
  e0 : F.obj ⦋0⦌ ≅ A
  e0_hom : ε.app ⦋0⦌ = e0.hom

end Frames

end Frame

end StableAdams.SectionedFibrationClassification
