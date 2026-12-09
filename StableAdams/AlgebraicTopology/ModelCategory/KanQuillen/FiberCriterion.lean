module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.WeakHomotopyEquivalence
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.PiBijectiveFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A Kan fibration with trivial fibres is a trivial fibration

If every boundary sphere lying over a single vertex `y` extends to a simplex over `y` (that is,
every fibre has the right lifting property against boundary inclusions), a Kan fibration `p` has
the right lifting property against all boundary inclusions (`rlp_I_of_fibres`). Proof: deform the
lifting problem over the contraction of `Δ[n]` onto its last vertex by homotopy extension at
time `0`, solve it in the fibre over the last vertex, and transport back by homotopy extension at
time `1`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Lifting along `p` of a map `T` over a homotopy below, from a given start. -/
lemma exists_path_lift [Fibration p] {L : SSet.{u}} (t : L ⟶ E) (G : L ⊗ Δ[1] ⟶ B)
    (hG : ι₀ ≫ G = t ≫ p) : ∃ T : L ⊗ Δ[1] ⟶ E, ι₀ ≫ T = t ∧ T ≫ p = G := by
  obtain ⟨T, h₀, -, hp⟩ := homotopy_extension₀ (A := (⊥ : L.Subcomplex)) p
    (CartesianMonoidalCategory.fst _ _ ≫ Subcomplex.isInitialBot.to E) t
    (Subcomplex.isInitialBot.hom_ext _ _) G hG (by
      ext _ ⟨a, _⟩
      exact a.2.elim)
  exact ⟨T, h₀, hp⟩

/-- **Fibre criterion**: a Kan fibration whose fibres are trivial lies in `I.rlp`. -/
theorem rlp_I_of_fibres [Fibration p]
    (hF : ∀ (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ E) (y : B _⦋0⦌), t ≫ p = SSet.const y →
      ∃ l : Δ[n] ⟶ E, (∂Δ[n]).ι ≫ l = t ∧ l ≫ p = SSet.const y) :
    I.rlp p := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  let G : Δ[n] ⊗ Δ[1] ⟶ B := contractLast n ≫ b
  obtain ⟨T, hT₀, hTp⟩ := exists_path_lift p t ((∂Δ[n]).ι ▷ Δ[1] ≫ G)
    (by rw [ι₀_comp_assoc, ι₀_contractLast_assoc, sq.w])
  let y : B _⦋0⦌ := b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))
  obtain ⟨l₁, hl₁, hl₁p⟩ := hF n (ι₁ ≫ T) y (by
    rw [Category.assoc, hTp, ι₁_comp_assoc, ι₁_contractLast_assoc, const_comp, comp_const])
  obtain ⟨ψ, hψ₁, hψ, hψp⟩ := homotopy_extension₁ (A := ∂Δ[n]) p T l₁ hl₁ G
    (by rw [hl₁p, ι₁_contractLast_assoc, const_comp]) hTp.symm
  exact ⟨⟨{ l := ι₀ ≫ ψ
            fac_left := by rw [← ι₀_comp_assoc, hψ, hT₀]
            fac_right := by rw [Category.assoc, hψp, ι₀_contractLast_assoc] }⟩⟩

/-! ### The fibre over a vertex -/

/-- The fibre of `p` over a vertex `y`. -/
abbrev fibre (y : B _⦋0⦌) : E.Subcomplex := (Subcomplex.ofSimplex y).preimage p

variable {p}

lemma mem_fibre_iff (y : B _⦋0⦌) {n : SimplexCategoryᵒᵖ} (x : E.obj n) :
    x ∈ (fibre p y).obj n ↔ p.app n x = (SSet.const y : E ⟶ B).app n x := by
  change p.app n x ∈ (Subcomplex.ofSimplex y).obj n ↔ _
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf]
    change B.map f.op y = B.map (n.unop.const _ 0).op y
    rw [SimplexCategory.eq_const_to_zero f]
  · intro h
    exact ⟨_, h.symm⟩

@[reassoc (attr := simp)]
lemma fibre_ι_comp (y : B _⦋0⦌) : (fibre p y).ι ≫ p = SSet.const y := by
  ext n ⟨x, hx⟩
  exact (mem_fibre_iff y x).1 hx

/-- A map lands in the fibre iff it lies over the constant map. -/
def liftFibre {A : SSet.{u}} (y : B _⦋0⦌) (f : A ⟶ E) (hf : f ≫ p = SSet.const y) :
    A ⟶ (fibre p y : SSet.{u}) :=
  Subcomplex.lift f (by
    rintro n _ ⟨a, rfl⟩
    rw [mem_fibre_iff]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hf n) a
    exact this.trans rfl)

@[reassoc (attr := simp)]
lemma liftFibre_ι {A : SSet.{u}} (y : B _⦋0⦌) (f : A ⟶ E) (hf : f ≫ p = SSet.const y) :
    liftFibre y f hf ≫ (fibre p y).ι = f := rfl

/-- The fibres of a Kan fibration are Kan complexes. -/
instance kanComplex_fibre [Fibration p] (y : B _⦋0⦌) : KanComplex (fibre p y : SSet.{u}) := by
  change IsFibrant _
  rw [isFibrant_iff, modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {t b} sq => ?_⟩
  have : HasLiftingProperty Λ[n + 1, i].ι p := (modelCategoryQuillen.fibration_iff p).1 inferInstance _
    (horn_ι_mem_J _ _)
  have sq' : CommSq (t ≫ (fibre p y).ι) Λ[n + 1, i].ι p (SSet.const y) :=
    ⟨by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]⟩
  exact ⟨⟨{ l := liftFibre y sq'.lift (by rw [sq'.fac_right])
            fac_left := by
              rw [← cancel_mono (fibre p y).ι, Category.assoc, liftFibre_ι, sq'.fac_left]
            fac_right := terminal.hom_ext _ _ }⟩⟩

instance kanComplex_stdSimplex_zero : KanComplex (Δ[0] : SSet.{u}) :=
  (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀.{u}).2 inferInstance

lemma fibration_to_stdSimplex_zero (F : SSet.{u}) [KanComplex F] :
    Fibration (stdSimplex.isTerminalObj₀.from F) :=
  (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀.{u}).1 inferInstance

/-- **A Kan fibration whose fibres are `KanW`-contractible is a trivial fibration.** -/
theorem rlp_I_of_fibre_kanW [Fibration p]
    (h : ∀ y : B _⦋0⦌, KanW (stdSimplex.isTerminalObj₀.from (fibre p y : SSet.{u}))) :
    I.rlp p := by
  refine rlp_I_of_fibres p fun n t y ht => ?_
  have := fibration_to_stdSimplex_zero (fibre p y : SSet.{u})
  have hq := rlp_I_of_kanW (h y) _ (boundary_ι_mem_I n)
  have sq : CommSq (liftFibre y t ht) (∂Δ[n]).ι (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq.lift ≫ (fibre p y).ι, ?_, ?_⟩
  · rw [sq.fac_left_assoc, liftFibre_ι]
  · rw [Category.assoc, fibre_ι_comp, comp_const]

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
