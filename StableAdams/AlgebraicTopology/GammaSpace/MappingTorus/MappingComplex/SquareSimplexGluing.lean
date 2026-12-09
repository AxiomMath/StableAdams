module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.Square
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Gluing two simplices along the diagonal of the simplicial square

The two ordered triangles of `Δ[1] ⊗ Δ[1]` glue whenever their actual diagonal
maps agree. No extension or fibrancy hypothesis is used.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

private def below {k : SimplexCategoryᵒᵖ} (t s : interval.{u}.obj k) : Prop :=
  ∀ i, (SSet.stdSimplex.objEquiv t).toOrderHom i ≤
    (SSet.stdSimplex.objEquiv s).toOrderHom i

private theorem comparable {k : SimplexCategoryᵒᵖ} (t s : interval.{u}.obj k) :
    below t s ∨ below s t := by
  classical
  by_cases h : below t s
  · exact Or.inl h
  · right
    obtain ⟨i, hi⟩ := not_forall.mp h
    intro j
    by_contra hj
    have ht := (SSet.stdSimplex.objEquiv t).toOrderHom.monotone
    have hs := (SSet.stdSimplex.objEquiv s).toOrderHom.monotone
    have hti : ((SSet.stdSimplex.objEquiv t).toOrderHom i).val < 2 := Fin.is_lt _
    have hsj : ((SSet.stdSimplex.objEquiv s).toOrderHom j).val < 2 := Fin.is_lt _
    rcases le_total i j with hij | hji
    · have := ht hij
      omega
    · have := hs hji
      omega

private theorem equal_of_both {k : SimplexCategoryᵒᵖ}
    {t s : interval.{u}.obj k} (h : below t s) (h' : below s t) : t = s := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  exact DFunLike.ext _ _ fun i => le_antisymm (h i) (h' i)

private def squareRank {k : SimplexCategoryᵒᵖ} (t s : interval.{u}.obj k) :
    (Δ[2] : SSet.{u}).obj k :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk {
    toFun := fun i => ⟨((SSet.stdSimplex.objEquiv t).toOrderHom i).val +
      ((SSet.stdSimplex.objEquiv s).toOrderHom i).val, by
        have ht : ((SSet.stdSimplex.objEquiv t).toOrderHom i).val < 2 := Fin.is_lt _
        have hs : ((SSet.stdSimplex.objEquiv s).toOrderHom i).val < 2 := Fin.is_lt _
        change _ < 3
        omega⟩
    monotone' := fun i j hij => by
      have := (SSet.stdSimplex.objEquiv t).toOrderHom.monotone hij
      have := (SSet.stdSimplex.objEquiv s).toOrderHom.monotone hij
      change ((SSet.stdSimplex.objEquiv t).toOrderHom i).val +
        ((SSet.stdSimplex.objEquiv s).toOrderHom i).val ≤
        ((SSet.stdSimplex.objEquiv t).toOrderHom j).val +
        ((SSet.stdSimplex.objEquiv s).toOrderHom j).val
      omega })

private theorem squareRank_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (t s : interval.{u}.obj k) :
    squareRank (interval.map θ t) (interval.map θ s) = (Δ[2] : SSet.{u}).map θ
      (squareRank t s) := rfl

private theorem below_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    {t s : interval.{u}.obj k} (h : below t s) :
    below (interval.map θ t) (interval.map θ s) :=
  fun i => h (θ.unop.toOrderHom i)

private theorem squareRank_diagonal {k : SimplexCategoryᵒᵖ} (t : interval.{u}.obj k) :
    squareRank t t = (SSet.stdSimplex.δ (1 : Fin 3)).app k t := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change ((SSet.stdSimplex.objEquiv t).toOrderHom i).val +
    ((SSet.stdSimplex.objEquiv t).toOrderHom i).val =
    ((1 : Fin 3).succAbove ((SSet.stdSimplex.objEquiv t).toOrderHom i)).val
  generalize he : (SSet.stdSimplex.objEquiv t).toOrderHom i = v
  fin_cases v <;> rfl

private theorem triangle_diagonal {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    (hd : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = SSet.stdSimplex.δ 1 ≫ β)
    {k : SimplexCategoryᵒᵖ} (t : interval.{u}.obj k) :
    α.app k (squareRank t t) = β.app k (squareRank t t) := by
  rw [squareRank_diagonal]
  exact congrArg (fun m : interval ⟶ X => m.app k t) hd

private def triangleValue {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    {k : SimplexCategoryᵒᵖ} (t s : interval.{u}.obj k) : X.obj k := by
  classical
  exact if below t s then α.app k (squareRank t s) else β.app k (squareRank t s)

private theorem triangleValue_upper {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    {k : SimplexCategoryᵒᵖ} (t s : interval.{u}.obj k) (h : below t s) :
    triangleValue α β t s = α.app k (squareRank t s) := by
  classical
  simp [triangleValue, h]

private theorem triangleValue_lower {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    (hd : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = SSet.stdSimplex.δ 1 ≫ β)
    {k : SimplexCategoryᵒᵖ} (t s : interval.{u}.obj k) (h : below s t) :
    triangleValue α β t s = β.app k (squareRank t s) := by
  classical
  by_cases h' : below t s
  · have he := equal_of_both h' h
    subst s
    rw [triangleValue_upper α β t t h']
    exact triangle_diagonal α β hd t
  · simp [triangleValue, h']

/-- Square obtained by gluing the upper and lower actual simplex maps on their diagonal. -/
def squareOfTriangles {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    (hd : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = SSet.stdSimplex.δ 1 ≫ β) :
    interval ⊗ interval ⟶ X where
  app k := TypeCat.ofHom fun z => triangleValue α β z.1 z.2
  naturality k l θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨t, s⟩
    rcases comparable t s with h | h
    · change triangleValue α β (interval.map θ t) (interval.map θ s) =
        X.map θ (triangleValue α β t s)
      rw [triangleValue_upper α β _ _ (below_map θ h),
        triangleValue_upper α β _ _ h, squareRank_map]
      exact NatTrans.naturality_apply α θ _
    · change triangleValue α β (interval.map θ t) (interval.map θ s) =
        X.map θ (triangleValue α β t s)
      rw [triangleValue_lower α β hd _ _ (below_map θ h),
        triangleValue_lower α β hd _ _ h, squareRank_map]
      exact NatTrans.naturality_apply β θ _

private theorem squareRank_zero_left {k : SimplexCategoryᵒᵖ} (t : interval.{u}.obj k) :
    squareRank (endpoint 0 k) t = (SSet.stdSimplex.δ (2 : Fin 3)).app k t := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change 0 + ((SSet.stdSimplex.objEquiv t).toOrderHom i).val =
    ((2 : Fin 3).succAbove ((SSet.stdSimplex.objEquiv t).toOrderHom i)).val
  generalize he : (SSet.stdSimplex.objEquiv t).toOrderHom i = v
  fin_cases v <;> rfl

private theorem squareRank_one_right {k : SimplexCategoryᵒᵖ} (t : interval.{u}.obj k) :
    squareRank t (endpoint 1 k) = (SSet.stdSimplex.δ (0 : Fin 3)).app k t := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change ((SSet.stdSimplex.objEquiv t).toOrderHom i).val + 1 =
    ((0 : Fin 3).succAbove ((SSet.stdSimplex.objEquiv t).toOrderHom i)).val
  generalize he : (SSet.stdSimplex.objEquiv t).toOrderHom i = v
  fin_cases v <;> rfl

private theorem squareRank_comm {k : SimplexCategoryᵒᵖ} (t s : interval.{u}.obj k) :
    squareRank t s = squareRank s t := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  exact Nat.add_comm _ _

/-- The bottom side is the lower triangle's face opposite vertex two. -/
theorem squareOfTriangles_outer_zero {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    (hd : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = SSet.stdSimplex.δ 1 ≫ β) :
    squareOuterSide 0 ≫ squareOfTriangles α β hd = SSet.stdSimplex.δ 2 ≫ β := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro t
  change triangleValue α β t (endpoint 0 k) = _
  rw [triangleValue_lower α β hd _ _ (fun _ => Fin.zero_le _),
    squareRank_comm, squareRank_zero_left]
  rfl

/-- The top side is the upper triangle's face opposite vertex zero. -/
theorem squareOfTriangles_outer_one {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    (hd : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = SSet.stdSimplex.δ 1 ≫ β) :
    squareOuterSide 1 ≫ squareOfTriangles α β hd = SSet.stdSimplex.δ 0 ≫ α := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro t
  change triangleValue α β t (endpoint 1 k) = _
  rw [triangleValue_upper α β _ _ (fun _ => Fin.le_last _), squareRank_one_right]
  rfl

/-- The left side is the upper triangle's face opposite vertex two. -/
theorem squareOfTriangles_inner_zero {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    (hd : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = SSet.stdSimplex.δ 1 ≫ β) :
    squareInnerSide 0 ≫ squareOfTriangles α β hd = SSet.stdSimplex.δ 2 ≫ α := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro t
  change triangleValue α β (endpoint 0 k) t = _
  rw [triangleValue_upper α β _ _ (fun _ => Fin.zero_le _), squareRank_zero_left]
  rfl

/-- The right side is the lower triangle's face opposite vertex zero. -/
theorem squareOfTriangles_inner_one {X : SSet.{u}}
    (α β : (Δ[2] : SSet.{u}) ⟶ X)
    (hd : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = SSet.stdSimplex.δ 1 ≫ β) :
    squareInnerSide 1 ≫ squareOfTriangles α β hd = SSet.stdSimplex.δ 0 ≫ β := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro t
  change triangleValue α β (endpoint 1 k) t = _
  rw [triangleValue_lower α β hd _ _ (fun _ => Fin.le_last _),
    squareRank_comm, squareRank_one_right]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
