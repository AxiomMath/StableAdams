module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

abbrev two : FinPt := FinPt.of 2

def doubleFin : FinPt ⥤ FinPt where
  obj X := FinPt.smashObj X two
  map f := FinPt.smashHom f (𝟙 two)
  map_id X := FinPt.smash.map_id (X, two)
  map_comp f g := FinPt.smash_hom_ext fun x j => by
    change (FinPt.smashHom (f ≫ g) (𝟙 two)).toFun (FinPt.smashPair x j) =
      (FinPt.smashHom g (𝟙 two)).toFun ((FinPt.smashHom f (𝟙 two)).toFun (FinPt.smashPair x j))
    simp only [FinPt.smashHom_smashPair]
    rfl

def select (keep : Fin 2 → Bool) (X : FinPt) : doubleFin.obj X ⟶ X :=
  ⟨Fin.cases 0 (fun j ↦ let ⟨x, k⟩ := finProdFinEquiv.symm j
    if keep k then x.succ else 0), rfl⟩

private theorem select_succ (keep : Fin 2 → Bool) (X : FinPt)
    (x : X.Elt) (k : Fin 2) :
    (select keep X).toFun (FinPt.smashPair x k.succ) = if keep k then x else 0 := by
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x, rfl⟩
  · rw [FinPt.smashPair_zero_left]
    change (0 : X.Elt) = if keep k then 0 else 0
    simp only [ite_self]
  rw [FinPt.smashPair_succ_succ]
  change (if keep (finProdFinEquiv.symm (finProdFinEquiv (x, k))).2
    then (finProdFinEquiv.symm (finProdFinEquiv (x, k))).1.succ else 0) = _
  rw [Equiv.symm_apply_apply]

private theorem select_natural (keep : Fin 2 → Bool) {X Y : FinPt} (f : X ⟶ Y) :
    doubleFin.map f ≫ select keep Y = select keep X ≫ f := by
  apply FinPt.smash_hom_ext
  intro x j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [FinPt.smashPair_zero_right]
    exact (doubleFin.map f ≫ select keep Y).map_zero.trans ((select keep X ≫ f).map_zero).symm
  change (select keep Y).toFun ((FinPt.smashHom f (𝟙 two)).toFun (FinPt.smashPair x j.succ)) =
    f.toFun ((select keep X).toFun (FinPt.smashPair x j.succ))
  rw [FinPt.smashHom_smashPair]
  change (select keep Y).toFun (FinPt.smashPair (f.toFun x) j.succ) = _
  simp only [select_succ]
  split
  · rfl
  · exact f.map_zero.symm

def finFold : doubleFin ⟶ 𝟭 FinPt where
  app := select (fun _ ↦ true)
  naturality _ _ f := select_natural _ f

def finCoord (i : Fin 2) : doubleFin ⟶ 𝟭 FinPt where
  app := select (fun j ↦ decide (j = i))
  naturality _ _ f := select_natural _ f

def finInsert (i : Fin 2) : 𝟭 FinPt ⟶ doubleFin where
  app X := FinPt.smashRight X two i.succ
  naturality _ _ f := (FinPt.smashRight_naturality f (𝟙 two) i.succ).symm

theorem finInsert_fold (i : Fin 2) :
    finInsert i ≫ finFold = 𝟙 (𝟭 FinPt) := by
  apply NatTrans.ext (funext fun X ↦ ?_)
  apply FinPt.hom_ext
  intro x
  change (select (fun _ ↦ true) X).toFun (FinPt.smashPair x i.succ) = x
  exact select_succ (fun _ ↦ true) X x i

theorem finInsert_coord (i j : Fin 2) (X : FinPt) :
    (finInsert i).app X ≫ (finCoord j).app X =
      if i = j then 𝟙 X else FinPt.zeroHom X X := by
  apply FinPt.hom_ext
  intro x
  change (select (fun k ↦ decide (k = j)) X).toFun (FinPt.smashPair x i.succ) = _
  rw [select_succ]
  by_cases h : i = j <;> simp [h, FinPt.zeroHom]

theorem finFold_one : finFold.app (FinPt.of 1) = FinPt.fold 2 := by
  apply FinPt.hom_ext
  intro x
  fin_cases x <;> rfl

theorem finCoord_one (i : Fin 2) : (finCoord i).app (FinPt.of 1) = FinPt.proj 2 i := by
  cases i using Fin.cases
  · apply FinPt.hom_ext
    intro x
    fin_cases x <;> rfl
  · rename_i i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    apply FinPt.hom_ext
    intro x
    fin_cases x <;> rfl

theorem finCoord_proj (S : FinPt) (i : Fin 2) (j : Fin S.n) :
    (finCoord i).app S ≫ FinPt.proj S.n j =
      FinPt.proj (S.n * 2) (finProdFinEquiv (j, i)) := by
  apply FinPt.smash_hom_ext
  intro x k
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · rw [FinPt.smashPair_zero_right]
    exact ((finCoord i).app S ≫ FinPt.proj S.n j).map_zero.trans
      (FinPt.proj (S.n * 2) (finProdFinEquiv (j, i))).map_zero.symm
  change (FinPt.proj S.n j).toFun ((select (fun s ↦ decide (s = i)) S).toFun
    (FinPt.smashPair x k.succ)) = _
  rw [select_succ]
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x, rfl⟩
  · rw [FinPt.smashPair_zero_left]
    simp only [ite_self, FinPt.Hom.map_zero]
  rw [FinPt.smashPair_succ_succ]
  by_cases hk : k = i <;> by_cases hx : x = j <;>
    simp [FinPt.proj, hk, hx, Equiv.apply_eq_iff_eq, Fin.succ_ne_zero]

def doubleGamma (B : GammaSpace.{u}) : GammaSpace.{u} where
  obj := doubleFin ⋙ B.obj
  property := B.property

def gammaFold (B : GammaSpace.{u}) : doubleGamma B ⟶ B :=
  ⟨Functor.whiskerRight finFold B.obj⟩

def gammaCoord (B : GammaSpace.{u}) (i : Fin 2) : doubleGamma B ⟶ B :=
  ⟨Functor.whiskerRight (finCoord i) B.obj⟩

def gammaInsert (B : GammaSpace.{u}) (i : Fin 2) : B ⟶ doubleGamma B :=
  ⟨Functor.whiskerRight (finInsert i) B.obj⟩

theorem gammaInsert_fold (B : GammaSpace.{u}) (i : Fin 2) :
    gammaInsert B i ≫ gammaFold B = 𝟙 B := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext (funext fun X ↦ ?_)
  change B.obj.map ((finInsert i).app X) ≫ B.obj.map (finFold.app X) = 𝟙 (B.obj.obj X)
  rw [← Functor.map_comp]
  have h : (finInsert i).app X ≫ finFold.app X = 𝟙 X :=
    congrArg (fun e : 𝟭 FinPt ⟶ 𝟭 FinPt ↦ e.app X) (finInsert_fold i)
  exact (congrArg B.obj.map h).trans (B.obj.map_id X)

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
