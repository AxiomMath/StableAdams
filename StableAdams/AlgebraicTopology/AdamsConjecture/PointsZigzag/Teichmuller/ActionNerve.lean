module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.Coordinates
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# May naturality of the Teichmüller map of full action nerves

The coordinate Teichmüller maps `teichOIc`, `tK` form a simplicial coordinate functor `tPtsCoord` of
the point actions of the full action nerve `Δ ∘ N 𝒜_I = diagN I` of the `(S, N)` system, hence a map
`teichDiag : diagN I(F̄_q) ⟶ diagN I(ℂ)` of points. It commutes with every May map
(`teichDiag_diagMap`), and on full support it is the Teichmüller map of rigid nerves
(`teichRigPts_univ`; via `teichOIc_OPts`, `tK_KPts`). Generic tools: `op_coordComp`, `op_congr`,
`ptDiagHom_square`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve



section opGeneric

universe w

variable {S S' S'' : Type w} {H H' H'' : Type w} [Group H] [Group H'] [Group H'']
  {A : RightActData S H} {A' : RightActData S' H'} {A'' : RightActData S'' H''}

lemma op_coordComp (Φ : CoordFunctor A A') (Ψ : CoordFunctor A' A'') {r : ℕ} (p : S × (Fin r → H)) :
    (coordComp Φ Ψ).op p = Ψ.op (Φ.op p) := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext rfl (funext fun k => ?_)
  change Ψ.L (Φ.F (A.act x (prefixProd g k.castSucc))) (Φ.L (A.act x (prefixProd g k.castSucc)) (g k)) =
    Ψ.L (A'.act (Φ.F x) (prefixProd (Φ.op (x, g)).2 k.castSucc)) (Φ.L _ (g k))
  rw [Φ.prefixProd_op, ← Φ.tgt]

lemma op_congr {Φ Φ' : CoordFunctor A A'} (hF : ∀ x, Φ.F x = Φ'.F x) (hL : ∀ x g, Φ.L x g = Φ'.L x g)
    {r : ℕ} (p : S × (Fin r → H)) : Φ.op p = Φ'.op p := by
  simp only [CoordFunctor.op, hF, hL]

/-- **A commutative square of simplicial coordinate functors gives a commutative square of diagonal nerves.** -/
lemma ptDiagHom_square {X1 X2 X3 X4 : SimplexCategoryᵒᵖ ⥤ Type w} {H1 H2 H3 H4 : Type w} [Group H1] [Group H2]
    [Group H3] [Group H4] {D1 : SimpActData X1 H1} {D2 : SimpActData X2 H2} {D3 : SimpActData X3 H3}
    {D4 : SimpActData X4 H4} (a : SimpCoord D1 D2) (b : SimpCoord D2 D4) (c : SimpCoord D1 D3) (e : SimpCoord D3 D4)
    (hF : ∀ s x, (b.Φ s).F ((a.Φ s).F x) = (e.Φ s).F ((c.Φ s).F x))
    (hL : ∀ s x g, (b.Φ s).L ((a.Φ s).F x) ((a.Φ s).L x g) = (e.Φ s).L ((c.Φ s).F x) ((c.Φ s).L x g)) :
    a.ptDiagHom ≫ b.ptDiagHom = c.ptDiagHom ≫ e.ptDiagHom := by
  ext s p
  change (b.Φ s).op ((a.Φ s).op p) = (e.Φ s).op ((c.Φ s).op p)
  exact (op_coordComp (a.Φ s) (b.Φ s) (p : X1.obj s × (Fin s.unop.len → H1))).symm.trans
    ((op_congr (Φ := coordComp (a.Φ s) (b.Φ s)) (Φ' := coordComp (c.Φ s) (e.Φ s)) (hF s) (hL s) _).trans
      (op_coordComp _ _ _))

end opGeneric

section coords

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {m : ℕ}
  {I : Fin m → ℕ}

lemma OIEquiv_xc (p : (∀ u, T ⟶ P.Xs s (I u)) × (∀ A : CompSub m, T ⟶ P.G (muI I A.1))) (k : Fin (Finset.univ : Finset (Fin m)).card) :
    OIEquiv p ≫ P.xc I s Finset.univ k = p.1 (sEnum Finset.univ k) := by
  change (lift (finLift _ _) (finLift _ _) ≫ fst (P.XIS I s Finset.univ) (P.HI I)) ≫ finπ _ k = _
  rw [lift_fst]
  exact finLift_π _ _ k

lemma OIEquiv_cc (p : (∀ u, T ⟶ P.Xs s (I u)) × (∀ A : CompSub m, T ⟶ P.G (muI I A.1))) (k : Fin _) :
    OIEquiv p ≫ P.cc I s Finset.univ ≫ finπ _ k = p.2 (compEnum m k) := by
  change (lift (finLift _ _) (finLift _ _) ≫ snd (P.XIS I s Finset.univ) (P.HI I)) ≫ finπ _ k = _
  rw [lift_snd]
  exact finLift_π _ _ k

lemma yOf_sEnum (o : T ⟶ P.OI I s) (k : Fin (Finset.univ : Finset (Fin m)).card) :
    yOf o (sEnum Finset.univ k) = o ≫ P.xc I s Finset.univ k := by
  have := OIEquiv_xc (P := P) (OIEquiv.symm o) k
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

lemma cOf_compEnum (o : T ⟶ P.OI I s) (k : Fin _) :
    cOf o (compEnum m k) = o ≫ P.cc I s Finset.univ ≫ finπ _ k := by
  have := OIEquiv_cc (P := P) (OIEquiv.symm o) k
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

lemma HIEquiv_symm_π (c : ∀ A : CompSub m, T ⟶ P.G (muI I A.1)) (k : Fin _) :
    HIEquiv.symm c ≫ finπ _ k = c (compEnum m k) :=
  finLift_π _ _ _

lemma HIEquiv_compEnum (x : T ⟶ P.HI I) (k : Fin _) : HIEquiv x (compEnum m k) = x ≫ finπ _ k :=
  congrArg (x ≫ ·) (finπ_eqToHom (fun k => P.G (muI I (compEnum m k).1)) ((compEnum m).symm_apply_apply k))

end coords

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (s : SimplexCategoryᵒᵖ) {m : ℕ} (I : Fin m → ℕ)

/-- The Teichmüller map of model points of `O_{J,S}` (the object map of `teichCoord`). -/
abbrev oIota {S : Finset (Fin m)} (o : OModel (Fqbar q) I s S) : OModel ℂ I s S :=
  (fun k => mIota E _ s (o.1 k), fun k => normalizerMap E.teich (o.2 k))

/-- **On full support the coordinate Teichmüller map of `O_I` is the model Teichmüller map.** -/
theorem teichOIc_OPts (o : OModel (Fqbar q) I s Finset.univ) :
    teichOIc E s I (OPts (Fqbar q) I s Finset.univ o) = OPts ℂ I s Finset.univ (oIota E s I o) := by
  refine PZ.OIS_ext I (fun k => ?_) ?_
  · rw [teichOIc, OIEquiv_xc, OPts_xc]
    change tXp E s _ (yOf (OPts (Fqbar q) I s Finset.univ o) (sEnum Finset.univ k)) = _
    rw [yOf_sEnum, OPts_xc]
    simp only [tXp, Equiv.symm_apply_apply]
  · refine finProd_ext _ fun k => ?_
    rw [Category.assoc, Category.assoc, teichOIc, OIEquiv_cc]
    change tGp E _ (cOf (OPts (Fqbar q) I s Finset.univ o) (compEnum m k)) = _
    rw [cOf_compEnum]
    simp only [← Category.assoc, OPts_cc, finLift_π]
    simp only [tGp, MulEquiv.symm_apply_apply]

/-- **The coordinate Teichmüller map of `K_I` is the model Teichmüller map `kIota`.** -/
theorem tK_KPts (g : KModel (Fqbar q) I) : tK E I (KPts (Fqbar q) I g) = KPts ℂ I (kIota E I g) := by
  apply CartesianMonoidalCategory.hom_ext
  · refine finProd_ext _ fun t => ?_
    rw [Category.assoc, Category.assoc]
    change tK E I _ ≫ PZ.gc I t = KPts ℂ I _ ≫ PZ.gc I t
    rw [tK_gc, KPts_gc, KPts_gc]
    simp only [tGp, MulEquiv.symm_apply_apply]
    rfl
  · refine finProd_ext _ fun k => ?_
    rw [tK, lift_snd, HIEquiv_symm_π]
    change tGp E _ (HIEquiv (KPts (Fqbar q) I g ≫ PZ.hc I) (compEnum m k)) = (KPts ℂ I _ ≫ PZ.hc I) ≫ finπ _ k
    rw [HIEquiv_compEnum, KPts_hc, KPts_hc, finLift_π, finLift_π]
    simp only [tGp, MulEquiv.symm_apply_apply]
    rfl

lemma tK_one : tK E I 1 = 1 := by
  rw [← map_one (KPts (Fqbar q) I), tK_KPts, map_one, map_one]

lemma tK_mul (g h : TF (Fqbar q) ⟶ PZ.KI I) : tK E I (g * h) = tK E I g * tK E I h := by
  obtain ⟨a, rfl⟩ := (KPts (Fqbar q) I).surjective g
  obtain ⟨b, rfl⟩ := (KPts (Fqbar q) I).surjective h
  rw [← map_mul, tK_KPts, tK_KPts, tK_KPts, map_mul, map_mul]

lemma teichOKc_lift (o : TF (Fqbar q) ⟶ PZ.OI I s) (g : TF (Fqbar q) ⟶ PZ.KI I) :
    teichOKc E s I (lift o g) = lift (teichOIc E s I o) (tK E I g) := by
  rw [teichOKc, lift_fst, lift_snd]

theorem teichOIc_map {s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : TF (Fqbar q) ⟶ PZ.OI I s) :
    teichOIc E s' I (x ≫ PZ.OISmap I Finset.univ α) = teichOIc E s I x ≫ PZ.OISmap I Finset.univ α := by
  obtain ⟨o, rfl⟩ := (OPts (Fqbar q) I s Finset.univ).surjective x
  rw [← OPts_map, teichOIc_OPts, teichOIc_OPts, ← OPts_map]
  congr 1
  exact ((teichCoord E I Finset.univ).F_natural α o).symm

/-- **The Teichmüller coordinate functor of the point actions of the full action nerve of `O_I`.** -/
def tPtsCoord : SimpCoord (ptsData (PZ.actSimp I Finset.univ) (TF (Fqbar q)))
    (ptsData (PZ.actSimp I Finset.univ) (TF ℂ)) where
  Φ s :=
    { F := teichOIc E s I
      L := fun _ g => tK E I g
      tgt := fun x g => (teichOKc_act E s (lift x g)).symm.trans
        (congrArg (· ≫ PZ.actMap I s Finset.univ) (teichOKc_lift E s I x g))
      one := fun _ => tK_one E I
      mul := fun _ g h => tK_mul E I g h }
  F_natural α x := (teichOIc_map E _ I α x).symm
  L_natural _ _ _ := rfl

/-- **The Teichmüller map of the full action nerve `Δ ∘ N 𝒜_I` of the `(S, N)` system on points.** -/
def teichDiag : PZ.diagN I ⋙ coyoneda.obj (op (TF (Fqbar q))) ⟶ PZ.diagN I ⋙ coyoneda.obj (op (TF ℂ)) :=
  (diagPtsIso (PZ.actSimp I Finset.univ) (TF (Fqbar q))).hom ≫ (tPtsCoord E I).ptDiagHom ≫
    (diagPtsIso (PZ.actSimp I Finset.univ) (TF ℂ)).inv

theorem tPts_fd {n : ℕ} (d : PtMap m n) :
    (ptsCoord (fdSimpCoord PZ I d) (TF (Fqbar q))).ptDiagHom ≫ (tPtsCoord E (imgGrading I d)).ptDiagHom =
      (tPtsCoord E I).ptDiagHom ≫ (ptsCoord (fdSimpCoord PZ I d) (TF ℂ)).ptDiagHom := by
  refine ptDiagHom_square _ _ _ _ (fun s x => ?_) (fun s x g => ?_)
  · exact teichOIc_Fd E s d x
  · exact (tK_Hd E s d (lift x g)).trans (congrArg (· ≫ PZ.Hd s I d) (teichOKc_lift E s I x g))

/-- **May naturality of the Teichmüller map of full action nerves**: it commutes with every May map
`diagMap d = (F_d, H_d)`. -/
theorem teichDiag_diagMap {n : ℕ} (d : PtMap m n) :
    Functor.whiskerRight (PZ.diagMap I d) (coyoneda.obj (op (TF (Fqbar q)))) ≫ teichDiag E (imgGrading I d) =
      teichDiag E I ≫ Functor.whiskerRight (PZ.diagMap I d) (coyoneda.obj (op (TF ℂ))) := by
  have hF := diagPtsIso_diagHom (fdSimpCoord PZ I d) (TF (Fqbar q))
  have hC := diagPtsIso_diagHom (fdSimpCoord PZ I d) (TF ℂ)
  have hC' := (Iso.eq_comp_inv _).mpr hC
  change Functor.whiskerRight (fdSimpCoord PZ I d).diagHom _ ≫ _ = _ ≫ Functor.whiskerRight (fdSimpCoord PZ I d).diagHom _
  rw [hC', teichDiag, teichDiag, reassoc_of% hF, reassoc_of% (tPts_fd E I d)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **On full support the Teichmüller map of rigid nerves is the May-natural `teichDiag`.** -/
theorem teichRigPts_univ : teichRigPts E I Finset.univ = teichDiag E I := by
  have := isIso_ptsCoordOIS (Fqbar q) I Finset.univ
  have := isIso_ptsCoordOIS ℂ I Finset.univ
  have h : (teichCoord E I Finset.univ).ptDiagHom ≫ (ptsCoordOIS ℂ I Finset.univ).ptDiagHom =
      (ptsCoordOIS (Fqbar q) I Finset.univ).ptDiagHom ≫ (tPtsCoord E I).ptDiagHom := by
    refine ptDiagHom_square _ _ _ _ (fun s o => ?_) (fun s o g => ?_)
    · exact (teichOIc_OPts E s I o).symm
    · exact (tK_KPts E I g).symm
  simp only [teichRigPts, rigPtsIso, teichDiag, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    asIso_inv, asIso_hom, Category.assoc]
  rw [reassoc_of% h, IsIso.inv_hom_id_assoc]

end StableAdams.ArithmeticFractureSquare.PointNerve
