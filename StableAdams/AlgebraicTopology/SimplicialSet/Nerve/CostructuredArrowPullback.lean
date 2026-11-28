module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Simplices
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.SimplexChainPair
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma rectification of a nerve map is the nerve of the comma category

For a functor `F : C ⥤ D` of small categories and `d : D`, `L_D(N C)(d) = N C ×_{N D} N(D/d)`
(`CommaRect.LB (nerveMap.{u, u} F) d`) is isomorphic to the nerve of the comma category `F ↓ d` (`CostructuredArrow F d`):
a pair `(x, β)` of a chain `x` in `C` and `β : F(x_m) → d` is the chain `k ↦ (x_k, β ∘ F(x_k → x_m))`
(**`LBCAIso`**).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CostructuredArrowNerve

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CommaRect

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (d : D)

variable {d}

/-- The chain of `(x, β)`: `k ↦ (x_k, β ∘ F(x_k → x_m))`. -/
def toCA {m : ℕ} (x : ComposableArrows C m) (β : F.obj (x.obj (Fin.last m)) ⟶ d) :
    ComposableArrows (CostructuredArrow F d) m where
  obj k := CostructuredArrow.mk (Y := x.obj k) (F.map (x.map (homOfLE (Fin.le_last k))) ≫ β)
  map {k k'} f := CostructuredArrow.homMk (x.map f) (by
    change F.map (x.map f) ≫ F.map (x.map _) ≫ β = F.map (x.map _) ≫ β
    rw [← Category.assoc, ← F.map_comp, ← x.map_comp]
    rfl)
  map_id k := CostructuredArrow.hom_ext _ _ (by
    change x.map (𝟙 k) = 𝟙 _
    exact x.map_id k)
  map_comp f g := CostructuredArrow.hom_ext _ _ (by
    change x.map (f ≫ g) = x.map f ≫ x.map g
    exact x.map_comp f g)

lemma toCA_proj {m : ℕ} (x : ComposableArrows C m) (β : F.obj (x.obj (Fin.last m)) ⟶ d) :
    toCA F x β ⋙ CostructuredArrow.proj F d = x := rfl

lemma map_last_comp {m : ℕ} (x : ComposableArrows C m) {Z : D} (β : F.obj (x.obj (Fin.last m)) ⟶ Z) :
    F.map (x.map (homOfLE (Fin.le_last (Fin.last m)))) ≫ β = β := by
  rw [show homOfLE (Fin.le_last (Fin.last m)) = 𝟙 (Fin.last m) from rfl, x.map_id, F.map_id, Category.id_comp]

/-- **A chain in `F ↓ d` is the chain of its projection and its last label.** -/
lemma toCA_eq {m : ℕ} (y : ComposableArrows (CostructuredArrow F d) m) :
    toCA F (y ⋙ CostructuredArrow.proj F d) (y.obj (Fin.last m)).hom = y := by
  have hobj : ∀ k, (toCA F (y ⋙ CostructuredArrow.proj F d) (y.obj (Fin.last m)).hom).obj k = y.obj k := fun k =>
    congrArg (CostructuredArrow.mk (Y := (y.obj k).left)) (CostructuredArrow.w (y.map (homOfLE (Fin.le_last k))))
  refine CategoryTheory.Functor.ext hobj fun k k' f => ?_
  apply CostructuredArrow.hom_ext
  rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left,
    CostructuredArrow.eqToHom_left]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The comparison `L_D(N C)(d) → N(F ↓ d)` on simplices. -/
noncomputable def toCAs {m : ℕ} (s : (LB (nerveMap.{u, u} F) d) _⦋m⦌) : ComposableArrows (CostructuredArrow F d) m :=
  toCA F ((pullback.fst (nerveMap.{u, u} F) (fgt d)).app _ s) (exists_ofPair (nerveMap.{u, u} F) s).choose

lemma toCAs_ofPair {m : ℕ} (x : ComposableArrows C m) (β : F.obj (x.obj (Fin.last m)) ⟶ d) :
    toCAs F (ofPair (nerveMap.{u, u} F) (b := d) x β) = toCA F x β := by
  have key : ∀ (x' : ComposableArrows C m) (hx : x' = x) (β' : F.obj (x'.obj (Fin.last m)) ⟶ d),
      ofPair (nerveMap.{u, u} F) (b := d) x' β' = ofPair (nerveMap.{u, u} F) x β → toCA F x' β' = toCA F x β := by
    rintro x' rfl β' h
    rw [ofPair_injective (nerveMap.{u, u} F) x' h]
  exact key _ (fst_ofPair (nerveMap.{u, u} F) x β) _ (exists_ofPair (nerveMap.{u, u} F) _).choose_spec.symm

/-- The inverse on simplices. -/
noncomputable def ofCA {m : ℕ} (y : ComposableArrows (CostructuredArrow F d) m) : (LB (nerveMap.{u, u} F) d) _⦋m⦌ :=
  ofPair (nerveMap.{u, u} F) (y ⋙ CostructuredArrow.proj F d) (y.obj (Fin.last m)).hom

lemma toCAs_ofCA {m : ℕ} (y : ComposableArrows (CostructuredArrow F d) m) : toCAs F (ofCA F y) = y :=
  (toCAs_ofPair F _ _).trans (toCA_eq F y)

lemma ofCA_toCA {m : ℕ} (x : ComposableArrows C m) (β : F.obj (x.obj (Fin.last m)) ⟶ d) :
    ofCA F (toCA F x β) = ofPair (nerveMap.{u, u} F) x β := by
  change ofPair (nerveMap.{u, u} F) x (F.map (x.map _) ≫ β) = _
  exact congrArg (ofPair (nerveMap.{u, u} F) x) (map_last_comp F x β)

lemma ofCA_toCAs {m : ℕ} (s : (LB (nerveMap.{u, u} F) d) _⦋m⦌) : ofCA F (toCAs F s) = s := by
  obtain ⟨β, hβ⟩ := exists_ofPair (nerveMap.{u, u} F) s
  exact ((congrArg (ofCA F) ((congrArg (toCAs F) hβ).trans (toCAs_ofPair F _ _))).trans
    (ofCA_toCA F _ _)).trans hβ.symm

lemma toCAs_bijective (m : ℕ) : Function.Bijective (toCAs F (d := d) (m := m)) :=
  ⟨fun s s' h => (ofCA_toCAs F s).symm.trans ((congrArg (ofCA F) h).trans (ofCA_toCAs F s')),
    fun y => ⟨ofCA F y, toCAs_ofCA F y⟩⟩

lemma ofCA_map {m m' : ℕ} (φ : ⦋m'⦌ ⟶ ⦋m⦌) (y : ComposableArrows (CostructuredArrow F d) m) :
    (LB (nerveMap.{u, u} F) d).map φ.op (ofCA F y) = ofCA F ((nerve (CostructuredArrow F d)).map φ.op y) := by
  unfold ofCA
  apply ext_simplex (nerveMap.{u, u} F)
  · rw [NatTrans.naturality_apply]
    refine (congrArg (fun z => (nerve C).map φ.op z) (fst_ofPair _ _ _)).trans ?_
    exact (fst_ofPair _ _ _).symm
  · rw [NatTrans.naturality_apply]
    refine (congrArg (fun z => (nerve (Over d)).map φ.op z) (snd_ofPair _ _ _)).trans ?_
    refine Eq.trans ?_ (snd_ofPair _ _ _).symm
    refine (overChain_restr _ _ _).trans ?_
    exact congrArg (overChain _) (CostructuredArrow.w (y.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last m'))))))

lemma toCAs_map {m m' : ℕ} (φ : ⦋m'⦌ ⟶ ⦋m⦌) (s : (LB (nerveMap.{u, u} F) d) _⦋m⦌) :
    toCAs F ((LB (nerveMap.{u, u} F) d).map φ.op s) = (nerve (CostructuredArrow F d)).map φ.op (toCAs F s) := by
  rw [← ofCA_toCAs F s, ofCA_map, toCAs_ofCA]
  exact toCAs_ofCA F _

variable (d) in
/-- **`L_D(N C)(d) ≅ N(F ↓ d)`.** -/
noncomputable def LBCAIso : LB (nerveMap.{u, u} F) d ≅ nerve (CostructuredArrow F d) :=
  NatIso.ofComponents (fun U => (Equiv.ofBijective (toCAs F (m := U.unop.len)) (toCAs_bijective F _)).toIso)
    (fun {U V} θ => by
      obtain ⟨⟨m⟩⟩ := U
      obtain ⟨⟨m'⟩⟩ := V
      ext s
      exact toCAs_map F θ.unop s)

end StableAdams.GammaSpaceHomotopyTheory.CostructuredArrowNerve
