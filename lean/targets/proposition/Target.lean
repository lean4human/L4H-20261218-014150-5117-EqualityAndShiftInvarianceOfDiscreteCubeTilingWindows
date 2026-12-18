import Mathlib

abbrev CubeWindow.Point (d : ℕ) := Fin d → ℤ
abbrev CubeWindow.Bits (d : ℕ) := Fin d → Fin 2
abbrev CubeWindow.FaceWord (d : ℕ) := {y : CubeWindow.Point d // ∀ i, -1 ≤ y i ∧ y i ≤ 1}

def CubeWindow.vertex {d : ℕ} (b : CubeWindow.Bits d) : CubeWindow.Point d :=
  fun i => (b i).val

def CubeWindow.ones {d : ℕ} : CubeWindow.Point d := fun _ => 1

def CubeWindow.IsTiling {d : ℕ} (T : Set (CubeWindow.Point d)) : Prop :=
  ∀ x : CubeWindow.Point d, ∃! b : CubeWindow.Bits d, x - CubeWindow.vertex b ∈ T

noncomputable def CubeWindow.remainder {d : ℕ} {T : Set (CubeWindow.Point d)}
    (hT : CubeWindow.IsTiling T) (x : CubeWindow.Point d) : CubeWindow.Bits d :=
  Classical.choose (hT x)

def CubeWindow.face {d : ℕ} (y : CubeWindow.FaceWord d) : Set (CubeWindow.Point d) :=
  {u | ∀ i, (0 ≤ u i ∧ u i ≤ 1) ∧ (0 ≤ u i + y.val i ∧ u i + y.val i ≤ 1)}

def CubeWindow.block {d : ℕ} (T : Set (CubeWindow.Point d)) (z : CubeWindow.Point d)
    (b : CubeWindow.Bits d) : Set (Set (CubeWindow.Point d)) :=
  CubeWindow.face '' {y : CubeWindow.FaceWord d | z + CubeWindow.vertex b - y.val ∈ T}

def CubeWindow.partition {d : ℕ} (T : Set (CubeWindow.Point d)) (z : CubeWindow.Point d) :
    Set (Set (Set (CubeWindow.Point d))) :=
  Set.range (CubeWindow.block T z)

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (T : Set (CubeWindow.Point d)) (hT : CubeWindow.IsTiling T),
    (∀ z z' : CubeWindow.Point d,
      CubeWindow.partition T z = CubeWindow.partition T z' ↔
        ∀ y w : CubeWindow.FaceWord d,
          (CubeWindow.remainder hT (z + CubeWindow.ones - y.val) =
            CubeWindow.remainder hT (z + CubeWindow.ones - w.val)) ↔
          (CubeWindow.remainder hT (z' + CubeWindow.ones - y.val) =
            CubeWindow.remainder hT (z' + CubeWindow.ones - w.val))) ∧
    ((∀ z z' : CubeWindow.Point d, CubeWindow.partition T z = CubeWindow.partition T z') ↔
      ∃ (t : CubeWindow.Point d) (H : AddSubgroup (CubeWindow.Point d)),
        (∀ x : CubeWindow.Point d, x ∈ T ↔ x - t ∈ H) ∧
        H.index = 2 ^ d ∧
        (∀ h : CubeWindow.Point d, h ∈ H ↔
          ∀ x : CubeWindow.Point d, CubeWindow.remainder hT (x + h) = CubeWindow.remainder hT x) ∧
        (∀ h : CubeWindow.Point d, h ∈ H ↔
          ∀ x : CubeWindow.Point d, (x + h ∈ T ↔ x ∈ T)) ∧
        (∀ i : Fin d, (2 ^ d : ℕ) • Pi.single i (1 : ℤ) ∈ H))
