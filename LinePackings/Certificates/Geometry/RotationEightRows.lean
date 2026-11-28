module

public import LinePackings.Certificates.Geometry.RotationDartCheck
public import LinePackings.Census.PackedDisk.Tables.Order8
public import LinePackings.Census.EightCatalogueData

/-! # The packed table and the signed eight-line catalogue

At each source index both encodings have the same order and every ordered
pair of labels has the same positive and negative dart bits.
-/

@[expose] public section
namespace LinePackings.Census.EightPackedRows
open PackedDisk

abbrev rotation (i : Fin ntab8) : CatalogueRotation 8 :=
  (eightCatalogue[i.val]'(show i.val < eightCatalogue.size from i.isLt)).rotation

private theorem check_all : ∀ i : Fin ntab8,
    PackedDartsAgree.check 8 (entry tab8 i.val) (rotation i) = true := by
  decide +kernel

theorem darts (i : Fin ntab8) : PackedDartsAgree 8 (entry tab8 i.val) (rotation i) :=
  PackedDartsAgree.of_check (check_all i)

end LinePackings.Census.EightPackedRows
