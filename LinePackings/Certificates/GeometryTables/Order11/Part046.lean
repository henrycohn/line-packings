module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 23552 through 24063

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes46 : Array ℕ := #[
  0x49a6db6db6db6d04804124800934d24934934d369b49369b6c849a6db6924da0d36d36934d36d269349b2d249a4d2492,
  0x6d86136c36d309349269b0024922490104da4db4c04924934926924936d36924d32494920932924914920da4926d34d2,
  0x60049369a49a6924db4db4826db6db6da6d34992022d32db60001941a49b0524d208249309a4d36c24db09249309b4da,
  0x4d369a6da4db6d34db4834920926d869a4d26c34da0934924d26db4830d24924900934d34db49b60249249a49a25a652]

noncomputable def test46 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes46 (i % 512))

private theorem run0 : Between test46 23552 23568 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test46 23568 23584 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test46 23584 23600 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test46 23600 23616 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test46 23616 23632 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test46 23632 23648 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test46 23648 23664 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test46 23664 23680 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test46 23680 23696 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test46 23696 23712 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test46 23712 23728 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test46 23728 23744 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test46 23744 23760 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test46 23760 23776 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test46 23776 23792 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test46 23792 23808 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test46 23808 23824 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test46 23824 23840 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test46 23840 23856 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test46 23856 23872 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test46 23872 23888 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test46 23888 23904 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test46 23904 23920 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test46 23920 23936 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test46 23936 23952 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test46 23952 23968 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test46 23968 23984 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test46 23984 24000 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test46 24000 24016 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test46 24016 24032 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test46 24032 24048 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test46 24048 24064 :=
  between_of_check (by decide +kernel)

theorem part46 : Between test46 23552 24064 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
