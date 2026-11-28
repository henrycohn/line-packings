module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 23552 through 24063

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes46 : Array ℕ := #[
  0x69a69a6d26924924d491b6936d24934924d24926926924924db4926d36da6da69b69b4924d249249b4d369c924924924,
  0x4004d04934d372492492472492392491b9249248e38db7248e39248db4db4d26e46da6936db69a4924db6c241b69b49b,
  0x8925148e49248d29246c000371c4e34a34a069b6dc8d269369b69a69b4926e36d47226da4d34db6d369a6e24da492692,
  0x49449249249349b4924d20944a24a24a46a45127229124a49224924d249a49269a69a49a4d34d269a4924db6934da414]

noncomputable def test46 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes46 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order12
