module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 29184 through 29695

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes57 : Array ℕ := #[
  0x4929124924924d24944d249a8920248904e469a09048000288282252209c9129244934d2720924923493892124920124,
  0x69249249a49b4930925124db4d24934d24a489249471b7128925248924926908a44e44934949234db9249240a2924892,
  0x4926da4946db5124920a248209a4926924da6d24db49251b6d34d04d349b4924800924926921224d34904924d871249c,
  0x4d249a4d24d249369209252471c69349351a4124938d26a249a4d05126da4944924a24949244a44924804920a0412492]

noncomputable def test57 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes57 (i % 512))

private theorem run0 : Between test57 29184 29200 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test57 29200 29216 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test57 29216 29232 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test57 29232 29248 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test57 29248 29264 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test57 29264 29280 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test57 29280 29296 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test57 29296 29312 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test57 29312 29328 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test57 29328 29344 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test57 29344 29360 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test57 29360 29376 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test57 29376 29392 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test57 29392 29408 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test57 29408 29424 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test57 29424 29440 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test57 29440 29456 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test57 29456 29472 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test57 29472 29488 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test57 29488 29504 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test57 29504 29520 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test57 29520 29536 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test57 29536 29552 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test57 29552 29568 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test57 29568 29584 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test57 29584 29600 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test57 29600 29616 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test57 29616 29632 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test57 29632 29648 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test57 29648 29664 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test57 29664 29680 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test57 29680 29696 :=
  between_of_check (by decide +kernel)

theorem part57 : Between test57 29184 29696 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
