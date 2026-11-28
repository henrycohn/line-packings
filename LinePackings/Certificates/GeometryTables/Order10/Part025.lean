module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 12800 through 13311

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes25 : Array ℕ := #[
  0x4d80000480c00000220006000008000008c00046e34db61801b2586006db6136db6c36db6db6db6da60000011371801b,
  0xc00d80000000206040c09087200006db6db6db6c36008da92261860301881c6c48000000000006020007238020da0c0,
  0xd80036c000000000000001040000064000371c1006200000c00000131189185186006c30c00c001b81b90c8e4000,
  0x200000800000104000000008000008000130036024c30d804000000000382461b8048e06db0000000000006006e00db]

noncomputable def test25 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes25 (i % 512))

private theorem run0 : Between test25 12800 12816 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test25 12816 12832 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test25 12832 12848 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test25 12848 12864 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test25 12864 12880 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test25 12880 12896 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test25 12896 12912 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test25 12912 12928 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test25 12928 12944 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test25 12944 12960 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test25 12960 12976 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test25 12976 12992 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test25 12992 13008 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test25 13008 13024 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test25 13024 13040 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test25 13040 13056 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test25 13056 13072 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test25 13072 13088 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test25 13088 13104 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test25 13104 13120 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test25 13120 13136 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test25 13136 13152 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test25 13152 13168 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test25 13168 13184 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test25 13184 13200 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test25 13200 13216 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test25 13216 13232 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test25 13232 13248 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test25 13248 13264 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test25 13264 13280 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test25 13280 13296 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test25 13296 13312 :=
  between_of_check (by decide +kernel)

theorem part25 : Between test25 12800 13312 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order10
