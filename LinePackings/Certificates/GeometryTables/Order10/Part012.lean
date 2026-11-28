module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 6144 through 6655

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes12 : Array ℕ := #[
  0x4804849208008148205008401000049249226a38e489490960070001201b12451082472471300000000000200248268b,
  0x940000030824e00d040330350209b1188d352000308010091812001c00000000010400020849384892451c000000,
  0x249250000000480001b4d25035100d0413492412692892002502412480000000000092000010000104120094012800,
  0x9030db8240e490471b9200490040248000c0104904924600000618800020000002000010102692902502400000000012]

noncomputable def test12 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes12 (i % 512))

private theorem run0 : Between test12 6144 6160 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test12 6160 6176 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test12 6176 6192 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test12 6192 6208 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test12 6208 6224 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test12 6224 6240 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test12 6240 6256 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test12 6256 6272 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test12 6272 6288 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test12 6288 6304 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test12 6304 6320 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test12 6320 6336 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test12 6336 6352 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test12 6352 6368 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test12 6368 6384 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test12 6384 6400 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test12 6400 6416 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test12 6416 6432 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test12 6432 6448 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test12 6448 6464 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test12 6464 6480 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test12 6480 6496 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test12 6496 6512 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test12 6512 6528 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test12 6528 6544 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test12 6544 6560 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test12 6560 6576 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test12 6576 6592 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test12 6592 6608 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test12 6608 6624 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test12 6624 6640 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test12 6640 6656 :=
  between_of_check (by decide +kernel)

theorem part12 : Between test12 6144 6656 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order10
