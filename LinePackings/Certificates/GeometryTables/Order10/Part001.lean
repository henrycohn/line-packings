module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 512 through 1023

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes1 : Array ℕ := #[
  0x6db1180db0db6d88dc91b6c36db8db01c91c7247008d865b8db25b6d86e30432249236236dc6db6db6dc6db6db0db6db,
  0x9249241048589008c000000012000012001b0181188c46206210602080c91040d82c361b6c371b6c36236c00db6db24b,
  0x65800380080000011c7208e392490492471c00000010300b0601239238c19230000248c002000002082060910c864920,
  0x9201249249247247248dc6c492490000492486192402492400092482412480820010000022404124981c0192492e4123]

noncomputable def test1 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes1 (i % 512))

private theorem run0 : Between test1 512 528 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test1 528 544 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test1 544 560 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test1 560 576 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test1 576 592 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test1 592 608 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test1 608 624 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test1 624 640 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test1 640 656 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test1 656 672 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test1 672 688 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test1 688 704 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test1 704 720 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test1 720 736 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test1 736 752 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test1 752 768 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test1 768 784 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test1 784 800 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test1 800 816 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test1 816 832 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test1 832 848 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test1 848 864 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test1 864 880 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test1 880 896 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test1 896 912 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test1 912 928 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test1 928 944 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test1 944 960 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test1 960 976 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test1 976 992 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test1 992 1008 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test1 1008 1024 :=
  between_of_check (by decide +kernel)

theorem part1 : Between test1 512 1024 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order10
