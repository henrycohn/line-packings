module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 1536 through 2047

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes3 : Array ℕ := #[
  0x69b0586d30224936db6d80030db6db69a49361b6db61b6e31248e470b6e36db0db6c34d86db71b6db6db8db6e36db6db,
  0xa21221132cc0001046d36da6948a31131036248e471c90c0e40e30c20e08e40e391b6dc7248dc6c471c8e43030e48e0,
  0x8e28a24930c06034da6d30dc0001034d251b6db6c34db6d26db71b71c6db69c6e371b6e36dc0e36004c0022493918904,
  0x7180180c071b6dc6d86db7236d861b04300000000381c00000011c8e01000006e38e49240001041001199247098e371c]

noncomputable def test3 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes3 (i % 512))

private theorem run0 : Between test3 1536 1552 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test3 1552 1568 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test3 1568 1584 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test3 1584 1600 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test3 1600 1616 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test3 1616 1632 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test3 1632 1648 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test3 1648 1664 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test3 1664 1680 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test3 1680 1696 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test3 1696 1712 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test3 1712 1728 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test3 1728 1744 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test3 1744 1760 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test3 1760 1776 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test3 1776 1792 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test3 1792 1808 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test3 1808 1824 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test3 1824 1840 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test3 1840 1856 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test3 1856 1872 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test3 1872 1888 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test3 1888 1904 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test3 1904 1920 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test3 1920 1936 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test3 1936 1952 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test3 1952 1968 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test3 1968 1984 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test3 1984 2000 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test3 2000 2016 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test3 2016 2032 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test3 2032 2048 :=
  between_of_check (by decide +kernel)

theorem part3 : Between test3 1536 2048 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order10
