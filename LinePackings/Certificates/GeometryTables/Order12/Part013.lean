module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 6656 through 7167

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes13 : Array ℕ := #[
  0x4db4e44d36db6e46db91b6db6d26db6db6db6e36db8e48e36e39238db6da6db6db69b6db6d36db69b6db6d36db6db6dc,
  0x6db81a69a49b6db49b4dc71b92292349a91a49b6db6db6d801b6db6da6db6db6db6dc9234926d36dc6d36db8db4d3923,
  0x6dc6db6db49b6db6db6db6db6da6da6db6d38db6db6db6db9201236dc6e47247246db6dc6db71b6db6db6db6db6db6db,
  0x8db6d36db6e36db6dc6db8db6db6db6db6db71b6da6d36db6db6db12471b6db4da6db6db6db6db8db6db6db6db6db6db]

noncomputable def test13 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes13 (i % 512))

private theorem run0 : Between test13 6656 6672 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test13 6672 6688 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test13 6688 6704 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test13 6704 6720 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test13 6720 6736 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test13 6736 6752 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test13 6752 6768 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test13 6768 6784 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test13 6784 6800 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test13 6800 6816 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test13 6816 6832 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test13 6832 6848 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test13 6848 6864 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test13 6864 6880 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test13 6880 6896 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test13 6896 6912 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test13 6912 6928 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test13 6928 6944 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test13 6944 6960 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test13 6960 6976 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test13 6976 6992 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test13 6992 7008 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test13 7008 7024 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test13 7024 7040 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test13 7040 7056 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test13 7056 7072 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test13 7072 7088 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test13 7088 7104 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test13 7104 7120 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test13 7120 7136 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test13 7136 7152 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test13 7152 7168 :=
  between_of_check (by decide +kernel)

theorem part13 : Between test13 6656 7168 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
