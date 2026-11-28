module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 18432 through 18943

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes36 : Array ℕ := #[
  0x6d34db7234d34db6db69b6db6db6db0048da6db4db6db8e369b8d469c91b6da49a6e36dc71491b69b4db6db71c6db69b,
  0x6da6db6db4db6d369a6db6da6db6da7249249249246e39248e24926924db69b4db69c6e39136e371b8db51b6da6d36db,
  0x6db6db6da6db8db6e38db6db6dc6db6db6db6dc8e36db8db6d25135124d26924d249b4da6da6d249349369369a4934dc,
  0x71b6db8e36e36db6db6db6db6db6db6db6db6db0e36db6db6d36db6db6db6db6db6db6db6d36db6db6db71b8dc8e369b]

noncomputable def test36 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes36 (i % 512))

private theorem run0 : Between test36 18432 18448 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test36 18448 18464 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test36 18464 18480 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test36 18480 18496 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test36 18496 18512 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test36 18512 18528 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test36 18528 18544 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test36 18544 18560 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test36 18560 18576 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test36 18576 18592 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test36 18592 18608 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test36 18608 18624 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test36 18624 18640 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test36 18640 18656 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test36 18656 18672 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test36 18672 18688 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test36 18688 18704 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test36 18704 18720 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test36 18720 18736 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test36 18736 18752 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test36 18752 18768 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test36 18768 18784 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test36 18784 18800 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test36 18800 18816 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test36 18816 18832 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test36 18832 18848 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test36 18848 18864 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test36 18864 18880 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test36 18880 18896 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test36 18896 18912 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test36 18912 18928 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test36 18928 18944 :=
  between_of_check (by decide +kernel)

theorem part36 : Between test36 18432 18944 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
