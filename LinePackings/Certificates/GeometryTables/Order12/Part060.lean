module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 30720 through 30860

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes60 : Array ℕ := #[
  0x9244024929224a48000204924924928129145205105044900029248124934da4d29201248824948929049224a4924524,
  0x36db480514]

noncomputable def test60 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes60 (i % 512))

private theorem run0 : Between test60 30720 30736 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test60 30736 30752 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test60 30752 30768 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test60 30768 30784 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test60 30784 30800 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test60 30800 30816 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test60 30816 30832 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test60 30832 30848 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test60 30848 30861 :=
  between_of_check (by decide +kernel)

theorem part60 : Between test60 30720 30861 :=
  (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 (Between.join run7 run8))))

end LinePackings.Certificates.GeometryTables.Order12
