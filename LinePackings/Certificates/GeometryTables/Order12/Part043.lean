module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 22016 through 22527

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes43 : Array ℕ := #[
  0x92471291a8dc6e26d36d24934da6d369a8db4dc71b71c4d36db49349249b4db69a91b4e36a28e38a34e38208808c34db,
  0x4d34db6db4db6e49249249249247249249249238e372491489a4d24d38db9238da49491c9244dc9134db492924493922,
  0x8a489271c69a49a4d28924924c04924936924d24924924925124934d24924d26924924db69a69a6db6da6d36924d2692,
  0x4da6d46926926da6934924d36d371a6db4db4926d369b69a5229248949224a48a44a291451b5148947247248d371c6dc]

noncomputable def test43 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes43 (i % 512))

private theorem run0 : Between test43 22016 22032 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test43 22032 22048 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test43 22048 22064 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test43 22064 22080 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test43 22080 22096 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test43 22096 22112 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test43 22112 22128 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test43 22128 22144 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test43 22144 22160 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test43 22160 22176 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test43 22176 22192 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test43 22192 22208 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test43 22208 22224 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test43 22224 22240 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test43 22240 22256 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test43 22256 22272 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test43 22272 22288 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test43 22288 22304 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test43 22304 22320 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test43 22320 22336 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test43 22336 22352 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test43 22352 22368 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test43 22368 22384 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test43 22384 22400 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test43 22400 22416 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test43 22416 22432 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test43 22432 22448 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test43 22448 22464 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test43 22464 22480 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test43 22480 22496 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test43 22496 22512 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test43 22512 22528 :=
  between_of_check (by decide +kernel)

theorem part43 : Between test43 22016 22528 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
