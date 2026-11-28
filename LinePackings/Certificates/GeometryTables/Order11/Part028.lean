module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 14336 through 14847

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes28 : Array ℕ := #[
  0x934124db4934134d809b01b6d80db6da69b49b4d34db6da6da69b6d96cb6da6c34db6db61b6db6da4db6db0da6db6db,
  0x6db0db0db6916c12122494012122916514db25208a69349240009148841249108144a44a009292400241492492412492,
  0x2db6db6da69b6db6d36db6db69a49b6db6db6db6db6db6db6db6db69b6da0036db6db6db6db6db6db6db6db69061b692,
  0x6db6da6db69b6db6db6934d169b6db4d36db6db6db6db6db6d369b69b6db6db6db60249b68b48b64965b6db24925b64b]

noncomputable def test28 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes28 (i % 512))

private theorem run0 : Between test28 14336 14352 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test28 14352 14368 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test28 14368 14384 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test28 14384 14400 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test28 14400 14416 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test28 14416 14432 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test28 14432 14448 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test28 14448 14464 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test28 14464 14480 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test28 14480 14496 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test28 14496 14512 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test28 14512 14528 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test28 14528 14544 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test28 14544 14560 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test28 14560 14576 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test28 14576 14592 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test28 14592 14608 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test28 14608 14624 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test28 14624 14640 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test28 14640 14656 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test28 14656 14672 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test28 14672 14688 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test28 14688 14704 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test28 14704 14720 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test28 14720 14736 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test28 14736 14752 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test28 14752 14768 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test28 14768 14784 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test28 14784 14800 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test28 14800 14816 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test28 14816 14832 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test28 14832 14848 :=
  between_of_check (by decide +kernel)

theorem part28 : Between test28 14336 14848 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
