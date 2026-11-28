module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 20480 through 20991

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes40 : Array ℕ := #[
  0x69b6026e36db6db6db6db4db69c9238dc9246937248e39148244da4d249a8d25127134d24924934da6926924989248d2,
  0x4937127126da6d249371c6db4db89b8da69001449869a4da4da6a36db92391c7248db6d36db4d36db4db69b6d36db923,
  0x8e47249244d28db69c6db71b6da6d36db71b6da72492371c51a4d24d36db8dc9248dc7224da4824d369b6924da4a3512,
  0x4d36d24936d36da4db9234934924a36db69b4e46c26db69b51a69c92492391c8dc92391c9248e3724724920924924924]

noncomputable def test40 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes40 (i % 512))

private theorem run0 : Between test40 20480 20496 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test40 20496 20512 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test40 20512 20528 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test40 20528 20544 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test40 20544 20560 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test40 20560 20576 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test40 20576 20592 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test40 20592 20608 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test40 20608 20624 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test40 20624 20640 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test40 20640 20656 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test40 20656 20672 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test40 20672 20688 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test40 20688 20704 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test40 20704 20720 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test40 20720 20736 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test40 20736 20752 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test40 20752 20768 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test40 20768 20784 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test40 20784 20800 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test40 20800 20816 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test40 20816 20832 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test40 20832 20848 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test40 20848 20864 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test40 20864 20880 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test40 20880 20896 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test40 20896 20912 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test40 20912 20928 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test40 20928 20944 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test40 20944 20960 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test40 20960 20976 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test40 20976 20992 :=
  between_of_check (by decide +kernel)

theorem part40 : Between test40 20480 20992 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
