module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 20480 through 20991

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes40 : Array ℕ := #[
  0x49a49a6926134936504026924924924d00d34db4d36d80104804124d2083492492412492493612690490492412412482,
  0x60249b6936d341a4800000126c2490690010000010493412492012413092092412490012482490083092613400610010,
  0x40048249a41a6d800049a49009a6824034da0d00126984d249049a01a4d26c00130926026980124980136d36db69a4da,
  0x4824924984024924920934d36924920924da4936924da4db4da49b6d34d249b49a49b4d26d26d049269a6d34db602000]

noncomputable def test40 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes40 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order11
