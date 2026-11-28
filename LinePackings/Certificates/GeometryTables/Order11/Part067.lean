module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 34304 through 34815

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes67 : Array ℕ := #[
  0x4930900924000100924924110c804109a09041241049a09269a69869b0024804924924d00934926d24c0000000010,
  0x6db4936d82926da6d068a0034d341a6da49269241b69b0db4da4996d24d84db0906924836124c20134db6d041b6db209,
  0x6924db6d26c26db69b09a6db6d20006124926034132924d22c04084104024004100004806926c249005361a6db6db41b,
  0x49a4904936db6920926916db6db69249249b6d26d24936db6db61a6134120980800034c24584db4db61a6136134db4d2]

noncomputable def test67 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes67 (i % 512))

private theorem run0 : Between test67 34304 34320 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test67 34320 34336 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test67 34336 34352 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test67 34352 34368 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test67 34368 34384 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test67 34384 34400 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test67 34400 34416 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test67 34416 34432 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test67 34432 34448 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test67 34448 34464 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test67 34464 34480 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test67 34480 34496 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test67 34496 34512 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test67 34512 34528 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test67 34528 34544 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test67 34544 34560 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test67 34560 34576 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test67 34576 34592 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test67 34592 34608 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test67 34608 34624 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test67 34624 34640 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test67 34640 34656 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test67 34656 34672 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test67 34672 34688 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test67 34688 34704 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test67 34704 34720 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test67 34720 34736 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test67 34736 34752 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test67 34752 34768 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test67 34768 34784 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test67 34784 34800 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test67 34800 34816 :=
  between_of_check (by decide +kernel)

theorem part67 : Between test67 34304 34816 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
