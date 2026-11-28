module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 10752 through 11263

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes21 : Array ℕ := #[
  0x1480248070000000000000000000200000000000000000000000000000001a6c0000000000123880100004000000,
  0x4006800000000000000808930c26108c049009260060040209261490041c1248000000001134000048c2004000000000,
  0x110120000004920006da6d84d90d00d009a6424000c26800980026120130db6db0000000000400000120a0000610410,
  0x69b49a01b6804900000020000da4924924db00068001849b51251042001b0000026d00034d04134004134db200000602]

noncomputable def test21 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes21 (i % 512))

private theorem run0 : Between test21 10752 10768 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test21 10768 10784 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test21 10784 10800 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test21 10800 10816 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test21 10816 10832 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test21 10832 10848 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test21 10848 10864 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test21 10864 10880 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test21 10880 10896 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test21 10896 10912 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test21 10912 10928 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test21 10928 10944 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test21 10944 10960 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test21 10960 10976 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test21 10976 10992 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test21 10992 11008 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test21 11008 11024 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test21 11024 11040 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test21 11040 11056 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test21 11056 11072 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test21 11072 11088 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test21 11088 11104 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test21 11104 11120 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test21 11120 11136 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test21 11136 11152 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test21 11152 11168 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test21 11168 11184 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test21 11184 11200 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test21 11200 11216 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test21 11216 11232 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test21 11232 11248 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test21 11248 11264 :=
  between_of_check (by decide +kernel)

theorem part21 : Between test21 10752 11264 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order10
