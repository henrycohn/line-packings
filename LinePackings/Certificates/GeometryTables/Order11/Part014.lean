module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 7168 through 7679

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes14 : Array ℕ := #[
  0xd261349249269309308269369a6834d24026c208049129041048221041a482492010480402603492013600003400092,
  0x6db6da4d26da69a69a49269b4d269b6db6cb6db6db6db6db20925248149208120929b6984934924d201009b49349a698,
  0x6db6012596db6d365b6da2534584810914982494924d368b6da4924d369848b69b6db6db6d24924d964b24b4932db4d3,
  0x2594524d32936db4db6db6196db6d369249b4db6db4db6da69a49b4c261a6db69b69a6da4934920c26db6db6db6d36db]

noncomputable def test14 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes14 (i % 512))

private theorem run0 : Between test14 7168 7184 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test14 7184 7200 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test14 7200 7216 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test14 7216 7232 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test14 7232 7248 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test14 7248 7264 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test14 7264 7280 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test14 7280 7296 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test14 7296 7312 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test14 7312 7328 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test14 7328 7344 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test14 7344 7360 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test14 7360 7376 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test14 7376 7392 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test14 7392 7408 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test14 7408 7424 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test14 7424 7440 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test14 7440 7456 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test14 7456 7472 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test14 7472 7488 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test14 7488 7504 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test14 7504 7520 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test14 7520 7536 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test14 7536 7552 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test14 7552 7568 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test14 7568 7584 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test14 7584 7600 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test14 7600 7616 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test14 7616 7632 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test14 7632 7648 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test14 7648 7664 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test14 7664 7680 :=
  between_of_check (by decide +kernel)

theorem part14 : Between test14 7168 7680 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
