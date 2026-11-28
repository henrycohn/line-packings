module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 7168 through 7679

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes14 : Array ℕ := #[
  0x1801b6c000041801b8219000038c01040d88240006db6000c460012492492460000081a09491b0249246c0012324604,
  0x220000026000044d880010120390b1200048648cc8208000000c000000000009404b61b6db0c000b0236007180008c0,
  0x90402300462410808b0001207040040126007048020901200245100000000db00000000360001b00291b90001c898020,
  0x8041800000000480000002412480090040009b4800825108022000000001209209241200004d26906934e20d8900843]

noncomputable def test14 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes14 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order10
