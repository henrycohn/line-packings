module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 26112 through 26623

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes51 : Array ℕ := #[
  0x48000000049a4920020024026124924924824914d325b6da4926db65800009009069b0924824920c000069240b612692,
  0x40049b0100d00024924824926db49248a48a4d94124800020920d20904800000924522104990104d3498492480000012,
  0x49249249249249a4926924924904d34db4924924924d8048408452448452440400010098492000412493492490092690,
  0x4900120914924904126d34920026934da4924030000936c34d861341a6934d2492092493491492690092493492492492]

noncomputable def test51 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes51 (i % 512))

private theorem run0 : Between test51 26112 26128 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test51 26128 26144 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test51 26144 26160 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test51 26160 26176 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test51 26176 26192 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test51 26192 26208 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test51 26208 26224 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test51 26224 26240 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test51 26240 26256 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test51 26256 26272 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test51 26272 26288 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test51 26288 26304 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test51 26304 26320 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test51 26320 26336 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test51 26336 26352 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test51 26352 26368 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test51 26368 26384 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test51 26384 26400 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test51 26400 26416 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test51 26416 26432 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test51 26432 26448 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test51 26448 26464 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test51 26464 26480 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test51 26480 26496 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test51 26496 26512 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test51 26512 26528 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test51 26528 26544 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test51 26544 26560 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test51 26560 26576 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test51 26576 26592 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test51 26592 26608 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test51 26608 26624 :=
  between_of_check (by decide +kernel)

theorem part51 : Between test51 26112 26624 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
