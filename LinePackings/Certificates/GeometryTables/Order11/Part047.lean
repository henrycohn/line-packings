module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 24064 through 24575

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes47 : Array ℕ := #[
  0xd30c34c261b09b6030d06d301b49869a6c26db4836db6c36d241b49b6db6d26934820cb69241149a402492492493492,
  0x6cb6db6db6d80db6c06db6db2906d34da6934024d36c065269b6d36c865b6d86da6db4c02126db2db6c06db65a089003,
  0x4022d925a4d221b08240269a6da6924926924d36924926934d821049224a00340a2824994534cb6d364b6d96db6db6cb,
  0x25129369a4db69369249205269000a65249201009245b29a2006926024186820c24410496ca69b6da0c9252412491252]

noncomputable def test47 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes47 (i % 512))

private theorem run0 : Between test47 24064 24080 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test47 24080 24096 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test47 24096 24112 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test47 24112 24128 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test47 24128 24144 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test47 24144 24160 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test47 24160 24176 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test47 24176 24192 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test47 24192 24208 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test47 24208 24224 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test47 24224 24240 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test47 24240 24256 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test47 24256 24272 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test47 24272 24288 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test47 24288 24304 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test47 24304 24320 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test47 24320 24336 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test47 24336 24352 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test47 24352 24368 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test47 24368 24384 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test47 24384 24400 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test47 24400 24416 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test47 24416 24432 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test47 24432 24448 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test47 24448 24464 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test47 24464 24480 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test47 24480 24496 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test47 24496 24512 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test47 24512 24528 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test47 24528 24544 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test47 24544 24560 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test47 24560 24576 :=
  between_of_check (by decide +kernel)

theorem part47 : Between test47 24064 24576 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
