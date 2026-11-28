module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 24064 through 24575

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes47 : Array ℕ := #[
  0x51269b7124934e289a8005249249249249249249249241249249249247249249249209248924924a48e491449a4a4912,
  0x9249249249249249246820920924924d24924d28949124924924a49124d24924924934d249249249c9249248d2492493,
  0x924124924825124844924924928904a24d269249b49b4924d349349349a68249c9249249246e2010492492492924904,
  0x4d249a4d349349249b92449249249269249269c49449b6934924da69b4da4db69a6da49b924712724924892492080492]

noncomputable def test47 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes47 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order12
