module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 20992 through 21503

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes41 : Array ℕ := #[
  0x29248a4d34d36d34984820804124926920124d261041041209209249249249a01349a692612492492492492082492492,
  0x49241209a4806926d34904904124924904936106120904824d249249249020b6dc69a6d124a4922024c001b4da49b000,
  0x4d34d369a69b4db4da4934da69249241a09a4d24db69b4920820930d34926904100924120906d34d37124d2492492482,
  0x14024114934924d24924924906924924926934d249249249129249b4db6d369249269b49b4d249208249a6906d24d2]

noncomputable def test41 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes41 (i % 512))

private theorem run0 : Between test41 20992 21008 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test41 21008 21024 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test41 21024 21040 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test41 21040 21056 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test41 21056 21072 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test41 21072 21088 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test41 21088 21104 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test41 21104 21120 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test41 21120 21136 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test41 21136 21152 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test41 21152 21168 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test41 21168 21184 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test41 21184 21200 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test41 21200 21216 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test41 21216 21232 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test41 21232 21248 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test41 21248 21264 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test41 21264 21280 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test41 21280 21296 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test41 21296 21312 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test41 21312 21328 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test41 21328 21344 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test41 21344 21360 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test41 21360 21376 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test41 21376 21392 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test41 21392 21408 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test41 21408 21424 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test41 21424 21440 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test41 21440 21456 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test41 21456 21472 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test41 21472 21488 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test41 21488 21504 :=
  between_of_check (by decide +kernel)

theorem part41 : Between test41 20992 21504 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
