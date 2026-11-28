module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 28160 through 28671

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes55 : Array ℕ := #[
  0x9040251291452249251a49a4934da09369249a89248269a4da9124824d20908229134c28c28a26a252249a492692682,
  0x6d34a26e44838da4d249289b4d35226126d36d00d04d391b4924d349249201252289249a0904980844924e25126d24e3,
  0x6da6da6926d20a269a4844920829228a24929248d44e38926924d24946d489a49b6936924d34924924934834e46db690,
  0x5024d24924a20904a369b6d24da72271b92471a49041241009249249849049268308369c69291c9186c39240006936db]

noncomputable def test55 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes55 (i % 512))

private theorem run0 : Between test55 28160 28176 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test55 28176 28192 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test55 28192 28208 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test55 28208 28224 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test55 28224 28240 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test55 28240 28256 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test55 28256 28272 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test55 28272 28288 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test55 28288 28304 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test55 28304 28320 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test55 28320 28336 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test55 28336 28352 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test55 28352 28368 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test55 28368 28384 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test55 28384 28400 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test55 28400 28416 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test55 28416 28432 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test55 28432 28448 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test55 28448 28464 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test55 28464 28480 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test55 28480 28496 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test55 28496 28512 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test55 28512 28528 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test55 28528 28544 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test55 28544 28560 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test55 28560 28576 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test55 28576 28592 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test55 28592 28608 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test55 28608 28624 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test55 28624 28640 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test55 28640 28656 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test55 28656 28672 :=
  between_of_check (by decide +kernel)

theorem part55 : Between test55 28160 28672 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
