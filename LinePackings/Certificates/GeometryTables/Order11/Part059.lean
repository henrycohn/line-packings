module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 30208 through 30719

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes59 : Array ℕ := #[
  0x4d26d36c269a6da41009069049164a65b4924924924d24824924924120904920020124924924924924924d24d24da480,
  0x49b49249249249a41b4824924da4d240000008208249249269240248269245284264a41249a249680402492493492692,
  0x6db4da6136d844061009a0d14d34d128b4d34c24934904126124d869a0926924d0012090492482492412494092490412,
  0x49249049249221249248249a40225228a49249249249269269b45169a4da09204241209249a4c22010104934d34934d8]

noncomputable def test59 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes59 (i % 512))

private theorem run0 : Between test59 30208 30224 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test59 30224 30240 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test59 30240 30256 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test59 30256 30272 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test59 30272 30288 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test59 30288 30304 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test59 30304 30320 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test59 30320 30336 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test59 30336 30352 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test59 30352 30368 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test59 30368 30384 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test59 30384 30400 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test59 30400 30416 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test59 30416 30432 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test59 30432 30448 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test59 30448 30464 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test59 30464 30480 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test59 30480 30496 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test59 30496 30512 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test59 30512 30528 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test59 30528 30544 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test59 30544 30560 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test59 30560 30576 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test59 30576 30592 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test59 30592 30608 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test59 30608 30624 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test59 30624 30640 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test59 30640 30656 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test59 30656 30672 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test59 30672 30688 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test59 30688 30704 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test59 30704 30720 :=
  between_of_check (by decide +kernel)

theorem part59 : Between test59 30208 30720 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
