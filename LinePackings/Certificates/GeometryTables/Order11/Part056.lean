module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 28672 through 29183

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes56 : Array ℕ := #[
  0x4da4934da4924d24d24d94120800924124800004924934d349369a4d24934804934924826930d24924924d26d264a693,
  0x4004904024900920100000000926924d24124800024d049a09249249245248049a48a4d84da4c0482493482481092480,
  0x4814c24824922134cb2da0920d30900106924d24024124004894800800000826880904920d2498000000002492480400,
  0x25349a68b6db0db6db6db09069a69a6da48000000904000008900000048000149200048008000000000000008a409451]

noncomputable def test56 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes56 (i % 512))

private theorem run0 : Between test56 28672 28688 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test56 28688 28704 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test56 28704 28720 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test56 28720 28736 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test56 28736 28752 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test56 28752 28768 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test56 28768 28784 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test56 28784 28800 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test56 28800 28816 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test56 28816 28832 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test56 28832 28848 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test56 28848 28864 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test56 28864 28880 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test56 28880 28896 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test56 28896 28912 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test56 28912 28928 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test56 28928 28944 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test56 28944 28960 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test56 28960 28976 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test56 28976 28992 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test56 28992 29008 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test56 29008 29024 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test56 29024 29040 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test56 29040 29056 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test56 29056 29072 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test56 29072 29088 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test56 29088 29104 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test56 29104 29120 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test56 29120 29136 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test56 29136 29152 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test56 29152 29168 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test56 29168 29184 :=
  between_of_check (by decide +kernel)

theorem part56 : Between test56 28672 29184 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
