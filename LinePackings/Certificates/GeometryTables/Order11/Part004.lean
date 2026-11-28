module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 2048 through 2559

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes4 : Array ℕ := #[
  0x60209308008201000261341b60301a6126db6db6026936cb49b4db60001349b49201b0c02d22126db4c04db64200124a,
  0x6db6896d369249249369a2db6d909b6db6db6db6db2d24db6da69800000201260300069009369b09a09b6db6db6db0db,
  0x4924db60a4912926d849b41b69209249a4d24d869b4cb6d200265249248029b0db6c04db6c36d34db69b69b6db6db69b,
  0x41204a4524926902804012924da6d80880002524920924122524900d24912924924924ca2db6902900db6d94922936db]

noncomputable def test4 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes4 (i % 512))

private theorem run0 : Between test4 2048 2064 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test4 2064 2080 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test4 2080 2096 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test4 2096 2112 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test4 2112 2128 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test4 2128 2144 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test4 2144 2160 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test4 2160 2176 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test4 2176 2192 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test4 2192 2208 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test4 2208 2224 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test4 2224 2240 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test4 2240 2256 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test4 2256 2272 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test4 2272 2288 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test4 2288 2304 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test4 2304 2320 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test4 2320 2336 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test4 2336 2352 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test4 2352 2368 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test4 2368 2384 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test4 2384 2400 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test4 2400 2416 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test4 2416 2432 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test4 2432 2448 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test4 2448 2464 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test4 2464 2480 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test4 2480 2496 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test4 2496 2512 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test4 2512 2528 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test4 2528 2544 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test4 2544 2560 :=
  between_of_check (by decide +kernel)

theorem part4 : Between test4 2048 2560 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
