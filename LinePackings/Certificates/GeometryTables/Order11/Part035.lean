module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 17920 through 18431

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes35 : Array ℕ := #[
  0x6d349a4d34d24934db4d24da6824d34c949049249309349a4926da69269a69b6d349b6016400012492c80994da4d26d3,
  0x49345309249049300049a25a49a2404926924924db6d34db6db4d369364a4d26926d069a6934926db69365369249a4c0,
  0x4924926db6c06d269b69249249300049801a4d26da40269a6820826c04c00820934d309060061a08b09029a4936c24d2,
  0x6d36db6d269349b6936db6db4db6da6d14d249249a4994cb4d369a6da4924904984924da0d34c24d26d34d36da4da4d2]

noncomputable def test35 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes35 (i % 512))

private theorem run0 : Between test35 17920 17936 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test35 17936 17952 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test35 17952 17968 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test35 17968 17984 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test35 17984 18000 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test35 18000 18016 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test35 18016 18032 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test35 18032 18048 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test35 18048 18064 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test35 18064 18080 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test35 18080 18096 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test35 18096 18112 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test35 18112 18128 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test35 18128 18144 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test35 18144 18160 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test35 18160 18176 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test35 18176 18192 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test35 18192 18208 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test35 18208 18224 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test35 18224 18240 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test35 18240 18256 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test35 18256 18272 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test35 18272 18288 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test35 18288 18304 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test35 18304 18320 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test35 18320 18336 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test35 18336 18352 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test35 18352 18368 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test35 18368 18384 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test35 18384 18400 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test35 18400 18416 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test35 18416 18432 :=
  between_of_check (by decide +kernel)

theorem part35 : Between test35 17920 18432 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
