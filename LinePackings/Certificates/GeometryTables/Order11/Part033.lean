module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 16896 through 17407

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes33 : Array ℕ := #[
  0x6db6db69b6d369b4db4db6db41a4db6db6c34d36db61b68269b0db69b6d349820a4926da4db49b6db6cb4d80d36db6d3,
  0x6db6db6d36db49b6db6d20024c34db69a4d36db6db6db01b6d26db4da6db69b6db6db6db69b6db6db6db6db69b6db6db,
  0x6db6db6db6db6db6db6db6db6db6db64a4c96db0db6d36db6db6da6d365a49b6536894d80826db6d24926db49a6db6d3,
  0x6db6db6db6db6db6da6cb6cb61b6db6db6db69b6d96db6936c96db4db6d96db6db6db6db6db6db6da6db6d96db6cb6db]

noncomputable def test33 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes33 (i % 512))

private theorem run0 : Between test33 16896 16912 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test33 16912 16928 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test33 16928 16944 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test33 16944 16960 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test33 16960 16976 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test33 16976 16992 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test33 16992 17008 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test33 17008 17024 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test33 17024 17040 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test33 17040 17056 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test33 17056 17072 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test33 17072 17088 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test33 17088 17104 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test33 17104 17120 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test33 17120 17136 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test33 17136 17152 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test33 17152 17168 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test33 17168 17184 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test33 17184 17200 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test33 17200 17216 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test33 17216 17232 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test33 17232 17248 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test33 17248 17264 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test33 17264 17280 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test33 17280 17296 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test33 17296 17312 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test33 17312 17328 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test33 17328 17344 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test33 17344 17360 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test33 17360 17376 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test33 17376 17392 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test33 17392 17408 :=
  between_of_check (by decide +kernel)

theorem part33 : Between test33 16896 17408 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
