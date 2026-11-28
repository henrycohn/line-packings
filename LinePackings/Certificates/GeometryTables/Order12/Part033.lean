module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 16896 through 17407

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes33 : Array ℕ := #[
  0x49249a4924920924934da4934da4d26124d36d24d369269b4da71b6db69269b69b71a91a61b8e491389b71b6db6db6d2,
  0x6dc6db4db4dc6a471a69c8e352249c71a6e48e34936da71b4db8d44e36da9236d249269b4d249249349269049249b690,
  0x49a49309049249a49251a49c6d251a6944db6d389390491c92371b6d24136d36c24124dc6e481049249a69c6db4db69c,
  0x71b4e491b69c5226925224a449049a0928a491a92371a6e44e26934924d271c91a69c4e26908db51c91a7124926e3912]

noncomputable def test33 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes33 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order12
