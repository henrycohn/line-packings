module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 30208 through 30719

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes59 : Array ℕ := #[
  0x41b6db6db6db6db6db6db6d24db6db6da6d38db6da6e36e49138d48d249b71b6db71b6da6d369b4db6dc6db8db8da6db,
  0x5124d049272392492391c9238e06dc6e36248d44d851a4124db6900934db6d36db4db6006928d369a4936dc6db6db4db,
  0x4940124d45249148a44908a491a7241226e48d49237246144924d492249a4924e26e26e48db89369b4e492249c89c524,
  0x9248a49128100d34924a48924048004a44946926a34a24db6c21000000840925128028924a469409349a11349249b8d3]

noncomputable def test59 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes59 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order12
