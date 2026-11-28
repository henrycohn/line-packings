module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 10240 through 10751

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes20 : Array ℕ := #[
  0x69a0d361b68128249b6136d82db6116db6db65b01b2da0136982da6db6db6db6db6db6d36db6d06db6db6db6cb6cb6db,
  0x6d36986db6da6d92db0db6db6db4d94d34936db4d369b49269a6db6db6da6da4db4db6006c061b69a4034db6db641413,
  0x49a6db6db6db6c000041361b6c30832492db4836db25b25924b69a4c90cb64b2d96db6134092402cb0490db6da64b64a,
  0x6d849a4d30d30996da41b4da6db6c04da6934db6db6db4db6db6934db09a69b69b6c369b4db69b6db6db6db4db6db6d3]

noncomputable def test20 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes20 (i % 512))

private theorem run0 : Between test20 10240 10256 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test20 10256 10272 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test20 10272 10288 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test20 10288 10304 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test20 10304 10320 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test20 10320 10336 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test20 10336 10352 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test20 10352 10368 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test20 10368 10384 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test20 10384 10400 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test20 10400 10416 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test20 10416 10432 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test20 10432 10448 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test20 10448 10464 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test20 10464 10480 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test20 10480 10496 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test20 10496 10512 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test20 10512 10528 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test20 10528 10544 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test20 10544 10560 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test20 10560 10576 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test20 10576 10592 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test20 10592 10608 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test20 10608 10624 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test20 10624 10640 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test20 10640 10656 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test20 10656 10672 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test20 10672 10688 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test20 10688 10704 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test20 10704 10720 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test20 10720 10736 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test20 10736 10752 :=
  between_of_check (by decide +kernel)

theorem part20 : Between test20 10240 10752 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
