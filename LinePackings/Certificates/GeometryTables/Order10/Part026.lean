module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 13312 through 13472

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes26 : Array ℕ := #[
  0x60001b0000000000c30186200d800000000369b0006036c00180006d88e0803000000000080018000018000100020000,
  0x3000000000000000003018010]

noncomputable def test26 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes26 (i % 512))

private theorem run0 : Between test26 13312 13328 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test26 13328 13344 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test26 13344 13360 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test26 13360 13376 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test26 13376 13392 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test26 13392 13408 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test26 13408 13424 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test26 13424 13440 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test26 13440 13456 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test26 13456 13472 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test26 13472 13473 :=
  between_of_check (by decide +kernel)

theorem part26 : Between test26 13312 13473 :=
  (Between.join (Between.join (Between.join run0 run1) (Between.join run2 (Between.join run3 run4))) (Between.join (Between.join run5 (Between.join run6 run7)) (Between.join run8 (Between.join run9 run10))))

end LinePackings.Certificates.GeometryTables.Order10
