module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 3584 through 4095

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes7 : Array ℕ := #[
  0x2924924924926924d24c00100004814800d36db4db6db6db6db6db6db6db6d809a69b6000136d321b4db4026db6d369b,
  0x69b6db6db6cb6596db6db6db6db6cb2cb6db6db6db6db6db6db6db4db6db6db6db6db6db6da29349228a44a24a692492,
  0x6db6db6194db69b6db6da6096526d124b6db6514db6db6db6db6db6db6db6db6db6db6d965b6db6db6db6db6db6db6db,
  0x6da4da0c369269269b6d36d32934db4c90184d240b2db6db6db6db6db6db6db6db6db6db6db6db6ca6db6db64b6db6db]

noncomputable def test7 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes7 (i % 512))

private theorem run0 : Between test7 3584 3600 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test7 3600 3616 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test7 3616 3632 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test7 3632 3648 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test7 3648 3664 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test7 3664 3680 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test7 3680 3696 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test7 3696 3712 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test7 3712 3728 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test7 3728 3744 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test7 3744 3760 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test7 3760 3776 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test7 3776 3792 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test7 3792 3808 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test7 3808 3824 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test7 3824 3840 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test7 3840 3856 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test7 3856 3872 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test7 3872 3888 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test7 3888 3904 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test7 3904 3920 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test7 3920 3936 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test7 3936 3952 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test7 3952 3968 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test7 3968 3984 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test7 3984 4000 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test7 4000 4016 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test7 4016 4032 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test7 4032 4048 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test7 4048 4064 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test7 4064 4080 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test7 4080 4096 :=
  between_of_check (by decide +kernel)

theorem part7 : Between test7 3584 4096 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
