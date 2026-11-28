module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 13312 through 13823

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes26 : Array ℕ := #[
  0x6d800000009040309800048b44069a6d34926814db48309a6db01269269800009b4da6924924924924d32400c9251289,
  0x2db6db6da6136da61b6db0db01201b41b49369b69b6836db6db4db0db6db6db6db0936db6da69b6900136d36c82db6cb,
  0x6db6db6db6db6d86db6d86da6d36db6db4db6db6db6db6db6db6db6db6db6db6db4db6db6cb6db6db6db6c30db6db6db,
  0x6d00900004d34db4c249309b0136d24db69b6d24db6db6db6da6d36db6c04c26034d36db69349b69a6db4020134d20db]

noncomputable def test26 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes26 (i % 512))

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

private theorem run10 : Between test26 13472 13488 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test26 13488 13504 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test26 13504 13520 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test26 13520 13536 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test26 13536 13552 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test26 13552 13568 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test26 13568 13584 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test26 13584 13600 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test26 13600 13616 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test26 13616 13632 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test26 13632 13648 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test26 13648 13664 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test26 13664 13680 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test26 13680 13696 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test26 13696 13712 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test26 13712 13728 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test26 13728 13744 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test26 13744 13760 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test26 13760 13776 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test26 13776 13792 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test26 13792 13808 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test26 13808 13824 :=
  between_of_check (by decide +kernel)

theorem part26 : Between test26 13312 13824 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
