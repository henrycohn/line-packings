module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 15360 through 15871

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes30 : Array ℕ := #[
  0x69b6e38d449491a71b6e46e391b69b6e392491249a91a69269b4db6a471a6e36d36db6c269b71309b6e36db6db8db6db,
  0x71489b6dc4db8da6db6db6db8db6db71c69c91b71b6dc49489371b6e37139226d351b6dc6e391371a69269289b4924db,
  0x6934da69b6da8d369b6db01b71b71b6e36e36db6db69b6db9186db0db6c36dc6db6e36e36db69b71b6d36dc52369c8dc,
  0x7236db4db6db8db6db6db6db6db69269a6e449a6d26d36db6d47236c009c89a4e28a291b4db8d36db8924e252449471b]

noncomputable def test30 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes30 (i % 512))

private theorem run0 : Between test30 15360 15376 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test30 15376 15392 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test30 15392 15408 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test30 15408 15424 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test30 15424 15440 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test30 15440 15456 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test30 15456 15472 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test30 15472 15488 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test30 15488 15504 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test30 15504 15520 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test30 15520 15536 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test30 15536 15552 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test30 15552 15568 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test30 15568 15584 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test30 15584 15600 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test30 15600 15616 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test30 15616 15632 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test30 15632 15648 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test30 15648 15664 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test30 15664 15680 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test30 15680 15696 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test30 15696 15712 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test30 15712 15728 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test30 15728 15744 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test30 15744 15760 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test30 15760 15776 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test30 15776 15792 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test30 15792 15808 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test30 15808 15824 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test30 15824 15840 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test30 15840 15856 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test30 15856 15872 :=
  between_of_check (by decide +kernel)

theorem part30 : Between test30 15360 15872 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
