module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 9216 through 9727

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes18 : Array ℕ := #[
  0x6824db0836d16db6c04d868049009a01260264124b2db69b49369a49240001069b6d36824d36924d34db6c34db691292,
  0x925049a49261041265a4490536924990492492936924d24104922090490492494d36820c201249269b4926d361b412,
  0x6db4db6db6db6db6db69269b69b6db6db6db6da4db680402492498088012490010080041201090002492400002002012,
  0x6db6924926db6d86db6d209209365a24a4db6db6db68a48b4d86024db69b6d34da6db4d36d36db6db6900ca0db6da61b]

noncomputable def test18 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes18 (i % 512))

private theorem run0 : Between test18 9216 9232 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test18 9232 9248 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test18 9248 9264 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test18 9264 9280 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test18 9280 9296 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test18 9296 9312 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test18 9312 9328 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test18 9328 9344 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test18 9344 9360 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test18 9360 9376 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test18 9376 9392 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test18 9392 9408 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test18 9408 9424 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test18 9424 9440 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test18 9440 9456 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test18 9456 9472 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test18 9472 9488 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test18 9488 9504 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test18 9504 9520 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test18 9520 9536 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test18 9536 9552 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test18 9552 9568 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test18 9568 9584 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test18 9584 9600 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test18 9600 9616 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test18 9616 9632 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test18 9632 9648 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test18 9648 9664 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test18 9664 9680 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test18 9680 9696 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test18 9696 9712 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test18 9712 9728 :=
  between_of_check (by decide +kernel)

theorem part18 : Between test18 9216 9728 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
