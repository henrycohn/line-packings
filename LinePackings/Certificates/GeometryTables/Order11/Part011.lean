module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 5632 through 6143

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes11 : Array ℕ := #[
  0xc92512922830024580012894db6db69a2936d06db69a4d925b6d36da6db6db69b69a4db49b4db6d34db6d34da69849b,
  0x45a4d249369049269000000000009168909241244929225204209308249369b6da6d269b6d24584c04da6d220048a280,
  0x4000004410924922492492104d24004900120134120920926d26db6db4d369a6d869a01b49128229b4d36db4db480080,
  0x6c26da6c349a6934d36d36d36db4d84126d361b4db4da6db6c24c06930d36c24db61a4db6d209a4c36d3412488490000]

noncomputable def test11 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes11 (i % 512))

private theorem run0 : Between test11 5632 5648 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test11 5648 5664 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test11 5664 5680 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test11 5680 5696 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test11 5696 5712 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test11 5712 5728 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test11 5728 5744 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test11 5744 5760 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test11 5760 5776 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test11 5776 5792 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test11 5792 5808 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test11 5808 5824 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test11 5824 5840 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test11 5840 5856 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test11 5856 5872 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test11 5872 5888 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test11 5888 5904 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test11 5904 5920 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test11 5920 5936 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test11 5936 5952 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test11 5952 5968 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test11 5968 5984 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test11 5984 6000 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test11 6000 6016 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test11 6016 6032 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test11 6032 6048 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test11 6048 6064 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test11 6064 6080 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test11 6080 6096 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test11 6096 6112 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test11 6112 6128 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test11 6128 6144 :=
  between_of_check (by decide +kernel)

theorem part11 : Between test11 5632 6144 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
