module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 27648 through 28159

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes54 : Array ℕ := #[
  0x69b4d36924db6e36d241241b8db72451a49251b49b69b4db4db4db6db4db6db6db6db4d26dc4924d24db6db4dc6d2512,
  0x8904934d24238924a44926dc8a24924d24da0d48e36a289b6db6d36e36db71452369b4d24944db4e349a71b6db8db6da,
  0x49849a8d24924d20a201061049a5234d252289c51a4db6da6da4926d34d249269b6936db69b69b4db69b69b4d2492482,
  0x4d04929225246944a272491b4d052451c6941241229209224924935140a28d26134124980228926d26d34944d20a2110]

noncomputable def test54 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes54 (i % 512))

private theorem run0 : Between test54 27648 27664 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test54 27664 27680 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test54 27680 27696 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test54 27696 27712 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test54 27712 27728 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test54 27728 27744 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test54 27744 27760 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test54 27760 27776 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test54 27776 27792 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test54 27792 27808 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test54 27808 27824 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test54 27824 27840 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test54 27840 27856 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test54 27856 27872 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test54 27872 27888 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test54 27888 27904 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test54 27904 27920 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test54 27920 27936 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test54 27936 27952 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test54 27952 27968 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test54 27968 27984 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test54 27984 28000 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test54 28000 28016 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test54 28016 28032 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test54 28032 28048 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test54 28048 28064 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test54 28064 28080 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test54 28080 28096 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test54 28096 28112 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test54 28112 28128 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test54 28128 28144 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test54 28144 28160 :=
  between_of_check (by decide +kernel)

theorem part54 : Between test54 27648 28160 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
