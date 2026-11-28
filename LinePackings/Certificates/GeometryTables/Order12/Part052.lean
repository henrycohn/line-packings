module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 26624 through 27135

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes52 : Array ℕ := #[
  0x6db8e26dc6da4924d46db69b71b69b69b6d369369a49b49249a6a389471b6db49a6924924934d24924d36db6e471b723,
  0x4dc6d24d349b4930db6d26da4db4dc6da4db6db69b6d36dc6db6926da6c24938a369289b7145204db6d26db6d36d249c,
  0x4da49b6d24934d36d289371a4da69b8d87138924924936926a34e389369349369249b6da6d24920d26924d369249a512,
  0x6db6da4db6db6db8da6dc4da49c6d24da69b6d351b6db4d369b6926db5226944da8904d24db6db6db6da6db6db6db6c0]

noncomputable def test52 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes52 (i % 512))

private theorem run0 : Between test52 26624 26640 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test52 26640 26656 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test52 26656 26672 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test52 26672 26688 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test52 26688 26704 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test52 26704 26720 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test52 26720 26736 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test52 26736 26752 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test52 26752 26768 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test52 26768 26784 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test52 26784 26800 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test52 26800 26816 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test52 26816 26832 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test52 26832 26848 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test52 26848 26864 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test52 26864 26880 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test52 26880 26896 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test52 26896 26912 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test52 26912 26928 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test52 26928 26944 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test52 26944 26960 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test52 26960 26976 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test52 26976 26992 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test52 26992 27008 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test52 27008 27024 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test52 27024 27040 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test52 27040 27056 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test52 27056 27072 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test52 27072 27088 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test52 27088 27104 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test52 27104 27120 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test52 27120 27136 :=
  between_of_check (by decide +kernel)

theorem part52 : Between test52 26624 27136 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
