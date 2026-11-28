module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03.box21891_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03.box21891_3_gram12

/-! # Gram checks for row 21891 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_3_gram0 : Tree 12 := .split 2 0x95a68531 2 4 (-105450328719813) box21891_3_gram1 box21891_3_gram12
private theorem box21891_3_gram0_checked : box21891_3_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_start = true :=
  Tree.checkToFrom_split_eq box21891_3_gram0_run box21891_3_gram0_left_eq box21891_3_gram0_right_eq box21891_3_gram1_checked box21891_3_gram12_checked

def box21891_3 : CoherenceTree 12 := .box box21891_3_gram0

theorem box21891_3_checked : box21891_3.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21891_3_gram0)
    box21891_3_start_eq box21891_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
