module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04.box21891_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04.box21891_4_gram12

/-! # Gram checks for row 21891 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_4_gram0 : Tree 12 := .split 4 0x95a6735185319460 2 4 (-105795742280142) box21891_4_gram1 box21891_4_gram12
private theorem box21891_4_gram0_checked : box21891_4_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_start = true :=
  Tree.checkToFrom_split_eq box21891_4_gram0_run box21891_4_gram0_left_eq box21891_4_gram0_right_eq box21891_4_gram1_checked box21891_4_gram12_checked

def box21891_4 : CoherenceTree 12 := .box box21891_4_gram0

theorem box21891_4_checked : box21891_4.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21891_4_gram0)
    box21891_4_start_eq box21891_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
