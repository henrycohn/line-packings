module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box05.box21891_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box05.box21891_5_gram10

/-! # Gram checks for row 21891 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_5_gram0 : Tree 12 := .split 1 0x8531 2 4 (-106031161999617) box21891_5_gram1 box21891_5_gram10
private theorem box21891_5_gram0_checked : box21891_5_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_start = true :=
  Tree.checkToFrom_split_eq box21891_5_gram0_run box21891_5_gram0_left_eq box21891_5_gram0_right_eq box21891_5_gram1_checked box21891_5_gram10_checked

def box21891_5 : CoherenceTree 12 := .box box21891_5_gram0

theorem box21891_5_checked : box21891_5.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21891_5_gram0)
    box21891_5_start_eq box21891_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
