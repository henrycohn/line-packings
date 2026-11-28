module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01.box21932_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01.box21932_1_gram16

/-! # Gram checks for row 21932 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_1_gram0 : Tree 12 := .split 4 0xa064735185319460 2 4 (-104710471496493) box21932_1_gram1 box21932_1_gram16
private theorem box21932_1_gram0_checked : box21932_1_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_start = true :=
  Tree.checkToFrom_split_eq box21932_1_gram0_run box21932_1_gram0_left_eq box21932_1_gram0_right_eq box21932_1_gram1_checked box21932_1_gram16_checked

def box21932_1 : CoherenceTree 12 := .box box21932_1_gram0

theorem box21932_1_checked : box21932_1.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box21932_1_gram0)
    box21932_1_start_eq box21932_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
