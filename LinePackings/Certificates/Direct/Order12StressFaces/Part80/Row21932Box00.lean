module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00.box21932_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00.box21932_0_gram16

/-! # Gram checks for row 21932 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_0_gram0 : Tree 12 := .split 9 0x21303210a064215373518531946021303210 2 4 (-104341112736005) box21932_0_gram1 box21932_0_gram16
private theorem box21932_0_gram0_checked : box21932_0_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_start = true :=
  Tree.checkToFrom_split_eq box21932_0_gram0_run box21932_0_gram0_left_eq box21932_0_gram0_right_eq box21932_0_gram1_checked box21932_0_gram16_checked

def box21932_0 : CoherenceTree 12 := .box box21932_0_gram0

theorem box21932_0_checked : box21932_0.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box21932_0_gram0)
    box21932_0_start_eq box21932_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
