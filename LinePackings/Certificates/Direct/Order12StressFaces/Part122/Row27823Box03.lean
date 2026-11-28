module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03.box27823_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03.box27823_3_gram18

/-! # Gram checks for row 27823 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_3_gram0 : Tree 12 := .split 10 0x3210215092b5b195b352b1526152827150219140 3 11 (-101006025933219) box27823_3_gram1 box27823_3_gram18
private theorem box27823_3_gram0_checked : box27823_3_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_start = true :=
  Tree.checkToFrom_split_eq box27823_3_gram0_run box27823_3_gram0_left_eq box27823_3_gram0_right_eq box27823_3_gram1_checked box27823_3_gram18_checked

def box27823_3 : CoherenceTree 12 := .box box27823_3_gram0

theorem box27823_3_checked : box27823_3.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27823_3_gram0)
    box27823_3_start_eq box27823_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
