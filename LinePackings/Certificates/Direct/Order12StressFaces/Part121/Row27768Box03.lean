module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03.box27768_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03.box27768_3_gram22

/-! # Gram checks for row 27768 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_3_gram0 : Tree 12 := .split 7 0x2130321021303210926487a175a1 0 5 (113378073571005) box27768_3_gram1 box27768_3_gram22
private theorem box27768_3_gram0_checked : box27768_3_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_start = true :=
  Tree.checkToFrom_split_eq box27768_3_gram0_run box27768_3_gram0_left_eq box27768_3_gram0_right_eq box27768_3_gram1_checked box27768_3_gram22_checked

def box27768_3 : CoherenceTree 12 := .box box27768_3_gram0

theorem box27768_3_checked : box27768_3.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27768_3_gram0)
    box27768_3_start_eq box27768_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
