module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01.box27768_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01.box27768_1_gram16

/-! # Gram checks for row 27768 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_1_gram0 : Tree 12 := .split 12 0x21303210213032102130321021303210926487a175a18230 0 5 (112005162850217) box27768_1_gram1 box27768_1_gram16
private theorem box27768_1_gram0_checked : box27768_1_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_start = true :=
  Tree.checkToFrom_split_eq box27768_1_gram0_run box27768_1_gram0_left_eq box27768_1_gram0_right_eq box27768_1_gram1_checked box27768_1_gram16_checked

def box27768_1 : CoherenceTree 12 := .box box27768_1_gram0

theorem box27768_1_checked : box27768_1.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27768_1_gram0)
    box27768_1_start_eq box27768_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
