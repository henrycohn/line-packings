module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00.box27768_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00.box27768_0_gram16

/-! # Gram checks for row 27768 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_0_gram0 : Tree 12 := .split 4 0x21303210926487a1 0 5 (111320701832466) box27768_0_gram1 box27768_0_gram16
private theorem box27768_0_gram0_checked : box27768_0_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_start = true :=
  Tree.checkToFrom_split_eq box27768_0_gram0_run box27768_0_gram0_left_eq box27768_0_gram0_right_eq box27768_0_gram1_checked box27768_0_gram16_checked

def box27768_0 : CoherenceTree 12 := .box box27768_0_gram0

theorem box27768_0_checked : box27768_0.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27768_0_gram0)
    box27768_0_start_eq box27768_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
