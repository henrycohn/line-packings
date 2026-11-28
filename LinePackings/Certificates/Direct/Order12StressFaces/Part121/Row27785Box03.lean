module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box03.box27785_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box03.box27785_3_gram12

/-! # Gram checks for row 27785 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_3_gram0 : Tree 12 := .split 12 0x3210213032102130321021303210b27676b2b27676818271 4 8 (-106574805954711) box27785_3_gram1 box27785_3_gram12
private theorem box27785_3_gram0_checked : box27785_3_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_start = true :=
  Tree.checkToFrom_split_eq box27785_3_gram0_run box27785_3_gram0_left_eq box27785_3_gram0_right_eq box27785_3_gram1_checked box27785_3_gram12_checked

def box27785_3 : CoherenceTree 12 := .box box27785_3_gram0

theorem box27785_3_checked : box27785_3.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27785_3_gram0)
    box27785_3_start_eq box27785_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
