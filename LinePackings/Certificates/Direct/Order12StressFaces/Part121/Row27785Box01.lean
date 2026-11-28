module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box01.box27785_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box01.box27785_1_gram10

/-! # Gram checks for row 27785 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_1_gram0 : Tree 12 := .split 9 0x321021303210b27676b22130b27682714390 4 8 (-106008331442225) box27785_1_gram1 box27785_1_gram10
private theorem box27785_1_gram0_checked : box27785_1_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_start = true :=
  Tree.checkToFrom_split_eq box27785_1_gram0_run box27785_1_gram0_left_eq box27785_1_gram0_right_eq box27785_1_gram1_checked box27785_1_gram10_checked

def box27785_1 : CoherenceTree 12 := .box box27785_1_gram0

theorem box27785_1_checked : box27785_1.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27785_1_gram0)
    box27785_1_start_eq box27785_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
