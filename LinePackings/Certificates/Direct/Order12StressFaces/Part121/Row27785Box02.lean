module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box02.box27785_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box02.box27785_2_gram12

/-! # Gram checks for row 27785 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_2_gram0 : Tree 12 := .split 8 0x3210b27676b221303210b27682714390 4 8 (-106293478132321) box27785_2_gram1 box27785_2_gram12
private theorem box27785_2_gram0_checked : box27785_2_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_start = true :=
  Tree.checkToFrom_split_eq box27785_2_gram0_run box27785_2_gram0_left_eq box27785_2_gram0_right_eq box27785_2_gram1_checked box27785_2_gram12_checked

def box27785_2 : CoherenceTree 12 := .box box27785_2_gram0

theorem box27785_2_checked : box27785_2.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27785_2_gram0)
    box27785_2_start_eq box27785_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
