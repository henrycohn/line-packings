module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.box27923_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.box27923_1_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.box27923_1_gram24

/-! # Gram checks for row 27923 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_1_gram4 : Tree 12 := .split 0 0x0 3 7 (112005162850217) box27923_1_gram5 box27923_1_gram24
private theorem box27923_1_gram4_checked : box27923_1_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram4_run box27923_1_gram4_left_eq box27923_1_gram4_right_eq box27923_1_gram5_checked box27923_1_gram24_checked

def box27923_1_gram0 : Tree 12 := .split 4 0x3210b05250212150 1 7 (-109603744591010) box27923_1_gram1 box27923_1_gram4
private theorem box27923_1_gram0_checked : box27923_1_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_start = true :=
  Tree.checkToFrom_split_eq box27923_1_gram0_run box27923_1_gram0_left_eq box27923_1_gram0_right_eq box27923_1_gram1_checked box27923_1_gram4_checked

def box27923_1 : CoherenceTree 12 := .box box27923_1_gram0

theorem box27923_1_checked : box27923_1.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27923_1_gram0)
    box27923_1_start_eq box27923_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
