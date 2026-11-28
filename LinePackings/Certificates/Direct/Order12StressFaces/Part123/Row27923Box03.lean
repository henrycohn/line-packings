module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.box27923_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.box27923_3_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.box27923_3_gram24

/-! # Gram checks for row 27923 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_3_gram4 : Tree 12 := .split 0 0x0 3 7 (113378073571005) box27923_3_gram5 box27923_3_gram24
private theorem box27923_3_gram4_checked : box27923_3_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram4_run box27923_3_gram4_left_eq box27923_3_gram4_right_eq box27923_3_gram5_checked box27923_3_gram24_checked

def box27923_3_gram0 : Tree 12 := .split 3 0x3210b0522150 1 7 (-111046945961444) box27923_3_gram1 box27923_3_gram4
private theorem box27923_3_gram0_checked : box27923_3_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_start = true :=
  Tree.checkToFrom_split_eq box27923_3_gram0_run box27923_3_gram0_left_eq box27923_3_gram0_right_eq box27923_3_gram1_checked box27923_3_gram4_checked

def box27923_3 : CoherenceTree 12 := .box box27923_3_gram0

theorem box27923_3_checked : box27923_3.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27923_3_gram0)
    box27923_3_start_eq box27923_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
