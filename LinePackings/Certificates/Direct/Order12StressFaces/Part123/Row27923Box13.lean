module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13.box27923_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13.box27923_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13.box27923_13_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13.box27923_13_gram28

/-! # Gram checks for row 27923 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_13_gram3 : Tree 12 := .split 0 0x0 3 7 (75494195479525) box27923_13_gram4 box27923_13_gram7
private theorem box27923_13_gram3_checked : box27923_13_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27923_13_gram3_run box27923_13_gram3_left_eq box27923_13_gram3_right_eq box27923_13_gram4_checked box27923_13_gram7_checked

def box27923_13_gram1 : Tree 12 := .split 0 0x0 1 7 (-112844349538488) box27923_13_gram2 box27923_13_gram3
private theorem box27923_13_gram1_checked : box27923_13_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_13_gram1_run box27923_13_gram1_left_eq box27923_13_gram1_right_eq box27923_13_gram2_checked box27923_13_gram3_checked

def box27923_13_gram0 : Tree 12 := .split 3 0x7190b1527052 3 7 (119304628816982) box27923_13_gram1 box27923_13_gram28
private theorem box27923_13_gram0_checked : box27923_13_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_13_start = true :=
  Tree.checkToFrom_split_eq box27923_13_gram0_run box27923_13_gram0_left_eq box27923_13_gram0_right_eq box27923_13_gram1_checked box27923_13_gram28_checked

def box27923_13 : CoherenceTree 12 := .box box27923_13_gram0

theorem box27923_13_checked : box27923_13.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27923_13_gram0)
    box27923_13_start_eq box27923_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
