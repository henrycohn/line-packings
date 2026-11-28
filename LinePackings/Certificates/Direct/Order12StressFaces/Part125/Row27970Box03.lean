module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.box27970_3_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.box27970_3_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.box27970_3_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.box27970_3_gram64

/-! # Gram checks for row 27970 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_3_gram2 : Tree 12 := .split 0 0x0 1 11 (63937605559042) box27970_3_gram3 box27970_3_gram28
private theorem box27970_3_gram2_checked : box27970_3_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram2_run box27970_3_gram2_left_eq box27970_3_gram2_right_eq box27970_3_gram3_checked box27970_3_gram28_checked

def box27970_3_gram1 : Tree 12 := .split 0 0x0 3 11 (-111046945961444) box27970_3_gram2 box27970_3_gram37
private theorem box27970_3_gram1_checked : box27970_3_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram1_run box27970_3_gram1_left_eq box27970_3_gram1_right_eq box27970_3_gram2_checked box27970_3_gram37_checked

def box27970_3_gram0 : Tree 12 := .split 9 0x321021303210a09321303210a39521303210 1 11 (111046945961443) box27970_3_gram1 box27970_3_gram64
private theorem box27970_3_gram0_checked : box27970_3_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_start = true :=
  Tree.checkToFrom_split_eq box27970_3_gram0_run box27970_3_gram0_left_eq box27970_3_gram0_right_eq box27970_3_gram1_checked box27970_3_gram64_checked

def box27970_3 : CoherenceTree 12 := .box box27970_3_gram0

theorem box27970_3_checked : box27970_3.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27970_3_gram0)
    box27970_3_start_eq box27970_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
