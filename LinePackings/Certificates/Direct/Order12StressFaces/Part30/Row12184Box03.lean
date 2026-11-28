module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.box12184_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.box12184_3_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.box12184_3_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.box12184_3_gram36

/-! # Gram checks for row 12184 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_3_gram22 : Tree 12 := .split 0 0x0 0 5 (158156286363844) box12184_3_gram23 box12184_3_gram36
private theorem box12184_3_gram22_checked : box12184_3_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram22_run box12184_3_gram22_left_eq box12184_3_gram22_right_eq box12184_3_gram23_checked box12184_3_gram36_checked

def box12184_3_gram8 : Tree 12 := .split 3 0xa05260525120 0 7 (113378073571005) box12184_3_gram9 box12184_3_gram22
private theorem box12184_3_gram8_checked : box12184_3_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram8_run box12184_3_gram8_left_eq box12184_3_gram8_right_eq box12184_3_gram9_checked box12184_3_gram22_checked

def box12184_3_gram0 : Tree 12 := .split 10 0x3210a2b5b26565b221303210213086b953a782b6 0 5 (111046945961443) box12184_3_gram1 box12184_3_gram8
private theorem box12184_3_gram0_checked : box12184_3_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_start = true :=
  Tree.checkToFrom_split_eq box12184_3_gram0_run box12184_3_gram0_left_eq box12184_3_gram0_right_eq box12184_3_gram1_checked box12184_3_gram8_checked

def box12184_3 : CoherenceTree 12 := .box box12184_3_gram0

theorem box12184_3_checked : box12184_3.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12184_3_gram0)
    box12184_3_start_eq box12184_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
