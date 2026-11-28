module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.box12133_3_gram198

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_3_gram3 : Tree 12 := .split 1 0x4081 1 10 (63937605559042) box12133_3_gram4 box12133_3_gram23
private theorem box12133_3_gram3_checked : box12133_3_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram3_run box12133_3_gram3_left_eq box12133_3_gram3_right_eq box12133_3_gram4_checked box12133_3_gram23_checked

def box12133_3_gram2 : Tree 12 := .split 0 0x0 4 8 (95205771870564) box12133_3_gram3 box12133_3_gram58
private theorem box12133_3_gram2_checked : box12133_3_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram2_run box12133_3_gram2_left_eq box12133_3_gram2_right_eq box12133_3_gram3_checked box12133_3_gram58_checked

def box12133_3_gram61 : Tree 12 := .split 0 0x0 1 8 (159321850168625) box12133_3_gram62 box12133_3_gram93
private theorem box12133_3_gram61_checked : box12133_3_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram60_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram61_run box12133_3_gram61_left_eq box12133_3_gram61_right_eq box12133_3_gram62_checked box12133_3_gram93_checked

def box12133_3_gram60 : Tree 12 := .split 0 0x0 1 10 (63937605559042) box12133_3_gram61 box12133_3_gram120
private theorem box12133_3_gram60_checked : box12133_3_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram60_run box12133_3_gram60_left_eq box12133_3_gram60_right_eq box12133_3_gram61_checked box12133_3_gram120_checked

def box12133_3_gram59 : Tree 12 := .split 0 0x0 4 8 (95205771870564) box12133_3_gram60 box12133_3_gram159
private theorem box12133_3_gram59_checked : box12133_3_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram59_run box12133_3_gram59_left_eq box12133_3_gram59_right_eq box12133_3_gram60_checked box12133_3_gram159_checked

def box12133_3_gram1 : Tree 12 := .split 0 0x0 1 8 (113378073571005) box12133_3_gram2 box12133_3_gram59
private theorem box12133_3_gram1_checked : box12133_3_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram1_run box12133_3_gram1_left_eq box12133_3_gram1_right_eq box12133_3_gram2_checked box12133_3_gram59_checked

def box12133_3_gram160 : Tree 12 := .split 2 0x91a451a4 1 8 (113378073571005) box12133_3_gram161 box12133_3_gram198
private theorem box12133_3_gram160_checked : box12133_3_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram160_run box12133_3_gram160_left_eq box12133_3_gram160_right_eq box12133_3_gram161_checked box12133_3_gram198_checked

def box12133_3_gram0 : Tree 12 := .split 15 0x6120213032102130321021303210213032102130321084b9b083b1732130 1 10 (111046945961443) box12133_3_gram1 box12133_3_gram160
private theorem box12133_3_gram0_checked : box12133_3_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_start = true :=
  Tree.checkToFrom_split_eq box12133_3_gram0_run box12133_3_gram0_left_eq box12133_3_gram0_right_eq box12133_3_gram1_checked box12133_3_gram160_checked

def box12133_3 : CoherenceTree 12 := .box box12133_3_gram0

theorem box12133_3_checked : box12133_3.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12133_3_gram0)
    box12133_3_start_eq box12133_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
