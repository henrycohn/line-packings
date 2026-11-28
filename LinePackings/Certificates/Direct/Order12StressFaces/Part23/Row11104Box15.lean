module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.box11104_15_gram124

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_15_gram4 : Tree 12 := .split 0 0x0 3 6 (50125081912642) box11104_15_gram5 box11104_15_gram18
private theorem box11104_15_gram4_checked : box11104_15_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram4_run box11104_15_gram4_left_eq box11104_15_gram4_right_eq box11104_15_gram5_checked box11104_15_gram18_checked

def box11104_15_gram35 : Tree 12 := .split 2 0x32404031 3 6 (50125081912642) box11104_15_gram36 box11104_15_gram49
private theorem box11104_15_gram35_checked : box11104_15_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram35_run box11104_15_gram35_left_eq box11104_15_gram35_right_eq box11104_15_gram36_checked box11104_15_gram49_checked

def box11104_15_gram3 : Tree 12 := .split 0 0x0 3 4 (67955154502452) box11104_15_gram4 box11104_15_gram35
private theorem box11104_15_gram3_checked : box11104_15_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram3_run box11104_15_gram3_left_eq box11104_15_gram3_right_eq box11104_15_gram4_checked box11104_15_gram35_checked

def box11104_15_gram64 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11104_15_gram65 box11104_15_gram88
private theorem box11104_15_gram64_checked : box11104_15_gram64.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram64_run box11104_15_gram64_left_eq box11104_15_gram64_right_eq box11104_15_gram65_checked box11104_15_gram88_checked

def box11104_15_gram63 : Tree 12 := .split 0 0x0 3 6 (90622501830722) box11104_15_gram64 box11104_15_gram95
private theorem box11104_15_gram63_checked : box11104_15_gram63.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram63_run box11104_15_gram63_left_eq box11104_15_gram63_right_eq box11104_15_gram64_checked box11104_15_gram95_checked

def box11104_15_gram62 : Tree 12 := .split 1 0xb386 3 4 (67955154502452) box11104_15_gram63 box11104_15_gram116
private theorem box11104_15_gram62_checked : box11104_15_gram62.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram62_run box11104_15_gram62_left_eq box11104_15_gram62_right_eq box11104_15_gram63_checked box11104_15_gram116_checked

def box11104_15_gram2 : Tree 12 := .split 1 0x3210 3 6 (70373791871682) box11104_15_gram3 box11104_15_gram62
private theorem box11104_15_gram2_checked : box11104_15_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram2_run box11104_15_gram2_left_eq box11104_15_gram2_right_eq box11104_15_gram3_checked box11104_15_gram62_checked

def box11104_15_gram1 : Tree 12 := .split 0 0x0 3 4 (106033937051302) box11104_15_gram2 box11104_15_gram123
private theorem box11104_15_gram1_checked : box11104_15_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram1_run box11104_15_gram1_left_eq box11104_15_gram1_right_eq box11104_15_gram2_checked box11104_15_gram123_checked

def box11104_15_gram0 : Tree 12 := .split 4 0xa7b95142a0427261 3 6 (110871211789763) box11104_15_gram1 box11104_15_gram124
private theorem box11104_15_gram0_checked : box11104_15_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_start = true :=
  Tree.checkToFrom_split_eq box11104_15_gram0_run box11104_15_gram0_left_eq box11104_15_gram0_right_eq box11104_15_gram1_checked box11104_15_gram124_checked

def box11104_15 : CoherenceTree 12 := .box box11104_15_gram0

theorem box11104_15_checked : box11104_15.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11104_15_gram0)
    box11104_15_start_eq box11104_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
