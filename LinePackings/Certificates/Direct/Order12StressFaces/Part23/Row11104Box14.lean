module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.box11104_14_gram114

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_14_gram33 : Tree 12 := .split 2 0x32404031 3 6 (49374472385236) box11104_14_gram34 box11104_14_gram45
private theorem box11104_14_gram33_checked : box11104_14_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram33_run box11104_14_gram33_left_eq box11104_14_gram33_right_eq box11104_14_gram34_checked box11104_14_gram45_checked

def box11104_14_gram3 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11104_14_gram4 box11104_14_gram33
private theorem box11104_14_gram3_checked : box11104_14_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram3_run box11104_14_gram3_left_eq box11104_14_gram3_right_eq box11104_14_gram4_checked box11104_14_gram33_checked

def box11104_14_gram60 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11104_14_gram61 box11104_14_gram80
private theorem box11104_14_gram60_checked : box11104_14_gram60.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram60_run box11104_14_gram60_left_eq box11104_14_gram60_right_eq box11104_14_gram61_checked box11104_14_gram80_checked

def box11104_14_gram59 : Tree 12 := .split 0 0x0 3 6 (90566692638290) box11104_14_gram60 box11104_14_gram87
private theorem box11104_14_gram59_checked : box11104_14_gram59.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram59_run box11104_14_gram59_left_eq box11104_14_gram59_right_eq box11104_14_gram60_checked box11104_14_gram87_checked

def box11104_14_gram58 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11104_14_gram59 box11104_14_gram106
private theorem box11104_14_gram58_checked : box11104_14_gram58.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram58_run box11104_14_gram58_left_eq box11104_14_gram58_right_eq box11104_14_gram59_checked box11104_14_gram106_checked

def box11104_14_gram2 : Tree 12 := .split 1 0x3210 3 6 (69970582511763) box11104_14_gram3 box11104_14_gram58
private theorem box11104_14_gram2_checked : box11104_14_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram2_run box11104_14_gram2_left_eq box11104_14_gram2_right_eq box11104_14_gram3_checked box11104_14_gram58_checked

def box11104_14_gram1 : Tree 12 := .split 0 0x0 3 4 (105567968823889) box11104_14_gram2 box11104_14_gram113
private theorem box11104_14_gram1_checked : box11104_14_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram1_run box11104_14_gram1_left_eq box11104_14_gram1_right_eq box11104_14_gram2_checked box11104_14_gram113_checked

def box11104_14_gram0 : Tree 12 := .split 4 0xa7b9b5a95142a042 3 6 (111162802764817) box11104_14_gram1 box11104_14_gram114
private theorem box11104_14_gram0_checked : box11104_14_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_start = true :=
  Tree.checkToFrom_split_eq box11104_14_gram0_run box11104_14_gram0_left_eq box11104_14_gram0_right_eq box11104_14_gram1_checked box11104_14_gram114_checked

def box11104_14 : CoherenceTree 12 := .box box11104_14_gram0

theorem box11104_14_checked : box11104_14.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11104_14_gram0)
    box11104_14_start_eq box11104_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
