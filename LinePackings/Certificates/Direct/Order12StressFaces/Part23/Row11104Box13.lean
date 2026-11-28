module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.box11104_13_gram98

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_13_gram27 : Tree 12 := .split 2 0x32404031 3 6 (48623870448554) box11104_13_gram28 box11104_13_gram37
private theorem box11104_13_gram27_checked : box11104_13_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram27_run box11104_13_gram27_left_eq box11104_13_gram27_right_eq box11104_13_gram28_checked box11104_13_gram37_checked

def box11104_13_gram3 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11104_13_gram4 box11104_13_gram27
private theorem box11104_13_gram3_checked : box11104_13_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram3_run box11104_13_gram3_left_eq box11104_13_gram3_right_eq box11104_13_gram4_checked box11104_13_gram27_checked

def box11104_13_gram51 : Tree 12 := .split 0 0x0 3 6 (90507027141006) box11104_13_gram52 box11104_13_gram75
private theorem box11104_13_gram51_checked : box11104_13_gram51.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram51_run box11104_13_gram51_left_eq box11104_13_gram51_right_eq box11104_13_gram52_checked box11104_13_gram75_checked

def box11104_13_gram50 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11104_13_gram51 box11104_13_gram90
private theorem box11104_13_gram50_checked : box11104_13_gram50.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram50_run box11104_13_gram50_left_eq box11104_13_gram50_right_eq box11104_13_gram51_checked box11104_13_gram90_checked

def box11104_13_gram2 : Tree 12 := .split 1 0x3210 3 6 (69565448794780) box11104_13_gram3 box11104_13_gram50
private theorem box11104_13_gram2_checked : box11104_13_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram2_run box11104_13_gram2_left_eq box11104_13_gram2_right_eq box11104_13_gram3_checked box11104_13_gram50_checked

def box11104_13_gram1 : Tree 12 := .split 0 0x0 3 4 (105097415515507) box11104_13_gram2 box11104_13_gram97
private theorem box11104_13_gram1_checked : box11104_13_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram1_run box11104_13_gram1_left_eq box11104_13_gram1_right_eq box11104_13_gram2_checked box11104_13_gram97_checked

def box11104_13_gram0 : Tree 12 := .split 3 0xa7b95142a042 3 6 (111448605487233) box11104_13_gram1 box11104_13_gram98
private theorem box11104_13_gram0_checked : box11104_13_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_start = true :=
  Tree.checkToFrom_split_eq box11104_13_gram0_run box11104_13_gram0_left_eq box11104_13_gram0_right_eq box11104_13_gram1_checked box11104_13_gram98_checked

def box11104_13 : CoherenceTree 12 := .box box11104_13_gram0

theorem box11104_13_checked : box11104_13.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11104_13_gram0)
    box11104_13_start_eq box11104_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
