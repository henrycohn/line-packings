module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.box23072_12_gram86

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23072_12_gram37 : Tree 12 := .split 2 0x73855310 1 11 (104065979444148) box23072_12_gram38 box23072_12_gram49
private theorem box23072_12_gram37_checked : box23072_12_gram37.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram37_run box23072_12_gram37_left_eq box23072_12_gram37_right_eq box23072_12_gram38_checked box23072_12_gram49_checked

def box23072_12_gram27 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box23072_12_gram28 box23072_12_gram37
private theorem box23072_12_gram27_checked : box23072_12_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram27_run box23072_12_gram27_left_eq box23072_12_gram27_right_eq box23072_12_gram28_checked box23072_12_gram37_checked

def box23072_12_gram15 : Tree 12 := .split 0 0x0 1 11 (92997719735621) box23072_12_gram16 box23072_12_gram27
private theorem box23072_12_gram15_checked : box23072_12_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram15_run box23072_12_gram15_left_eq box23072_12_gram15_right_eq box23072_12_gram16_checked box23072_12_gram27_checked

def box23072_12_gram13 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box23072_12_gram14 box23072_12_gram15
private theorem box23072_12_gram13_checked : box23072_12_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram13_run box23072_12_gram13_left_eq box23072_12_gram13_right_eq box23072_12_gram14_checked box23072_12_gram15_checked

def box23072_12_gram1 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (70861200318567) box23072_12_gram2 box23072_12_gram13
private theorem box23072_12_gram1_checked : box23072_12_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram1_run box23072_12_gram1_left_eq box23072_12_gram1_right_eq box23072_12_gram2_checked box23072_12_gram13_checked

def box23072_12_gram65 : Tree 12 := .split 0 0x0 1 11 (137270758569730) box23072_12_gram66 box23072_12_gram81
private theorem box23072_12_gram65_checked : box23072_12_gram65.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram65_run box23072_12_gram65_left_eq box23072_12_gram65_right_eq box23072_12_gram66_checked box23072_12_gram81_checked

def box23072_12_gram63 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box23072_12_gram64 box23072_12_gram65
private theorem box23072_12_gram63_checked : box23072_12_gram63.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram63_run box23072_12_gram63_left_eq box23072_12_gram63_right_eq box23072_12_gram64_checked box23072_12_gram65_checked

def box23072_12_gram62 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215332102153 1 11 (159407277986785) box23072_12_gram63 box23072_12_gram86
private theorem box23072_12_gram62_checked : box23072_12_gram62.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram62_run box23072_12_gram62_left_eq box23072_12_gram62_right_eq box23072_12_gram63_checked box23072_12_gram86_checked

def box23072_12_gram0 : Tree 12 := .split 13 0x8051502121303210a064215364902130321064a9b1857185a062 1 11 (115134239152676) box23072_12_gram1 box23072_12_gram62
private theorem box23072_12_gram0_checked : box23072_12_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_start = true :=
  Tree.checkToFrom_split_eq box23072_12_gram0_run box23072_12_gram0_left_eq box23072_12_gram0_right_eq box23072_12_gram1_checked box23072_12_gram62_checked

def box23072_12 : CoherenceTree 12 := .box box23072_12_gram0

theorem box23072_12_checked : box23072_12.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23072_12_gram0)
    box23072_12_start_eq box23072_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
