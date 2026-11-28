module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.box12184_13_gram106

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_13_gram27 : Tree 12 := .split 1 0x2170 0 5 (186300274118917) box12184_13_gram28 box12184_13_gram35
private theorem box12184_13_gram27_checked : box12184_13_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram27_run box12184_13_gram27_left_eq box12184_13_gram27_right_eq box12184_13_gram28_checked box12184_13_gram35_checked

def box12184_13_gram23 : Tree 12 := .split 2 0xa0526052 0 7 (76002818065444) box12184_13_gram24 box12184_13_gram27
private theorem box12184_13_gram23_checked : box12184_13_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram23_run box12184_13_gram23_left_eq box12184_13_gram23_right_eq box12184_13_gram24_checked box12184_13_gram27_checked

def box12184_13_gram17 : Tree 12 := .split 0 0x0 0 5 (163640562402261) box12184_13_gram18 box12184_13_gram23
private theorem box12184_13_gram17_checked : box12184_13_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram17_run box12184_13_gram17_left_eq box12184_13_gram17_right_eq box12184_13_gram18_checked box12184_13_gram23_checked

def box12184_13_gram65 : Tree 12 := .split 1 0x6075 0 5 (140980850685605) box12184_13_gram66 box12184_13_gram75
private theorem box12184_13_gram65_checked : box12184_13_gram65.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram65_run box12184_13_gram65_left_eq box12184_13_gram65_right_eq box12184_13_gram66_checked box12184_13_gram75_checked

def box12184_13_gram51 : Tree 12 := .split 0 0x0 0 7 (164640929912196) box12184_13_gram52 box12184_13_gram65
private theorem box12184_13_gram51_checked : box12184_13_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram51_run box12184_13_gram51_left_eq box12184_13_gram51_right_eq box12184_13_gram52_checked box12184_13_gram65_checked

def box12184_13_gram83 : Tree 12 := .split 2 0x61306370 0 5 (186300274118917) box12184_13_gram84 box12184_13_gram99
private theorem box12184_13_gram83_checked : box12184_13_gram83.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram83_run box12184_13_gram83_left_eq box12184_13_gram83_right_eq box12184_13_gram84_checked box12184_13_gram99_checked

def box12184_13_gram82 : Tree 12 := .split 2 0x60756052 0 7 (161711495572108) box12184_13_gram83 box12184_13_gram106
private theorem box12184_13_gram82_checked : box12184_13_gram82.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram82_run box12184_13_gram82_left_eq box12184_13_gram82_right_eq box12184_13_gram83_checked box12184_13_gram106_checked

def box12184_13_gram50 : Tree 12 := .split 0 0x0 0 5 (163640562402261) box12184_13_gram51 box12184_13_gram82
private theorem box12184_13_gram50_checked : box12184_13_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram50_run box12184_13_gram50_left_eq box12184_13_gram50_right_eq box12184_13_gram51_checked box12184_13_gram82_checked

def box12184_13_gram16 : Tree 12 := .split 2 0xa0526052 0 7 (120321873988820) box12184_13_gram17 box12184_13_gram50
private theorem box12184_13_gram16_checked : box12184_13_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram16_run box12184_13_gram16_left_eq box12184_13_gram16_right_eq box12184_13_gram17_checked box12184_13_gram50_checked

def box12184_13_gram0 : Tree 12 := .split 11 0x321072baa2b56375b26565b221303210213053a782b6 0 5 (118321138968950) box12184_13_gram1 box12184_13_gram16
private theorem box12184_13_gram0_checked : box12184_13_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_start = true :=
  Tree.checkToFrom_split_eq box12184_13_gram0_run box12184_13_gram0_left_eq box12184_13_gram0_right_eq box12184_13_gram1_checked box12184_13_gram16_checked

def box12184_13 : CoherenceTree 12 := .box box12184_13_gram0

theorem box12184_13_checked : box12184_13.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12184_13_gram0)
    box12184_13_start_eq box12184_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
