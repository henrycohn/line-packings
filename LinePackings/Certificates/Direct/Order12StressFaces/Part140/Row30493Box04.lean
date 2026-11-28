module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.box30493_4_gram120

/-! # Gram checks for row 30493 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_4_gram66 : Tree 12 := .split 3 0x9532b3613120 3 5 (-88303735957386) box30493_4_gram67 box30493_4_gram80
private theorem box30493_4_gram66_checked : box30493_4_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram66_run box30493_4_gram66_left_eq box30493_4_gram66_right_eq box30493_4_gram67_checked box30493_4_gram80_checked

def box30493_4_gram36 : Tree 12 := .split 1 0x2153 2 3 (88303735957384) box30493_4_gram37 box30493_4_gram66
private theorem box30493_4_gram36_checked : box30493_4_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram36_run box30493_4_gram36_left_eq box30493_4_gram36_right_eq box30493_4_gram37_checked box30493_4_gram66_checked

def box30493_4_gram30 : Tree 12 := .split 0 0x0 2 3 (64837470614226) box30493_4_gram31 box30493_4_gram36
private theorem box30493_4_gram30_checked : box30493_4_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram30_run box30493_4_gram30_left_eq box30493_4_gram30_right_eq box30493_4_gram31_checked box30493_4_gram36_checked

def box30493_4_gram95 : Tree 12 := .split 0 0x0 2 3 (88303735957384) box30493_4_gram96 box30493_4_gram107
private theorem box30493_4_gram95_checked : box30493_4_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram93_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram95_run box30493_4_gram95_left_eq box30493_4_gram95_right_eq box30493_4_gram96_checked box30493_4_gram107_checked

def box30493_4_gram93 : Tree 12 := .split 1 0xb375 2 3 (64837470614226) box30493_4_gram94 box30493_4_gram95
private theorem box30493_4_gram93_checked : box30493_4_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram93_run box30493_4_gram93_left_eq box30493_4_gram93_right_eq box30493_4_gram94_checked box30493_4_gram95_checked

def box30493_4_gram29 : Tree 12 := .split 0 0x0 3 5 (-64837470614227) box30493_4_gram30 box30493_4_gram93
private theorem box30493_4_gram29_checked : box30493_4_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram29_run box30493_4_gram29_left_eq box30493_4_gram29_right_eq box30493_4_gram30_checked box30493_4_gram93_checked

def box30493_4_gram1 : Tree 12 := .split 0 0x0 3 5 (-111770001300544) box30493_4_gram2 box30493_4_gram29
private theorem box30493_4_gram1_checked : box30493_4_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram1_run box30493_4_gram1_left_eq box30493_4_gram1_right_eq box30493_4_gram2_checked box30493_4_gram29_checked

def box30493_4_gram0 : Tree 12 := .split 2 0xb1655061 2 3 (111770001300543) box30493_4_gram1 box30493_4_gram120
private theorem box30493_4_gram0_checked : box30493_4_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_start = true :=
  Tree.checkToFrom_split_eq box30493_4_gram0_run box30493_4_gram0_left_eq box30493_4_gram0_right_eq box30493_4_gram1_checked box30493_4_gram120_checked

def box30493_4 : CoherenceTree 12 := .box box30493_4_gram0

theorem box30493_4_checked : box30493_4.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30493_4_gram0)
    box30493_4_start_eq box30493_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
