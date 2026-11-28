module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.box30493_3_gram108

/-! # Gram checks for row 30493 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_3_gram36 : Tree 12 := .split 1 0x2153 2 3 (87492275760242) box30493_3_gram37 box30493_3_gram62
private theorem box30493_3_gram36_checked : box30493_3_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram36_run box30493_3_gram36_left_eq box30493_3_gram36_right_eq box30493_3_gram37_checked box30493_3_gram62_checked

def box30493_3_gram30 : Tree 12 := .split 0 0x0 2 3 (63937605559042) box30493_3_gram31 box30493_3_gram36
private theorem box30493_3_gram30_checked : box30493_3_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram30_run box30493_3_gram30_left_eq box30493_3_gram30_right_eq box30493_3_gram31_checked box30493_3_gram36_checked

def box30493_3_gram87 : Tree 12 := .split 2 0x50737032 2 3 (87492275760242) box30493_3_gram88 box30493_3_gram97
private theorem box30493_3_gram87_checked : box30493_3_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram87_run box30493_3_gram87_left_eq box30493_3_gram87_right_eq box30493_3_gram88_checked box30493_3_gram97_checked

def box30493_3_gram85 : Tree 12 := .split 1 0xb375 2 3 (63937605559042) box30493_3_gram86 box30493_3_gram87
private theorem box30493_3_gram85_checked : box30493_3_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram85_run box30493_3_gram85_left_eq box30493_3_gram85_right_eq box30493_3_gram86_checked box30493_3_gram87_checked

def box30493_3_gram29 : Tree 12 := .split 0 0x0 3 5 (-63937605559043) box30493_3_gram30 box30493_3_gram85
private theorem box30493_3_gram29_checked : box30493_3_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram29_run box30493_3_gram29_left_eq box30493_3_gram29_right_eq box30493_3_gram30_checked box30493_3_gram85_checked

def box30493_3_gram1 : Tree 12 := .split 0 0x0 3 5 (-111046945961444) box30493_3_gram2 box30493_3_gram29
private theorem box30493_3_gram1_checked : box30493_3_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram1_run box30493_3_gram1_left_eq box30493_3_gram1_right_eq box30493_3_gram2_checked box30493_3_gram29_checked

def box30493_3_gram0 : Tree 12 := .split 2 0xb1655061 2 3 (111046945961443) box30493_3_gram1 box30493_3_gram108
private theorem box30493_3_gram0_checked : box30493_3_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_start = true :=
  Tree.checkToFrom_split_eq box30493_3_gram0_run box30493_3_gram0_left_eq box30493_3_gram0_right_eq box30493_3_gram1_checked box30493_3_gram108_checked

def box30493_3 : CoherenceTree 12 := .box box30493_3_gram0

theorem box30493_3_checked : box30493_3.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30493_3_gram0)
    box30493_3_start_eq box30493_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
