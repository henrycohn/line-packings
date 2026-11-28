module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.box27679_2_gram120

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_2_gram13 : Tree 12 := .split 0 0x0 3 4 (164235345501353) box27679_2_gram14 box27679_2_gram37
private theorem box27679_2_gram13_checked : box27679_2_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram13_run box27679_2_gram13_left_eq box27679_2_gram13_right_eq box27679_2_gram14_checked box27679_2_gram37_checked

def box27679_2_gram11 : Tree 12 := .split 2 0xb3847341 1 7 (-144473014495557) box27679_2_gram12 box27679_2_gram13
private theorem box27679_2_gram11_checked : box27679_2_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram11_run box27679_2_gram11_left_eq box27679_2_gram11_right_eq box27679_2_gram12_checked box27679_2_gram13_checked

def box27679_2_gram1 : Tree 12 := .split 1 0x8271 3 4 (123574500143394) box27679_2_gram2 box27679_2_gram11
private theorem box27679_2_gram1_checked : box27679_2_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram1_run box27679_2_gram1_left_eq box27679_2_gram1_right_eq box27679_2_gram2_checked box27679_2_gram11_checked

def box27679_2_gram69 : Tree 12 := .split 1 0x8271 3 4 (164235345501353) box27679_2_gram70 box27679_2_gram103
private theorem box27679_2_gram69_checked : box27679_2_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram68_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram69_run box27679_2_gram69_left_eq box27679_2_gram69_right_eq box27679_2_gram70_checked box27679_2_gram103_checked

def box27679_2_gram68 : Tree 12 := .split 2 0x9140b384 1 7 (-58660024781110) box27679_2_gram69 box27679_2_gram120
private theorem box27679_2_gram68_checked : box27679_2_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram68_run box27679_2_gram68_left_eq box27679_2_gram68_right_eq box27679_2_gram69_checked box27679_2_gram120_checked

def box27679_2_gram50 : Tree 12 := .split 0 0x0 3 4 (123574500143394) box27679_2_gram51 box27679_2_gram68
private theorem box27679_2_gram50_checked : box27679_2_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram50_run box27679_2_gram50_left_eq box27679_2_gram50_right_eq box27679_2_gram51_checked box27679_2_gram68_checked

def box27679_2_gram0 : Tree 12 := .split 9 0x321021303210a8b475637163853121303210 1 7 (-101566519638333) box27679_2_gram1 box27679_2_gram50
private theorem box27679_2_gram0_checked : box27679_2_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_start = true :=
  Tree.checkToFrom_split_eq box27679_2_gram0_run box27679_2_gram0_left_eq box27679_2_gram0_right_eq box27679_2_gram1_checked box27679_2_gram50_checked

def box27679_2 : CoherenceTree 12 := .box box27679_2_gram0

theorem box27679_2_checked : box27679_2.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27679_2_gram0)
    box27679_2_start_eq box27679_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
