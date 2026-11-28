module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.box27679_3_gram126

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_3_gram14 : Tree 12 := .split 1 0x5431 1 7 (-122416966178589) box27679_3_gram15 box27679_3_gram24
private theorem box27679_3_gram14_checked : box27679_3_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram14_run box27679_3_gram14_left_eq box27679_3_gram14_right_eq box27679_3_gram15_checked box27679_3_gram24_checked

def box27679_3_gram13 : Tree 12 := .split 0 0x0 3 4 (164699247287208) box27679_3_gram14 box27679_3_gram39
private theorem box27679_3_gram13_checked : box27679_3_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram13_run box27679_3_gram13_left_eq box27679_3_gram13_right_eq box27679_3_gram14_checked box27679_3_gram39_checked

def box27679_3_gram11 : Tree 12 := .split 2 0xb3847341 1 7 (-143534706382978) box27679_3_gram12 box27679_3_gram13
private theorem box27679_3_gram11_checked : box27679_3_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram11_run box27679_3_gram11_left_eq box27679_3_gram11_right_eq box27679_3_gram12_checked box27679_3_gram13_checked

def box27679_3_gram1 : Tree 12 := .split 1 0x8271 3 4 (124132867808171) box27679_3_gram2 box27679_3_gram11
private theorem box27679_3_gram1_checked : box27679_3_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram1_run box27679_3_gram1_left_eq box27679_3_gram1_right_eq box27679_3_gram2_checked box27679_3_gram11_checked

def box27679_3_gram72 : Tree 12 := .split 1 0xb184 1 7 (-80181485769810) box27679_3_gram73 box27679_3_gram94
private theorem box27679_3_gram72_checked : box27679_3_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram72_run box27679_3_gram72_left_eq box27679_3_gram72_right_eq box27679_3_gram73_checked box27679_3_gram94_checked

def box27679_3_gram71 : Tree 12 := .split 0 0x0 3 4 (164699247287208) box27679_3_gram72 box27679_3_gram109
private theorem box27679_3_gram71_checked : box27679_3_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram70_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram71_run box27679_3_gram71_left_eq box27679_3_gram71_right_eq box27679_3_gram72_checked box27679_3_gram109_checked

def box27679_3_gram70 : Tree 12 := .split 1 0xb384 1 7 (-59063745565421) box27679_3_gram71 box27679_3_gram126
private theorem box27679_3_gram70_checked : box27679_3_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram70_run box27679_3_gram70_left_eq box27679_3_gram70_right_eq box27679_3_gram71_checked box27679_3_gram126_checked

def box27679_3_gram52 : Tree 12 := .split 0 0x0 3 4 (124132867808171) box27679_3_gram53 box27679_3_gram70
private theorem box27679_3_gram52_checked : box27679_3_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram52_run box27679_3_gram52_left_eq box27679_3_gram52_right_eq box27679_3_gram53_checked box27679_3_gram70_checked

def box27679_3_gram0 : Tree 12 := .split 5 0x3210a8b4756371638531 1 7 (-101299225974199) box27679_3_gram1 box27679_3_gram52
private theorem box27679_3_gram0_checked : box27679_3_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_start = true :=
  Tree.checkToFrom_split_eq box27679_3_gram0_run box27679_3_gram0_left_eq box27679_3_gram0_right_eq box27679_3_gram1_checked box27679_3_gram52_checked

def box27679_3 : CoherenceTree 12 := .box box27679_3_gram0

theorem box27679_3_checked : box27679_3.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27679_3_gram0)
    box27679_3_start_eq box27679_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
