module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.box27679_4_gram132

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_4_gram14 : Tree 12 := .split 1 0x5431 1 7 (-121779716184808) box27679_4_gram15 box27679_4_gram24
private theorem box27679_4_gram14_checked : box27679_4_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram14_run box27679_4_gram14_left_eq box27679_4_gram14_right_eq box27679_4_gram15_checked box27679_4_gram24_checked

def box27679_4_gram13 : Tree 12 := .split 0 0x0 3 4 (165163782314924) box27679_4_gram14 box27679_4_gram43
private theorem box27679_4_gram13_checked : box27679_4_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram13_run box27679_4_gram13_left_eq box27679_4_gram13_right_eq box27679_4_gram14_checked box27679_4_gram43_checked

def box27679_4_gram11 : Tree 12 := .split 1 0xb384 1 7 (-142554671436187) box27679_4_gram12 box27679_4_gram13
private theorem box27679_4_gram11_checked : box27679_4_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram11_run box27679_4_gram11_left_eq box27679_4_gram11_right_eq box27679_4_gram12_checked box27679_4_gram13_checked

def box27679_4_gram1 : Tree 12 := .split 2 0x91748271 3 4 (124692501956672) box27679_4_gram2 box27679_4_gram11
private theorem box27679_4_gram1_checked : box27679_4_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram1_run box27679_4_gram1_left_eq box27679_4_gram1_right_eq box27679_4_gram2_checked box27679_4_gram11_checked

def box27679_4_gram72 : Tree 12 := .split 1 0xb184 1 7 (-80229805682049) box27679_4_gram73 box27679_4_gram98
private theorem box27679_4_gram72_checked : box27679_4_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram71_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram72_run box27679_4_gram72_left_eq box27679_4_gram72_right_eq box27679_4_gram73_checked box27679_4_gram98_checked

def box27679_4_gram71 : Tree 12 := .split 0 0x0 3 4 (165163782314924) box27679_4_gram72 box27679_4_gram115
private theorem box27679_4_gram71_checked : box27679_4_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram70_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram71_run box27679_4_gram71_left_eq box27679_4_gram71_right_eq box27679_4_gram72_checked box27679_4_gram115_checked

def box27679_4_gram70 : Tree 12 := .split 2 0x9140b384 1 7 (-59454850430669) box27679_4_gram71 box27679_4_gram132
private theorem box27679_4_gram70_checked : box27679_4_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram70_run box27679_4_gram70_left_eq box27679_4_gram70_right_eq box27679_4_gram71_checked box27679_4_gram132_checked

def box27679_4_gram52 : Tree 12 := .split 0 0x0 3 4 (124692501956672) box27679_4_gram53 box27679_4_gram70
private theorem box27679_4_gram52_checked : box27679_4_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram52_run box27679_4_gram52_left_eq box27679_4_gram52_right_eq box27679_4_gram53_checked box27679_4_gram70_checked

def box27679_4_gram0 : Tree 12 := .split 8 0x321021303210a8b47563716385312130 1 7 (-101004760933428) box27679_4_gram1 box27679_4_gram52
private theorem box27679_4_gram0_checked : box27679_4_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_start = true :=
  Tree.checkToFrom_split_eq box27679_4_gram0_run box27679_4_gram0_left_eq box27679_4_gram0_right_eq box27679_4_gram1_checked box27679_4_gram52_checked

def box27679_4 : CoherenceTree 12 := .box box27679_4_gram0

theorem box27679_4_checked : box27679_4.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27679_4_gram0)
    box27679_4_start_eq box27679_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
