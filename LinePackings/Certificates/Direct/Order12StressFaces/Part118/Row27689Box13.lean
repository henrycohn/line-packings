module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.box27689_13_gram112

/-! # Gram checks for row 27689 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_13_gram5 : Tree 12 := .split 1 0x8271 3 7 (53843290103756) box27689_13_gram6 box27689_13_gram21
private theorem box27689_13_gram5_checked : box27689_13_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram5_run box27689_13_gram5_left_eq box27689_13_gram5_right_eq box27689_13_gram6_checked box27689_13_gram21_checked

def box27689_13_gram52 : Tree 12 := .split 1 0xa387 1 7 (-49564264991084) box27689_13_gram53 box27689_13_gram68
private theorem box27689_13_gram52_checked : box27689_13_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram52_run box27689_13_gram52_left_eq box27689_13_gram52_right_eq box27689_13_gram53_checked box27689_13_gram68_checked

def box27689_13_gram36 : Tree 12 := .split 5 0xb471b173b193a1879174 3 7 (53843290103756) box27689_13_gram37 box27689_13_gram52
private theorem box27689_13_gram36_checked : box27689_13_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram36_run box27689_13_gram36_left_eq box27689_13_gram36_right_eq box27689_13_gram37_checked box27689_13_gram52_checked

def box27689_13_gram4 : Tree 12 := .split 1 0xb387 1 7 (-71446237879839) box27689_13_gram5 box27689_13_gram36
private theorem box27689_13_gram4_checked : box27689_13_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram4_run box27689_13_gram4_left_eq box27689_13_gram4_right_eq box27689_13_gram5_checked box27689_13_gram36_checked

def box27689_13_gram81 : Tree 12 := .split 0 0x0 3 7 (98162346027132) box27689_13_gram82 box27689_13_gram101
private theorem box27689_13_gram81_checked : box27689_13_gram81.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram81_run box27689_13_gram81_left_eq box27689_13_gram81_right_eq box27689_13_gram82_checked box27689_13_gram101_checked

def box27689_13_gram75 : Tree 12 := .split 0 0x0 1 7 (-71446237879839) box27689_13_gram76 box27689_13_gram81
private theorem box27689_13_gram75_checked : box27689_13_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram75_run box27689_13_gram75_left_eq box27689_13_gram75_right_eq box27689_13_gram76_checked box27689_13_gram81_checked

def box27689_13_gram3 : Tree 12 := .split 0 0x0 3 7 (76002818065444) box27689_13_gram4 box27689_13_gram75
private theorem box27689_13_gram3_checked : box27689_13_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram3_run box27689_13_gram3_left_eq box27689_13_gram3_right_eq box27689_13_gram4_checked box27689_13_gram75_checked

def box27689_13_gram1 : Tree 12 := .split 0 0x0 1 7 (-115210183657350) box27689_13_gram2 box27689_13_gram3
private theorem box27689_13_gram1_checked : box27689_13_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram1_run box27689_13_gram1_left_eq box27689_13_gram1_right_eq box27689_13_gram2_checked box27689_13_gram3_checked

def box27689_13_gram0 : Tree 12 := .split 7 0x97b476b2b27676b264b7b27676b2 3 7 (120321873988820) box27689_13_gram1 box27689_13_gram112
private theorem box27689_13_gram0_checked : box27689_13_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_start = true :=
  Tree.checkToFrom_split_eq box27689_13_gram0_run box27689_13_gram0_left_eq box27689_13_gram0_right_eq box27689_13_gram1_checked box27689_13_gram112_checked

def box27689_13 : CoherenceTree 12 := .box box27689_13_gram0

theorem box27689_13_checked : box27689_13.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27689_13_gram0)
    box27689_13_start_eq box27689_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
