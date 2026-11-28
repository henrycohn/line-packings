module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.box14881_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.box14881_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.box14881_12_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.box14881_12_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.box14881_12_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.box14881_12_gram76

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_12_gram29 : Tree 12 := .split 0 0x0 3 11 (-76730844651024) box14881_12_gram30 box14881_12_gram51
private theorem box14881_12_gram29_checked : box14881_12_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram29_run box14881_12_gram29_left_eq box14881_12_gram29_right_eq box14881_12_gram30_checked box14881_12_gram51_checked

def box14881_12_gram28 : Tree 12 := .split 0 0x0 1 11 (130899484674331) box14881_12_gram29 box14881_12_gram76
private theorem box14881_12_gram28_checked : box14881_12_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram28_run box14881_12_gram28_left_eq box14881_12_gram28_right_eq box14881_12_gram29_checked box14881_12_gram76_checked

def box14881_12_gram18 : Tree 12 := .split 0 0x0 3 11 (-94172866084889) box14881_12_gram19 box14881_12_gram28
private theorem box14881_12_gram18_checked : box14881_12_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram18_run box14881_12_gram18_left_eq box14881_12_gram18_right_eq box14881_12_gram19_checked box14881_12_gram28_checked

def box14881_12_gram4 : Tree 12 := .split 1 0x5183 1 11 (101135818239406) box14881_12_gram5 box14881_12_gram18
private theorem box14881_12_gram4_checked : box14881_12_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram4_run box14881_12_gram4_left_eq box14881_12_gram4_right_eq box14881_12_gram5_checked box14881_12_gram18_checked

def box14881_12_gram0 : Tree 12 := .split 18 0x21303210b2852130321082b5b2852130321082b5b28521303210948021303210b0814081 3 11 (-132312094032806) box14881_12_gram1 box14881_12_gram4
private theorem box14881_12_gram0_checked : box14881_12_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_start = true :=
  Tree.checkToFrom_split_eq box14881_12_gram0_run box14881_12_gram0_left_eq box14881_12_gram0_right_eq box14881_12_gram1_checked box14881_12_gram4_checked

def box14881_12 : CoherenceTree 12 := .box box14881_12_gram0

theorem box14881_12_checked : box14881_12.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box14881_12_gram0)
    box14881_12_start_eq box14881_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
