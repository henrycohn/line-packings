module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.box7225_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.box7225_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.box7225_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.box7225_13_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.box7225_13_gram44

/-! # Gram checks for row 7225 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box7225_13_gram28 : Tree 12 := .split 3 0x706360525120 3 5 (-73001715535640) box7225_13_gram29 box7225_13_gram44
private theorem box7225_13_gram28_checked : box7225_13_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram28_run box7225_13_gram28_left_eq box7225_13_gram28_right_eq box7225_13_gram29_checked box7225_13_gram44_checked

def box7225_13_gram4 : Tree 12 := .split 0 0x0 0 5 (103633769243179) box7225_13_gram5 box7225_13_gram28
private theorem box7225_13_gram4_checked : box7225_13_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram4_run box7225_13_gram4_left_eq box7225_13_gram4_right_eq box7225_13_gram5_checked box7225_13_gram28_checked

def box7225_13_gram2 : Tree 12 := .split 20 0x32107261a32121303210326121303210326121303210326121303210326121303210326121303210 3 10 (-110341362208487) box7225_13_gram3 box7225_13_gram4
private theorem box7225_13_gram2_checked : box7225_13_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram2_run box7225_13_gram2_left_eq box7225_13_gram2_right_eq box7225_13_gram3_checked box7225_13_gram4_checked

def box7225_13_gram0 : Tree 12 := .split 10 0x8265658232614031b5869586b286516350624371 3 5 (-118321138968951) box7225_13_gram1 box7225_13_gram2
private theorem box7225_13_gram0_checked : box7225_13_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_start = true :=
  Tree.checkToFrom_split_eq box7225_13_gram0_run box7225_13_gram0_left_eq box7225_13_gram0_right_eq box7225_13_gram1_checked box7225_13_gram2_checked

def box7225_13 : CoherenceTree 12 := .box box7225_13_gram0

theorem box7225_13_checked : box7225_13.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box7225_13_gram0)
    box7225_13_start_eq box7225_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
