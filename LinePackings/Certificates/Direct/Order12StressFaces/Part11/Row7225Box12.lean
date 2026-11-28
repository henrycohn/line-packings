module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.box7225_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.box7225_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.box7225_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.box7225_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.box7225_12_gram44

/-! # Gram checks for row 7225 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box7225_12_gram26 : Tree 12 := .split 4 0x9073706360525120 3 5 (-72088758595504) box7225_12_gram27 box7225_12_gram44
private theorem box7225_12_gram26_checked : box7225_12_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram26_run box7225_12_gram26_left_eq box7225_12_gram26_right_eq box7225_12_gram27_checked box7225_12_gram44_checked

def box7225_12_gram4 : Tree 12 := .split 0 0x0 0 5 (102742138031147) box7225_12_gram5 box7225_12_gram26
private theorem box7225_12_gram4_checked : box7225_12_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram4_run box7225_12_gram4_left_eq box7225_12_gram4_right_eq box7225_12_gram5_checked box7225_12_gram26_checked

def box7225_12_gram2 : Tree 12 := .split 19 0x7261a32121303210326121303210326121303210326121303210326121303210326121303210 3 10 (-110260680182067) box7225_12_gram3 box7225_12_gram4
private theorem box7225_12_gram2_checked : box7225_12_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram2_run box7225_12_gram2_left_eq box7225_12_gram2_right_eq box7225_12_gram3_checked box7225_12_gram4_checked

def box7225_12_gram0 : Tree 12 := .split 15 0x82656582326140312130321072b6b5869586b286b0835163506243713261 3 5 (-117589355706549) box7225_12_gram1 box7225_12_gram2
private theorem box7225_12_gram0_checked : box7225_12_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_start = true :=
  Tree.checkToFrom_split_eq box7225_12_gram0_run box7225_12_gram0_left_eq box7225_12_gram0_right_eq box7225_12_gram1_checked box7225_12_gram2_checked

def box7225_12 : CoherenceTree 12 := .box box7225_12_gram0

theorem box7225_12_checked : box7225_12.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box7225_12_gram0)
    box7225_12_start_eq box7225_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
