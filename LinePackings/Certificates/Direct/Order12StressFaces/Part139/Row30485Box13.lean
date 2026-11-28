module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.box30485_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.box30485_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.box30485_13_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.box30485_13_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.box30485_13_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.box30485_13_gram26

/-! # Gram checks for row 30485 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30485_13_gram5 : Tree 12 := .split 4 0xb475b7a9b7627654 5 6 (91680138389207) box30485_13_gram6 box30485_13_gram15
private theorem box30485_13_gram5_checked : box30485_13_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_13_gram5_run box30485_13_gram5_left_eq box30485_13_gram5_right_eq box30485_13_gram6_checked box30485_13_gram15_checked

def box30485_13_gram4 : Tree 12 := .split 1 0xb265 4 5 (62068892848981) box30485_13_gram5 box30485_13_gram20
private theorem box30485_13_gram4_checked : box30485_13_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_13_gram4_run box30485_13_gram4_left_eq box30485_13_gram4_right_eq box30485_13_gram5_checked box30485_13_gram20_checked

def box30485_13_gram2 : Tree 12 := .split 0 0x0 5 6 (71681346306827) box30485_13_gram3 box30485_13_gram4
private theorem box30485_13_gram2_checked : box30485_13_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_13_gram2_run box30485_13_gram2_left_eq box30485_13_gram2_right_eq box30485_13_gram3_checked box30485_13_gram4_checked

def box30485_13_gram1 : Tree 12 := .split 3 0x407270655062 4 5 (96455493595634) box30485_13_gram2 box30485_13_gram25
private theorem box30485_13_gram1_checked : box30485_13_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_13_gram1_run box30485_13_gram1_left_eq box30485_13_gram1_right_eq box30485_13_gram2_checked box30485_13_gram25_checked

def box30485_13_gram0 : Tree 12 := .split 4 0x5497a39760825082 5 6 (111678930471587) box30485_13_gram1 box30485_13_gram26
private theorem box30485_13_gram0_checked : box30485_13_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_start = true :=
  Tree.checkToFrom_split_eq box30485_13_gram0_run box30485_13_gram0_left_eq box30485_13_gram0_right_eq box30485_13_gram1_checked box30485_13_gram26_checked

def box30485_13 : CoherenceTree 12 := .box box30485_13_gram0

theorem box30485_13_checked : box30485_13.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30485_13_gram0)
    box30485_13_start_eq box30485_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
