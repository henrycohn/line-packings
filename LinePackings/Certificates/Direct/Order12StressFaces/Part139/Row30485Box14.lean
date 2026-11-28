module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.box30485_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.box30485_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.box30485_14_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.box30485_14_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.box30485_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.box30485_14_gram32

/-! # Gram checks for row 30485 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30485_14_gram5 : Tree 12 := .split 4 0xb475b7a9b7627654 5 6 (91422425083605) box30485_14_gram6 box30485_14_gram17
private theorem box30485_14_gram5_checked : box30485_14_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_14_gram5_run box30485_14_gram5_left_eq box30485_14_gram5_right_eq box30485_14_gram6_checked box30485_14_gram17_checked

def box30485_14_gram4 : Tree 12 := .split 1 0xb265 4 5 (62301049663310) box30485_14_gram5 box30485_14_gram26
private theorem box30485_14_gram4_checked : box30485_14_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_14_gram4_run box30485_14_gram4_left_eq box30485_14_gram4_right_eq box30485_14_gram5_checked box30485_14_gram26_checked

def box30485_14_gram2 : Tree 12 := .split 0 0x0 5 6 (71854122999295) box30485_14_gram3 box30485_14_gram4
private theorem box30485_14_gram2_checked : box30485_14_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_14_gram2_run box30485_14_gram2_left_eq box30485_14_gram2_right_eq box30485_14_gram3_checked box30485_14_gram4_checked

def box30485_14_gram1 : Tree 12 := .split 3 0x407270655062 4 5 (95823737067911) box30485_14_gram2 box30485_14_gram31
private theorem box30485_14_gram1_checked : box30485_14_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_14_gram1_run box30485_14_gram1_left_eq box30485_14_gram1_right_eq box30485_14_gram2_checked box30485_14_gram31_checked

def box30485_14_gram0 : Tree 12 := .split 4 0x5497a39760825082 5 6 (110990727167916) box30485_14_gram1 box30485_14_gram32
private theorem box30485_14_gram0_checked : box30485_14_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_start = true :=
  Tree.checkToFrom_split_eq box30485_14_gram0_run box30485_14_gram0_left_eq box30485_14_gram0_right_eq box30485_14_gram1_checked box30485_14_gram32_checked

def box30485_14 : CoherenceTree 12 := .box box30485_14_gram0

theorem box30485_14_checked : box30485_14.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30485_14_gram0)
    box30485_14_start_eq box30485_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
