module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.box30485_15_gram46

/-! # Gram checks for row 30485 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30485_15_gram29 : Tree 12 := .split 8 0x504161a4a154407242b6b4657065a564 5 6 (100718907128690) box30485_15_gram30 box30485_15_gram35
private theorem box30485_15_gram29_checked : box30485_15_gram29.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram29_run box30485_15_gram29_left_eq box30485_15_gram29_right_eq box30485_15_gram30_checked box30485_15_gram35_checked

def box30485_15_gram23 : Tree 12 := .split 6 0xb497b7622180b26581655062 4 5 (46196566651278) box30485_15_gram24 box30485_15_gram29
private theorem box30485_15_gram23_checked : box30485_15_gram23.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram23_run box30485_15_gram23_left_eq box30485_15_gram23_right_eq box30485_15_gram24_checked box30485_15_gram29_checked

def box30485_15_gram5 : Tree 12 := .split 4 0xb475b7a9b7627654 5 6 (91152475192719) box30485_15_gram6 box30485_15_gram23
private theorem box30485_15_gram5_checked : box30485_15_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram5_run box30485_15_gram5_left_eq box30485_15_gram5_right_eq box30485_15_gram6_checked box30485_15_gram23_checked

def box30485_15_gram4 : Tree 12 := .split 3 0x4072b2657065 4 5 (62516761348955) box30485_15_gram5 box30485_15_gram38
private theorem box30485_15_gram4_checked : box30485_15_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram4_run box30485_15_gram4_left_eq box30485_15_gram4_right_eq box30485_15_gram5_checked box30485_15_gram38_checked

def box30485_15_gram2 : Tree 12 := .split 0 0x0 5 6 (72019611320777) box30485_15_gram3 box30485_15_gram4
private theorem box30485_15_gram2_checked : box30485_15_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram2_run box30485_15_gram2_left_eq box30485_15_gram2_right_eq box30485_15_gram3_checked box30485_15_gram4_checked

def box30485_15_gram1 : Tree 12 := .split 4 0x4072706550627652 4 5 (95157150744308) box30485_15_gram2 box30485_15_gram45
private theorem box30485_15_gram1_checked : box30485_15_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram1_run box30485_15_gram1_left_eq box30485_15_gram1_right_eq box30485_15_gram2_checked box30485_15_gram45_checked

def box30485_15_gram0 : Tree 12 := .split 5 0x5497a397957460825082 5 6 (110285339064662) box30485_15_gram1 box30485_15_gram46
private theorem box30485_15_gram0_checked : box30485_15_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_start = true :=
  Tree.checkToFrom_split_eq box30485_15_gram0_run box30485_15_gram0_left_eq box30485_15_gram0_right_eq box30485_15_gram1_checked box30485_15_gram46_checked

def box30485_15 : CoherenceTree 12 := .box box30485_15_gram0

theorem box30485_15_checked : box30485_15.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30485_15_gram0)
    box30485_15_start_eq box30485_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
