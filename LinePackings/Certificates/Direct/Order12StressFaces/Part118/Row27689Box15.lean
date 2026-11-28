module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.box27689_15_gram140

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_15_gram25 : Tree 12 := .split 1 0x8671 3 7 (66743566215494) box27689_15_gram26 box27689_15_gram37
private theorem box27689_15_gram25_checked : box27689_15_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram25_run box27689_15_gram25_left_eq box27689_15_gram25_right_eq box27689_15_gram26_checked box27689_15_gram37_checked

def box27689_15_gram23 : Tree 12 := .split 2 0x75a3a387 1 7 (-93937178324863) box27689_15_gram24 box27689_15_gram25
private theorem box27689_15_gram23_checked : box27689_15_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram23_run box27689_15_gram23_left_eq box27689_15_gram23_right_eq box27689_15_gram24_checked box27689_15_gram25_checked

def box27689_15_gram5 : Tree 12 := .split 1 0x8271 3 7 (55747005335960) box27689_15_gram6 box27689_15_gram23
private theorem box27689_15_gram5_checked : box27689_15_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram5_run box27689_15_gram5_left_eq box27689_15_gram5_right_eq box27689_15_gram6_checked box27689_15_gram23_checked

def box27689_15_gram45 : Tree 12 := .split 9 0x43b9b490b3876387b084b083a17380737031 1 7 (-51229974077356) box27689_15_gram46 box27689_15_gram55
private theorem box27689_15_gram45_checked : box27689_15_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram45_run box27689_15_gram45_left_eq box27689_15_gram45_right_eq box27689_15_gram46_checked box27689_15_gram55_checked

def box27689_15_gram63 : Tree 12 := .split 4 0xa471a087a1737031 3 7 (66743566215494) box27689_15_gram64 box27689_15_gram75
private theorem box27689_15_gram63_checked : box27689_15_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram63_run box27689_15_gram63_left_eq box27689_15_gram63_right_eq box27689_15_gram64_checked box27689_15_gram75_checked

def box27689_15_gram62 : Tree 12 := .split 0 0x0 1 7 (-51229974077356) box27689_15_gram63 box27689_15_gram88
private theorem box27689_15_gram62_checked : box27689_15_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram62_run box27689_15_gram62_left_eq box27689_15_gram62_right_eq box27689_15_gram63_checked box27689_15_gram88_checked

def box27689_15_gram44 : Tree 12 := .split 4 0xb481b193917497b4 3 7 (55747005335960) box27689_15_gram45 box27689_15_gram62
private theorem box27689_15_gram44_checked : box27689_15_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram44_run box27689_15_gram44_left_eq box27689_15_gram44_right_eq box27689_15_gram45_checked box27689_15_gram62_checked

def box27689_15_gram4 : Tree 12 := .split 2 0xb083b387 1 7 (-72583576201109) box27689_15_gram5 box27689_15_gram44
private theorem box27689_15_gram4_checked : box27689_15_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram4_run box27689_15_gram4_left_eq box27689_15_gram4_right_eq box27689_15_gram5_checked box27689_15_gram44_checked

def box27689_15_gram104 : Tree 12 := .split 1 0xb387 1 7 (-51229974077356) box27689_15_gram105 box27689_15_gram116
private theorem box27689_15_gram104_checked : box27689_15_gram104.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram104_run box27689_15_gram104_left_eq box27689_15_gram104_right_eq box27689_15_gram105_checked box27689_15_gram116_checked

def box27689_15_gram103 : Tree 12 := .split 0 0x0 3 7 (99733248854096) box27689_15_gram104 box27689_15_gram127
private theorem box27689_15_gram103_checked : box27689_15_gram103.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram99_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram103_run box27689_15_gram103_left_eq box27689_15_gram103_right_eq box27689_15_gram104_checked box27689_15_gram127_checked

def box27689_15_gram99 : Tree 12 := .split 1 0xa387 1 7 (-72583576201109) box27689_15_gram100 box27689_15_gram103
private theorem box27689_15_gram99_checked : box27689_15_gram99.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram99_run box27689_15_gram99_left_eq box27689_15_gram99_right_eq box27689_15_gram100_checked box27689_15_gram103_checked

def box27689_15_gram3 : Tree 12 := .split 0 0x0 3 7 (77740127095028) box27689_15_gram4 box27689_15_gram99
private theorem box27689_15_gram3_checked : box27689_15_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram3_run box27689_15_gram3_left_eq box27689_15_gram3_right_eq box27689_15_gram4_checked box27689_15_gram99_checked

def box27689_15_gram1 : Tree 12 := .split 0 0x0 1 7 (-115290780448616) box27689_15_gram2 box27689_15_gram3
private theorem box27689_15_gram1_checked : box27689_15_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram1_run box27689_15_gram1_left_eq box27689_15_gram1_right_eq box27689_15_gram2_checked box27689_15_gram3_checked

def box27689_15_gram0 : Tree 12 := .split 8 0x76b23210b27676b221306487b27676b2 3 7 (121726370613165) box27689_15_gram1 box27689_15_gram140
private theorem box27689_15_gram0_checked : box27689_15_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_start = true :=
  Tree.checkToFrom_split_eq box27689_15_gram0_run box27689_15_gram0_left_eq box27689_15_gram0_right_eq box27689_15_gram1_checked box27689_15_gram140_checked

def box27689_15 : CoherenceTree 12 := .box box27689_15_gram0

theorem box27689_15_checked : box27689_15.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27689_15_gram0)
    box27689_15_start_eq box27689_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
