module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.box27689_14_gram126

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_14_gram21 : Tree 12 := .split 6 0x75a39541543143a7a3879173 1 7 (-93654743833776) box27689_14_gram22 box27689_14_gram23
private theorem box27689_14_gram21_checked : box27689_14_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram21_run box27689_14_gram21_left_eq box27689_14_gram21_right_eq box27689_14_gram22_checked box27689_14_gram23_checked

def box27689_14_gram5 : Tree 12 := .split 1 0x8271 3 7 (54794006694653) box27689_14_gram6 box27689_14_gram21
private theorem box27689_14_gram5_checked : box27689_14_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram5_run box27689_14_gram5_left_eq box27689_14_gram5_right_eq box27689_14_gram6_checked box27689_14_gram21_checked

def box27689_14_gram56 : Tree 12 := .split 0 0x0 1 7 (-50403822783732) box27689_14_gram57 box27689_14_gram76
private theorem box27689_14_gram56_checked : box27689_14_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram56_run box27689_14_gram56_left_eq box27689_14_gram56_right_eq box27689_14_gram57_checked box27689_14_gram76_checked

def box27689_14_gram38 : Tree 12 := .split 4 0xb481b193917497b4 3 7 (54794006694653) box27689_14_gram39 box27689_14_gram56
private theorem box27689_14_gram38_checked : box27689_14_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram38_run box27689_14_gram38_left_eq box27689_14_gram38_right_eq box27689_14_gram39_checked box27689_14_gram56_checked

def box27689_14_gram4 : Tree 12 := .split 1 0xb387 1 7 (-72029283308754) box27689_14_gram5 box27689_14_gram38
private theorem box27689_14_gram4_checked : box27689_14_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram4_run box27689_14_gram4_left_eq box27689_14_gram4_right_eq box27689_14_gram5_checked box27689_14_gram38_checked

def box27689_14_gram91 : Tree 12 := .split 0 0x0 3 7 (98946982422611) box27689_14_gram92 box27689_14_gram113
private theorem box27689_14_gram91_checked : box27689_14_gram91.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram91_run box27689_14_gram91_left_eq box27689_14_gram91_right_eq box27689_14_gram92_checked box27689_14_gram113_checked

def box27689_14_gram87 : Tree 12 := .split 1 0xa387 1 7 (-72029283308754) box27689_14_gram88 box27689_14_gram91
private theorem box27689_14_gram87_checked : box27689_14_gram87.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram87_run box27689_14_gram87_left_eq box27689_14_gram87_right_eq box27689_14_gram88_checked box27689_14_gram91_checked

def box27689_14_gram3 : Tree 12 := .split 0 0x0 3 7 (76870494558632) box27689_14_gram4 box27689_14_gram87
private theorem box27689_14_gram3_checked : box27689_14_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram3_run box27689_14_gram3_left_eq box27689_14_gram3_right_eq box27689_14_gram4_checked box27689_14_gram87_checked

def box27689_14_gram1 : Tree 12 := .split 0 0x0 1 7 (-115280204358798) box27689_14_gram2 box27689_14_gram3
private theorem box27689_14_gram1_checked : box27689_14_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram1_run box27689_14_gram1_left_eq box27689_14_gram1_right_eq box27689_14_gram2_checked box27689_14_gram3_checked

def box27689_14_gram0 : Tree 12 := .split 5 0x76b2b27676b264b78271 3 7 (121023470286590) box27689_14_gram1 box27689_14_gram126
private theorem box27689_14_gram0_checked : box27689_14_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_start = true :=
  Tree.checkToFrom_split_eq box27689_14_gram0_run box27689_14_gram0_left_eq box27689_14_gram0_right_eq box27689_14_gram1_checked box27689_14_gram126_checked

def box27689_14 : CoherenceTree 12 := .box box27689_14_gram0

theorem box27689_14_checked : box27689_14.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27689_14_gram0)
    box27689_14_start_eq box27689_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
