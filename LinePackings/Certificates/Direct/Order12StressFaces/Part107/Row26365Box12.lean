module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.box26365_12_gram128

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_12_gram23 : Tree 12 := .split 0 0x0 2 4 (-123152357067096) box26365_12_gram24 box26365_12_gram35
private theorem box26365_12_gram23_checked : box26365_12_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram23_run box26365_12_gram23_left_eq box26365_12_gram23_right_eq box26365_12_gram24_checked box26365_12_gram35_checked

def box26365_12_gram5 : Tree 12 := .split 0 0x0 2 9 (-185840251373118) box26365_12_gram6 box26365_12_gram23
private theorem box26365_12_gram5_checked : box26365_12_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram5_run box26365_12_gram5_left_eq box26365_12_gram5_right_eq box26365_12_gram6_checked box26365_12_gram23_checked

def box26365_12_gram3 : Tree 12 := .split 0 0x0 2 4 (-138878619312544) box26365_12_gram4 box26365_12_gram5
private theorem box26365_12_gram3_checked : box26365_12_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram3_run box26365_12_gram3_left_eq box26365_12_gram3_right_eq box26365_12_gram4_checked box26365_12_gram5_checked

def box26365_12_gram54 : Tree 12 := .split 0 0x0 2 9 (-140339654262072) box26365_12_gram55 box26365_12_gram84
private theorem box26365_12_gram54_checked : box26365_12_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram54_run box26365_12_gram54_left_eq box26365_12_gram54_right_eq box26365_12_gram55_checked box26365_12_gram84_checked

def box26365_12_gram52 : Tree 12 := .split 0 0x0 2 4 (-138878619312544) box26365_12_gram53 box26365_12_gram54
private theorem box26365_12_gram52_checked : box26365_12_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram52_run box26365_12_gram52_left_eq box26365_12_gram52_right_eq box26365_12_gram53_checked box26365_12_gram54_checked

def box26365_12_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-163089952817595) box26365_12_gram3 box26365_12_gram52
private theorem box26365_12_gram2_checked : box26365_12_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram2_run box26365_12_gram2_left_eq box26365_12_gram2_right_eq box26365_12_gram3_checked box26365_12_gram52_checked

def box26365_12_gram1 : Tree 12 := .split 0 0x0 2 4 (-107426094821647) box26365_12_gram2 box26365_12_gram97
private theorem box26365_12_gram1_checked : box26365_12_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram1_run box26365_12_gram1_left_eq box26365_12_gram1_right_eq box26365_12_gram2_checked box26365_12_gram97_checked

def box26365_12_gram0 : Tree 12 := .split 10 0xa1656543a39454939043b3826081526180618531 2 9 (-117589355706549) box26365_12_gram1 box26365_12_gram128
private theorem box26365_12_gram0_checked : box26365_12_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_start = true :=
  Tree.checkToFrom_split_eq box26365_12_gram0_run box26365_12_gram0_left_eq box26365_12_gram0_right_eq box26365_12_gram1_checked box26365_12_gram128_checked

def box26365_12 : CoherenceTree 12 := .box box26365_12_gram0

theorem box26365_12_checked : box26365_12.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26365_12_gram0)
    box26365_12_start_eq box26365_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
