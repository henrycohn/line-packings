module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.box27136_14_gram126

/-! # Gram checks for row 27136 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_14_gram7 : Tree 12 := .split 0 0x0 4 7 (-71768533760680) box27136_14_gram8 box27136_14_gram25
private theorem box27136_14_gram7_checked : box27136_14_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram7_run box27136_14_gram7_left_eq box27136_14_gram7_right_eq box27136_14_gram8_checked box27136_14_gram25_checked

def box27136_14_gram3 : Tree 12 := .split 0 0x0 3 7 (76870494558632) box27136_14_gram4 box27136_14_gram7
private theorem box27136_14_gram3_checked : box27136_14_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram3_run box27136_14_gram3_left_eq box27136_14_gram3_right_eq box27136_14_gram4_checked box27136_14_gram7_checked

def box27136_14_gram1 : Tree 12 := .split 0 0x0 4 7 (-114758705262649) box27136_14_gram2 box27136_14_gram3
private theorem box27136_14_gram1_checked : box27136_14_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram1_run box27136_14_gram1_left_eq box27136_14_gram1_right_eq box27136_14_gram2_checked box27136_14_gram3_checked

def box27136_14_gram80 : Tree 12 := .split 2 0x80438473 4 7 (-42194052715701) box27136_14_gram81 box27136_14_gram96
private theorem box27136_14_gram80_checked : box27136_14_gram80.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram80_run box27136_14_gram80_left_eq box27136_14_gram80_right_eq box27136_14_gram81_checked box27136_14_gram96_checked

def box27136_14_gram79 : Tree 12 := .split 0 0x0 3 7 (143099958150569) box27136_14_gram80 box27136_14_gram101
private theorem box27136_14_gram79_checked : box27136_14_gram79.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram79_run box27136_14_gram79_left_eq box27136_14_gram79_right_eq box27136_14_gram80_checked box27136_14_gram101_checked

def box27136_14_gram43 : Tree 12 := .split 0 0x0 4 7 (-55609743172691) box27136_14_gram44 box27136_14_gram79
private theorem box27136_14_gram43_checked : box27136_14_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram43_run box27136_14_gram43_left_eq box27136_14_gram43_right_eq box27136_14_gram44_checked box27136_14_gram79_checked

def box27136_14_gram42 : Tree 12 := .split 0 0x0 3 7 (165176446014548) box27136_14_gram43 box27136_14_gram126
private theorem box27136_14_gram42_checked : box27136_14_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram42_run box27136_14_gram42_left_eq box27136_14_gram42_right_eq box27136_14_gram43_checked box27136_14_gram126_checked

def box27136_14_gram40 : Tree 12 := .split 0 0x0 4 7 (-82441124086672) box27136_14_gram41 box27136_14_gram42
private theorem box27136_14_gram40_checked : box27136_14_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram40_run box27136_14_gram40_left_eq box27136_14_gram40_right_eq box27136_14_gram41_checked box27136_14_gram42_checked

def box27136_14_gram0 : Tree 12 := .split 12 0x2130321092767692649742979276719454a3a04390412130 3 7 (121023470286590) box27136_14_gram1 box27136_14_gram40
private theorem box27136_14_gram0_checked : box27136_14_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_start = true :=
  Tree.checkToFrom_split_eq box27136_14_gram0_run box27136_14_gram0_left_eq box27136_14_gram0_right_eq box27136_14_gram1_checked box27136_14_gram40_checked

def box27136_14 : CoherenceTree 12 := .box box27136_14_gram0

theorem box27136_14_checked : box27136_14.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27136_14_gram0)
    box27136_14_start_eq box27136_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
