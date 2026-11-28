module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.box27688_14_gram122

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27688_14_gram44 : Tree 12 := .split 1 0xa387 1 7 (-82842013571265) box27688_14_gram45 box27688_14_gram56
private theorem box27688_14_gram44_checked : box27688_14_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram44_run box27688_14_gram44_left_eq box27688_14_gram44_right_eq box27688_14_gram45_checked box27688_14_gram56_checked

def box27688_14_gram43 : Tree 12 := .split 0 0x0 3 7 (47559797576208) box27688_14_gram44 box27688_14_gram69
private theorem box27688_14_gram43_checked : box27688_14_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram43_run box27688_14_gram43_left_eq box27688_14_gram43_right_eq box27688_14_gram44_checked box27688_14_gram69_checked

def box27688_14_gram19 : Tree 12 := .split 0 0x0 1 7 (-93654743833776) box27688_14_gram20 box27688_14_gram43
private theorem box27688_14_gram19_checked : box27688_14_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram19_run box27688_14_gram19_left_eq box27688_14_gram19_right_eq box27688_14_gram20_checked box27688_14_gram43_checked

def box27688_14_gram18 : Tree 12 := .split 0 0x0 3 7 (66341232893706) box27688_14_gram19 box27688_14_gram80
private theorem box27688_14_gram18_checked : box27688_14_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram18_run box27688_14_gram18_left_eq box27688_14_gram18_right_eq box27688_14_gram19_checked box27688_14_gram80_checked

def box27688_14_gram87 : Tree 12 := .split 0 0x0 3 7 (47559797576208) box27688_14_gram88 box27688_14_gram101
private theorem box27688_14_gram87_checked : box27688_14_gram87.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram87_run box27688_14_gram87_left_eq box27688_14_gram87_right_eq box27688_14_gram88_checked box27688_14_gram101_checked

def box27688_14_gram86 : Tree 12 := .split 0 0x0 1 7 (-50403822783732) box27688_14_gram87 box27688_14_gram108
private theorem box27688_14_gram86_checked : box27688_14_gram86.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram86_run box27688_14_gram86_left_eq box27688_14_gram86_right_eq box27688_14_gram87_checked box27688_14_gram108_checked

def box27688_14_gram85 : Tree 12 := .split 1 0x7541 3 7 (66341232893706) box27688_14_gram86 box27688_14_gram117
private theorem box27688_14_gram85_checked : box27688_14_gram85.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram85_run box27688_14_gram85_left_eq box27688_14_gram85_right_eq box27688_14_gram86_checked box27688_14_gram117_checked

def box27688_14_gram17 : Tree 12 := .split 0 0x0 1 7 (-72029283308754) box27688_14_gram18 box27688_14_gram85
private theorem box27688_14_gram17_checked : box27688_14_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram17_run box27688_14_gram17_left_eq box27688_14_gram17_right_eq box27688_14_gram18_checked box27688_14_gram85_checked

def box27688_14_gram16 : Tree 12 := .split 0 0x0 3 7 (103904103528703) box27688_14_gram17 box27688_14_gram122
private theorem box27688_14_gram16_checked : box27688_14_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram16_run box27688_14_gram16_left_eq box27688_14_gram16_right_eq box27688_14_gram17_checked box27688_14_gram122_checked

def box27688_14_gram0 : Tree 12 := .split 18 0x321021303210213032102130321076b2213073a896b7a4b742b7b397b27676b254814390 1 7 (-115280204358798) box27688_14_gram1 box27688_14_gram16
private theorem box27688_14_gram0_checked : box27688_14_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_start = true :=
  Tree.checkToFrom_split_eq box27688_14_gram0_run box27688_14_gram0_left_eq box27688_14_gram0_right_eq box27688_14_gram1_checked box27688_14_gram16_checked

def box27688_14 : CoherenceTree 12 := .box box27688_14_gram0

theorem box27688_14_checked : box27688_14.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27688_14_gram0)
    box27688_14_start_eq box27688_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
