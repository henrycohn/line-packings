module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram344
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram411
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.box27031_7_gram452

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_7_gram2 : Tree 12 := .split 0 0x0 0 7 (113944985933378) box27031_7_gram3 box27031_7_gram66
private theorem box27031_7_gram2_checked : box27031_7_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram2_run box27031_7_gram2_left_eq box27031_7_gram2_right_eq box27031_7_gram3_checked box27031_7_gram66_checked

def box27031_7_gram211 : Tree 12 := .split 1 0x7320 4 7 (-113944985933378) box27031_7_gram212 box27031_7_gram285
private theorem box27031_7_gram211_checked : box27031_7_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram121_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram211_run box27031_7_gram211_left_eq box27031_7_gram211_right_eq box27031_7_gram212_checked box27031_7_gram285_checked

def box27031_7_gram121 : Tree 12 := .split 0 0x0 0 7 (113944985933378) box27031_7_gram122 box27031_7_gram211
private theorem box27031_7_gram121_checked : box27031_7_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram121_run box27031_7_gram121_left_eq box27031_7_gram121_right_eq box27031_7_gram122_checked box27031_7_gram211_checked

def box27031_7_gram1 : Tree 12 := .split 0 0x0 0 10 (-112342979282316) box27031_7_gram2 box27031_7_gram121
private theorem box27031_7_gram1_checked : box27031_7_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram1_run box27031_7_gram1_left_eq box27031_7_gram1_right_eq box27031_7_gram2_checked box27031_7_gram121_checked

def box27031_7_gram343 : Tree 12 := .split 0 0x0 4 7 (-113944985933378) box27031_7_gram344 box27031_7_gram411
private theorem box27031_7_gram343_checked : box27031_7_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram342_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram343_run box27031_7_gram343_left_eq box27031_7_gram343_right_eq box27031_7_gram344_checked box27031_7_gram411_checked

def box27031_7_gram342 : Tree 12 := .split 0 0x0 0 10 (76457802941004) box27031_7_gram343 box27031_7_gram452
private theorem box27031_7_gram342_checked : box27031_7_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram342_run box27031_7_gram342_left_eq box27031_7_gram342_right_eq box27031_7_gram343_checked box27031_7_gram452_checked

def box27031_7_gram0 : Tree 12 := .split 8 0x4230213032102130321021303210a083 0 10 (-17942588170656) box27031_7_gram1 box27031_7_gram342
private theorem box27031_7_gram0_checked : box27031_7_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_start = true :=
  Tree.checkToFrom_split_eq box27031_7_gram0_run box27031_7_gram0_left_eq box27031_7_gram0_right_eq box27031_7_gram1_checked box27031_7_gram342_checked

def box27031_7 : CoherenceTree 12 := .box box27031_7_gram0

theorem box27031_7_checked : box27031_7.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27031_7_gram0)
    box27031_7_start_eq box27031_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
