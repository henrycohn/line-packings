module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.box22007_14_gram90

/-! # Gram checks for row 22007 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_14_gram3 : Tree 12 := .split 2 0x60727420 1 2 (87413832839167) box22007_14_gram4 box22007_14_gram17
private theorem box22007_14_gram3_checked : box22007_14_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_14_gram3_run box22007_14_gram3_left_eq box22007_14_gram3_right_eq box22007_14_gram4_checked box22007_14_gram17_checked

def box22007_14_gram55 : Tree 12 := .split 5 0xb265b690b06565206072 1 2 (79948610054776) box22007_14_gram56 box22007_14_gram61
private theorem box22007_14_gram55_checked : box22007_14_gram55.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram55_run box22007_14_gram55_left_eq box22007_14_gram55_right_eq box22007_14_gram56_checked box22007_14_gram61_checked

def box22007_14_gram47 : Tree 12 := .split 7 0x7532745154215321502173203210 0 7 (199380973888985) box22007_14_gram48 box22007_14_gram55
private theorem box22007_14_gram47_checked : box22007_14_gram47.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram47_run box22007_14_gram47_left_eq box22007_14_gram47_right_eq box22007_14_gram48_checked box22007_14_gram55_checked

def box22007_14_gram45 : Tree 12 := .split 3 0x863282717120 1 2 (72483387270385) box22007_14_gram46 box22007_14_gram47
private theorem box22007_14_gram45_checked : box22007_14_gram45.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram45_run box22007_14_gram45_left_eq box22007_14_gram45_right_eq box22007_14_gram46_checked box22007_14_gram47_checked

def box22007_14_gram29 : Tree 12 := .split 5 0x65425432325143213210 0 7 (189432526035465) box22007_14_gram30 box22007_14_gram45
private theorem box22007_14_gram29_checked : box22007_14_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box22007_14_gram29_run box22007_14_gram29_left_eq box22007_14_gram29_right_eq box22007_14_gram30_checked box22007_14_gram45_checked

def box22007_14_gram67 : Tree 12 := .split 5 0x86726072827174207120 1 2 (97394315982115) box22007_14_gram68 box22007_14_gram75
private theorem box22007_14_gram67_checked : box22007_14_gram67.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box22007_14_gram67_run box22007_14_gram67_left_eq box22007_14_gram67_right_eq box22007_14_gram68_checked box22007_14_gram75_checked

def box22007_14_gram82 : Tree 12 := .split 4 0x8632827173207120 1 2 (97394315982115) box22007_14_gram83 box22007_14_gram90
private theorem box22007_14_gram82_checked : box22007_14_gram82.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram82_run box22007_14_gram82_left_eq box22007_14_gram82_right_eq box22007_14_gram83_checked box22007_14_gram90_checked

def box22007_14_gram66 : Tree 12 := .split 5 0x65425432432121303210 0 7 (189432526035465) box22007_14_gram67 box22007_14_gram82
private theorem box22007_14_gram66_checked : box22007_14_gram66.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram66_run box22007_14_gram66_left_eq box22007_14_gram66_right_eq box22007_14_gram67_checked box22007_14_gram82_checked

def box22007_14_gram28 : Tree 12 := .split 0 0x0 1 2 (87413832839167) box22007_14_gram29 box22007_14_gram66
private theorem box22007_14_gram28_checked : box22007_14_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram28_run box22007_14_gram28_left_eq box22007_14_gram28_right_eq box22007_14_gram29_checked box22007_14_gram66_checked

def box22007_14_gram2 : Tree 12 := .split 2 0x21303210 0 7 (169535630328425) box22007_14_gram3 box22007_14_gram28
private theorem box22007_14_gram2_checked : box22007_14_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram2_run box22007_14_gram2_left_eq box22007_14_gram2_right_eq box22007_14_gram3_checked box22007_14_gram28_checked

def box22007_14_gram0 : Tree 12 := .split 9 0x215332102153438132518531946021303210 0 7 (129741838914344) box22007_14_gram1 box22007_14_gram2
private theorem box22007_14_gram0_checked : box22007_14_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_start = true :=
  Tree.checkToFrom_split_eq box22007_14_gram0_run box22007_14_gram0_left_eq box22007_14_gram0_right_eq box22007_14_gram1_checked box22007_14_gram2_checked

def box22007_14 : CoherenceTree 12 := .box box22007_14_gram0

theorem box22007_14_checked : box22007_14.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22007_14_gram0)
    box22007_14_start_eq box22007_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
