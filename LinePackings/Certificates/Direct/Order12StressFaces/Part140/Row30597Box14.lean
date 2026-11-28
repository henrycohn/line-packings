module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.box30597_14_gram94

/-! # Gram checks for row 30597 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_14_gram3 : Tree 12 := .split 1 0x3210 1 10 (114444398544473) box30597_14_gram4 box30597_14_gram15
private theorem box30597_14_gram3_checked : box30597_14_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram3_run box30597_14_gram3_left_eq box30597_14_gram3_right_eq box30597_14_gram4_checked box30597_14_gram15_checked

def box30597_14_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (114906997467964) box30597_14_gram2 box30597_14_gram3
private theorem box30597_14_gram1_checked : box30597_14_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram1_run box30597_14_gram1_left_eq box30597_14_gram1_right_eq box30597_14_gram2_checked box30597_14_gram3_checked

def box30597_14_gram39 : Tree 12 := .split 11 0x71547152547121607154605254717154715250212160 1 10 (177701080676495) box30597_14_gram40 box30597_14_gram41
private theorem box30597_14_gram39_checked : box30597_14_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram39_run box30597_14_gram39_left_eq box30597_14_gram39_right_eq box30597_14_gram40_checked box30597_14_gram41_checked

def box30597_14_gram75 : Tree 12 := .split 3 0x645254717152 1 10 (193515251209500) box30597_14_gram76 box30597_14_gram83
private theorem box30597_14_gram75_checked : box30597_14_gram75.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram75_run box30597_14_gram75_left_eq box30597_14_gram75_right_eq box30597_14_gram76_checked box30597_14_gram83_checked

def box30597_14_gram74 : Tree 12 := .split 0 0x0 1 2 (139786699120541) box30597_14_gram75 box30597_14_gram94
private theorem box30597_14_gram74_checked : box30597_14_gram74.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram74_run box30597_14_gram74_left_eq box30597_14_gram74_right_eq box30597_14_gram75_checked box30597_14_gram94_checked

def box30597_14_gram48 : Tree 12 := .split 1 0x3210 1 10 (177701080676495) box30597_14_gram49 box30597_14_gram74
private theorem box30597_14_gram48_checked : box30597_14_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram48_run box30597_14_gram48_left_eq box30597_14_gram48_right_eq box30597_14_gram49_checked box30597_14_gram74_checked

def box30597_14_gram38 : Tree 12 := .split 2 0x81a5a451 1 2 (112216021543030) box30597_14_gram39 box30597_14_gram48
private theorem box30597_14_gram38_checked : box30597_14_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram38_run box30597_14_gram38_left_eq box30597_14_gram38_right_eq box30597_14_gram39_checked box30597_14_gram48_checked

def box30597_14_gram0 : Tree 12 := .split 7 0xa6758475a1752175a7b2b7a2b062 1 10 (146072739610484) box30597_14_gram1 box30597_14_gram38
private theorem box30597_14_gram0_checked : box30597_14_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_start = true :=
  Tree.checkToFrom_split_eq box30597_14_gram0_run box30597_14_gram0_left_eq box30597_14_gram0_right_eq box30597_14_gram1_checked box30597_14_gram38_checked

def box30597_14 : CoherenceTree 12 := .box box30597_14_gram0

theorem box30597_14_checked : box30597_14.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30597_14_gram0)
    box30597_14_start_eq box30597_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
