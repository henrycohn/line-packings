module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.box30493_7_gram134

/-! # Gram checks for row 30493 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_7_gram31 : Tree 12 := .split 4 0xb361b17571207032 3 5 (-90745389818229) box30493_7_gram32 box30493_7_gram57
private theorem box30493_7_gram31_checked : box30493_7_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram31_run box30493_7_gram31_left_eq box30493_7_gram31_right_eq box30493_7_gram32_checked box30493_7_gram57_checked

def box30493_7_gram74 : Tree 12 := .split 4 0x71207032b3613120 3 5 (-90745389818229) box30493_7_gram75 box30493_7_gram84
private theorem box30493_7_gram74_checked : box30493_7_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram74_run box30493_7_gram74_left_eq box30493_7_gram74_right_eq box30493_7_gram75_checked box30493_7_gram84_checked

def box30493_7_gram30 : Tree 12 := .split 1 0x2153 2 3 (90745389818228) box30493_7_gram31 box30493_7_gram74
private theorem box30493_7_gram30_checked : box30493_7_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram30_run box30493_7_gram30_left_eq box30493_7_gram30_right_eq box30493_7_gram31_checked box30493_7_gram74_checked

def box30493_7_gram100 : Tree 12 := .split 2 0x50737032 3 5 (-44346197587930) box30493_7_gram101 box30493_7_gram114
private theorem box30493_7_gram100_checked : box30493_7_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram99_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram100_run box30493_7_gram100_left_eq box30493_7_gram100_right_eq box30493_7_gram101_checked box30493_7_gram114_checked

def box30493_7_gram117 : Tree 12 := .split 2 0x50737032 3 5 (-44346197587930) box30493_7_gram118 box30493_7_gram129
private theorem box30493_7_gram117_checked : box30493_7_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram99_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram117_run box30493_7_gram117_left_eq box30493_7_gram117_right_eq box30493_7_gram118_checked box30493_7_gram129_checked

def box30493_7_gram99 : Tree 12 := .split 0 0x0 2 3 (90745389818228) box30493_7_gram100 box30493_7_gram117
private theorem box30493_7_gram99_checked : box30493_7_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram99_run box30493_7_gram99_left_eq box30493_7_gram99_right_eq box30493_7_gram100_checked box30493_7_gram117_checked

def box30493_7_gram29 : Tree 12 := .split 0 0x0 3 5 (-67545793703079) box30493_7_gram30 box30493_7_gram99
private theorem box30493_7_gram29_checked : box30493_7_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram29_run box30493_7_gram29_left_eq box30493_7_gram29_right_eq box30493_7_gram30_checked box30493_7_gram99_checked

def box30493_7_gram19 : Tree 12 := .split 0 0x0 2 3 (67545793703079) box30493_7_gram20 box30493_7_gram29
private theorem box30493_7_gram19_checked : box30493_7_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram19_run box30493_7_gram19_left_eq box30493_7_gram19_right_eq box30493_7_gram20_checked box30493_7_gram29_checked

def box30493_7_gram1 : Tree 12 := .split 0 0x0 3 5 (-113944985933378) box30493_7_gram2 box30493_7_gram19
private theorem box30493_7_gram1_checked : box30493_7_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram1_run box30493_7_gram1_left_eq box30493_7_gram1_right_eq box30493_7_gram2_checked box30493_7_gram19_checked

def box30493_7_gram0 : Tree 12 := .split 2 0xb1655061 2 3 (113944985933378) box30493_7_gram1 box30493_7_gram134
private theorem box30493_7_gram0_checked : box30493_7_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_start = true :=
  Tree.checkToFrom_split_eq box30493_7_gram0_run box30493_7_gram0_left_eq box30493_7_gram0_right_eq box30493_7_gram1_checked box30493_7_gram134_checked

def box30493_7 : CoherenceTree 12 := .box box30493_7_gram0

theorem box30493_7_checked : box30493_7.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30493_7_gram0)
    box30493_7_start_eq box30493_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
