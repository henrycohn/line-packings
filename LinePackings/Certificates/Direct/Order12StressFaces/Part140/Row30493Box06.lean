module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.box30493_6_gram126

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_6_gram31 : Tree 12 := .split 2 0x90727032 3 5 (-89930292986378) box30493_6_gram32 box30493_6_gram53
private theorem box30493_6_gram31_checked : box30493_6_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram31_run box30493_6_gram31_left_eq box30493_6_gram31_right_eq box30493_6_gram32_checked box30493_6_gram53_checked

def box30493_6_gram66 : Tree 12 := .split 3 0x312021539532 3 5 (-89930292986378) box30493_6_gram67 box30493_6_gram80
private theorem box30493_6_gram66_checked : box30493_6_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram66_run box30493_6_gram66_left_eq box30493_6_gram66_right_eq box30493_6_gram67_checked box30493_6_gram80_checked

def box30493_6_gram30 : Tree 12 := .split 0 0x0 2 3 (89930292986377) box30493_6_gram31 box30493_6_gram66
private theorem box30493_6_gram30_checked : box30493_6_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram30_run box30493_6_gram30_left_eq box30493_6_gram30_right_eq box30493_6_gram31_checked box30493_6_gram66_checked

def box30493_6_gram22 : Tree 12 := .split 0 0x0 2 3 (66641564686244) box30493_6_gram23 box30493_6_gram30
private theorem box30493_6_gram22_checked : box30493_6_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram22_run box30493_6_gram22_left_eq box30493_6_gram22_right_eq box30493_6_gram23_checked box30493_6_gram30_checked

def box30493_6_gram98 : Tree 12 := .split 0 0x0 2 3 (89930292986377) box30493_6_gram99 box30493_6_gram108
private theorem box30493_6_gram98_checked : box30493_6_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram97_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram98_run box30493_6_gram98_left_eq box30493_6_gram98_right_eq box30493_6_gram99_checked box30493_6_gram108_checked

def box30493_6_gram97 : Tree 12 := .split 2 0x50737032 3 5 (-43352836386112) box30493_6_gram98 box30493_6_gram117
private theorem box30493_6_gram97_checked : box30493_6_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram95_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram97_run box30493_6_gram97_left_eq box30493_6_gram97_right_eq box30493_6_gram98_checked box30493_6_gram117_checked

def box30493_6_gram95 : Tree 12 := .split 1 0xb375 2 3 (66641564686244) box30493_6_gram96 box30493_6_gram97
private theorem box30493_6_gram95_checked : box30493_6_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram95_run box30493_6_gram95_left_eq box30493_6_gram95_right_eq box30493_6_gram96_checked box30493_6_gram97_checked

def box30493_6_gram21 : Tree 12 := .split 0 0x0 3 5 (-66641564686245) box30493_6_gram22 box30493_6_gram95
private theorem box30493_6_gram21_checked : box30493_6_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram21_run box30493_6_gram21_left_eq box30493_6_gram21_right_eq box30493_6_gram22_checked box30493_6_gram95_checked

def box30493_6_gram1 : Tree 12 := .split 0 0x0 3 5 (-113219021286511) box30493_6_gram2 box30493_6_gram21
private theorem box30493_6_gram1_checked : box30493_6_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram1_run box30493_6_gram1_left_eq box30493_6_gram1_right_eq box30493_6_gram2_checked box30493_6_gram21_checked

def box30493_6_gram0 : Tree 12 := .split 2 0xb1655061 2 3 (113219021286510) box30493_6_gram1 box30493_6_gram126
private theorem box30493_6_gram0_checked : box30493_6_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_start = true :=
  Tree.checkToFrom_split_eq box30493_6_gram0_run box30493_6_gram0_left_eq box30493_6_gram0_right_eq box30493_6_gram1_checked box30493_6_gram126_checked

def box30493_6 : CoherenceTree 12 := .box box30493_6_gram0

theorem box30493_6_checked : box30493_6.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30493_6_gram0)
    box30493_6_start_eq box30493_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
