module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.box30300_13_gram138

/-! # Gram checks for row 30300 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_13_gram5 : Tree 12 := .split 1 0x5362 4 5 (91680906958794) box30300_13_gram6 box30300_13_gram17
private theorem box30300_13_gram5_checked : box30300_13_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram5_run box30300_13_gram5_left_eq box30300_13_gram5_right_eq box30300_13_gram6_checked box30300_13_gram17_checked

def box30300_13_gram31 : Tree 12 := .split 1 0x9154 5 6 (87091604822939) box30300_13_gram32 box30300_13_gram45
private theorem box30300_13_gram31_checked : box30300_13_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram31_run box30300_13_gram31_left_eq box30300_13_gram31_right_eq box30300_13_gram32_checked box30300_13_gram45_checked

def box30300_13_gram65 : Tree 12 := .split 1 0x5362 4 5 (102347342768205) box30300_13_gram66 box30300_13_gram73
private theorem box30300_13_gram65_checked : box30300_13_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram65_run box30300_13_gram65_left_eq box30300_13_gram65_right_eq box30300_13_gram66_checked box30300_13_gram73_checked

def box30300_13_gram64 : Tree 12 := .split 1 0xa654 5 6 (87091604822939) box30300_13_gram65 box30300_13_gram80
private theorem box30300_13_gram64_checked : box30300_13_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram64_run box30300_13_gram64_left_eq box30300_13_gram64_right_eq box30300_13_gram65_checked box30300_13_gram80_checked

def box30300_13_gram30 : Tree 12 := .split 0 0x0 4 5 (91680906958794) box30300_13_gram31 box30300_13_gram64
private theorem box30300_13_gram30_checked : box30300_13_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram30_run box30300_13_gram30_left_eq box30300_13_gram30_right_eq box30300_13_gram31_checked box30300_13_gram64_checked

def box30300_13_gram4 : Tree 12 := .split 3 0xb194b4659154 5 6 (67288500582735) box30300_13_gram5 box30300_13_gram30
private theorem box30300_13_gram4_checked : box30300_13_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram4_run box30300_13_gram4_left_eq box30300_13_gram4_right_eq box30300_13_gram5_checked box30300_13_gram30_checked

def box30300_13_gram2 : Tree 12 := .split 0 0x0 4 5 (70348035339972) box30300_13_gram3 box30300_13_gram4
private theorem box30300_13_gram2_checked : box30300_13_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram2_run box30300_13_gram2_left_eq box30300_13_gram2_right_eq box30300_13_gram3_checked box30300_13_gram4_checked

def box30300_13_gram1 : Tree 12 := .split 0 0x0 5 6 (106894709063143) box30300_13_gram2 box30300_13_gram93
private theorem box30300_13_gram1_checked : box30300_13_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram1_run box30300_13_gram1_left_eq box30300_13_gram1_right_eq box30300_13_gram2_checked box30300_13_gram93_checked

def box30300_13_gram114 : Tree 12 := .split 9 0x3165b5949042603232605310548631655362 4 5 (134600136674984) box30300_13_gram115 box30300_13_gram124
private theorem box30300_13_gram114_checked : box30300_13_gram114.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram113_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram114_run box30300_13_gram114_left_eq box30300_13_gram114_right_eq box30300_13_gram115_checked box30300_13_gram124_checked

def box30300_13_gram113 : Tree 12 := .split 0 0x0 5 6 (54164832819905) box30300_13_gram114 box30300_13_gram127
private theorem box30300_13_gram113_checked : box30300_13_gram113.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram113_run box30300_13_gram113_left_eq box30300_13_gram113_right_eq box30300_13_gram114_checked box30300_13_gram127_checked

def box30300_13_gram112 : Tree 12 := .split 9 0x314040515486b465a2548254654250425041 5 6 (80647373537482) box30300_13_gram113 box30300_13_gram138
private theorem box30300_13_gram112_checked : box30300_13_gram112.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram112_run box30300_13_gram112_left_eq box30300_13_gram112_right_eq box30300_13_gram113_checked box30300_13_gram138_checked

def box30300_13_gram0 : Tree 12 := .split 5 0x53206032326096b87263 4 5 (113013778577616) box30300_13_gram1 box30300_13_gram112
private theorem box30300_13_gram0_checked : box30300_13_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_start = true :=
  Tree.checkToFrom_split_eq box30300_13_gram0_run box30300_13_gram0_left_eq box30300_13_gram0_right_eq box30300_13_gram1_checked box30300_13_gram112_checked

def box30300_13 : CoherenceTree 12 := .box box30300_13_gram0

theorem box30300_13_checked : box30300_13.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30300_13_gram0)
    box30300_13_start_eq box30300_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
