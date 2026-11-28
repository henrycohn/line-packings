module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.box23072_13_gram110

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23072_13_gram59 : Tree 12 := .split 4 0x651061b561b0b051 0 5 (198219201960087) box23072_13_gram60 box23072_13_gram67
private theorem box23072_13_gram59_checked : box23072_13_gram59.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram59_run box23072_13_gram59_left_eq box23072_13_gram59_right_eq box23072_13_gram60_checked box23072_13_gram67_checked

def box23072_13_gram45 : Tree 12 := .split 2 0x73855310 1 11 (104269197212971) box23072_13_gram46 box23072_13_gram59
private theorem box23072_13_gram45_checked : box23072_13_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram45_run box23072_13_gram45_left_eq box23072_13_gram45_right_eq box23072_13_gram46_checked box23072_13_gram59_checked

def box23072_13_gram33 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box23072_13_gram34 box23072_13_gram45
private theorem box23072_13_gram33_checked : box23072_13_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram33_run box23072_13_gram33_left_eq box23072_13_gram33_right_eq box23072_13_gram34_checked box23072_13_gram45_checked

def box23072_13_gram17 : Tree 12 := .split 0 0x0 1 11 (93328210768593) box23072_13_gram18 box23072_13_gram33
private theorem box23072_13_gram17_checked : box23072_13_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram17_run box23072_13_gram17_left_eq box23072_13_gram17_right_eq box23072_13_gram18_checked box23072_13_gram33_checked

def box23072_13_gram15 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box23072_13_gram16 box23072_13_gram17
private theorem box23072_13_gram15_checked : box23072_13_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram15_run box23072_13_gram15_left_eq box23072_13_gram15_right_eq box23072_13_gram16_checked box23072_13_gram17_checked

def box23072_13_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 1 11 (71446237879838) box23072_13_gram2 box23072_13_gram15
private theorem box23072_13_gram1_checked : box23072_13_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram1_run box23072_13_gram1_left_eq box23072_13_gram1_right_eq box23072_13_gram2_checked box23072_13_gram15_checked

def box23072_13_gram84 : Tree 12 := .split 3 0x738565105310 1 11 (126151170101726) box23072_13_gram85 box23072_13_gram96
private theorem box23072_13_gram84_checked : box23072_13_gram84.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram84_run box23072_13_gram84_left_eq box23072_13_gram84_right_eq box23072_13_gram85_checked box23072_13_gram96_checked

def box23072_13_gram78 : Tree 12 := .split 3 0x61b061b5b051 0 5 (187478418084601) box23072_13_gram79 box23072_13_gram84
private theorem box23072_13_gram78_checked : box23072_13_gram78.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram78_run box23072_13_gram78_left_eq box23072_13_gram78_right_eq box23072_13_gram79_checked box23072_13_gram84_checked

def box23072_13_gram77 : Tree 12 := .split 1 0x5310 1 11 (137092156546104) box23072_13_gram78 box23072_13_gram103
private theorem box23072_13_gram77_checked : box23072_13_gram77.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram77_run box23072_13_gram77_left_eq box23072_13_gram77_right_eq box23072_13_gram78_checked box23072_13_gram103_checked

def box23072_13_gram75 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box23072_13_gram76 box23072_13_gram77
private theorem box23072_13_gram75_checked : box23072_13_gram75.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram75_run box23072_13_gram75_left_eq box23072_13_gram75_right_eq box23072_13_gram76_checked box23072_13_gram77_checked

def box23072_13_gram74 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 1 11 (158974129434860) box23072_13_gram75 box23072_13_gram110
private theorem box23072_13_gram74_checked : box23072_13_gram74.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram74_run box23072_13_gram74_left_eq box23072_13_gram74_right_eq box23072_13_gram75_checked box23072_13_gram110_checked

def box23072_13_gram0 : Tree 12 := .split 12 0x8051502164902130321064a9b18571852185a964a0622130 1 11 (115210183657349) box23072_13_gram1 box23072_13_gram74
private theorem box23072_13_gram0_checked : box23072_13_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_start = true :=
  Tree.checkToFrom_split_eq box23072_13_gram0_run box23072_13_gram0_left_eq box23072_13_gram0_right_eq box23072_13_gram1_checked box23072_13_gram74_checked

def box23072_13 : CoherenceTree 12 := .box box23072_13_gram0

theorem box23072_13_checked : box23072_13.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23072_13_gram0)
    box23072_13_start_eq box23072_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
