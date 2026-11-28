module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.box5674_8_gram134

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_8_gram3 : Tree 12 := .split 0 0x0 7 9 (-160892363325204) box5674_8_gram4 box5674_8_gram19
private theorem box5674_8_gram3_checked : box5674_8_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram3_run box5674_8_gram3_left_eq box5674_8_gram3_right_eq box5674_8_gram4_checked box5674_8_gram19_checked

def box5674_8_gram2 : Tree 12 := .split 0 0x0 3 9 (-128326820666607) box5674_8_gram3 box5674_8_gram56
private theorem box5674_8_gram2_checked : box5674_8_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram2_run box5674_8_gram2_left_eq box5674_8_gram2_right_eq box5674_8_gram3_checked box5674_8_gram56_checked

def box5674_8_gram1 : Tree 12 := .split 19 0x5320506260327230321021303210326121303210326121303210326121303210326121303210 1 9 (107101279005143) box5674_8_gram2 box5674_8_gram65
private theorem box5674_8_gram1_checked : box5674_8_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram1_run box5674_8_gram1_left_eq box5674_8_gram1_right_eq box5674_8_gram2_checked box5674_8_gram65_checked

def box5674_8_gram74 : Tree 12 := .split 1 0x9073 7 9 (-68451477373796) box5674_8_gram75 box5674_8_gram108
private theorem box5674_8_gram74_checked : box5674_8_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram73_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram74_run box5674_8_gram74_left_eq box5674_8_gram74_right_eq box5674_8_gram75_checked box5674_8_gram108_checked

def box5674_8_gram73 : Tree 12 := .split 0 0x0 3 9 (-128326820666607) box5674_8_gram74 box5674_8_gram117
private theorem box5674_8_gram73_checked : box5674_8_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram72_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram73_run box5674_8_gram73_left_eq box5674_8_gram73_right_eq box5674_8_gram74_checked box5674_8_gram117_checked

def box5674_8_gram72 : Tree 12 := .split 13 0x3210723021303210603232612130326121303210326121303210 1 9 (107101279005143) box5674_8_gram73 box5674_8_gram134
private theorem box5674_8_gram72_checked : box5674_8_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram72_run box5674_8_gram72_left_eq box5674_8_gram72_right_eq box5674_8_gram73_checked box5674_8_gram134_checked

def box5674_8_gram0 : Tree 12 := .split 14 0x3261213032102130321032612130321072a5a295b163326121303210 7 9 (-114671920349500) box5674_8_gram1 box5674_8_gram72
private theorem box5674_8_gram0_checked : box5674_8_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_start = true :=
  Tree.checkToFrom_split_eq box5674_8_gram0_run box5674_8_gram0_left_eq box5674_8_gram0_right_eq box5674_8_gram1_checked box5674_8_gram72_checked

def box5674_8 : CoherenceTree 12 := .box box5674_8_gram0

theorem box5674_8_checked : box5674_8.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5674_8_gram0)
    box5674_8_start_eq box5674_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
