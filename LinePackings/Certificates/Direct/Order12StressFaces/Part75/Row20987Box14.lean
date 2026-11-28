module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.box20987_14_gram60

/-! # Gram checks for row 20987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_14_gram33 : Tree 12 := .split 0 0x0 0 7 (104786611511271) box20987_14_gram34 box20987_14_gram39
private theorem box20987_14_gram33_checked : box20987_14_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram33_run box20987_14_gram33_left_eq box20987_14_gram33_right_eq box20987_14_gram34_checked box20987_14_gram39_checked

def box20987_14_gram21 : Tree 12 := .split 2 0x73647640 0 11 (109330349955235) box20987_14_gram22 box20987_14_gram33
private theorem box20987_14_gram21_checked : box20987_14_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram21_run box20987_14_gram21_left_eq box20987_14_gram21_right_eq box20987_14_gram22_checked box20987_14_gram33_checked

def box20987_14_gram19 : Tree 12 := .split 0 0x0 0 7 (80763580617739) box20987_14_gram20 box20987_14_gram21
private theorem box20987_14_gram19_checked : box20987_14_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box20987_14_gram19_run box20987_14_gram19_left_eq box20987_14_gram19_right_eq box20987_14_gram20_checked box20987_14_gram21_checked

def box20987_14_gram50 : Tree 12 := .split 2 0x73647640 0 11 (175996397813415) box20987_14_gram51 box20987_14_gram60
private theorem box20987_14_gram50_checked : box20987_14_gram50.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram50_run box20987_14_gram50_left_eq box20987_14_gram50_right_eq box20987_14_gram51_checked box20987_14_gram60_checked

def box20987_14_gram48 : Tree 12 := .split 1 0xb640 0 7 (80763580617739) box20987_14_gram49 box20987_14_gram50
private theorem box20987_14_gram48_checked : box20987_14_gram48.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram48_run box20987_14_gram48_left_eq box20987_14_gram48_right_eq box20987_14_gram49_checked box20987_14_gram50_checked

def box20987_14_gram18 : Tree 12 := .split 0 0x0 0 11 (142663373884325) box20987_14_gram19 box20987_14_gram48
private theorem box20987_14_gram18_checked : box20987_14_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram18_run box20987_14_gram18_left_eq box20987_14_gram18_right_eq box20987_14_gram19_checked box20987_14_gram48_checked

def box20987_14_gram0 : Tree 12 := .split 6 0xb475b2738531634054206310 0 11 (75997326026145) box20987_14_gram1 box20987_14_gram18
private theorem box20987_14_gram0_checked : box20987_14_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_start = true :=
  Tree.checkToFrom_split_eq box20987_14_gram0_run box20987_14_gram0_left_eq box20987_14_gram0_right_eq box20987_14_gram1_checked box20987_14_gram18_checked

def box20987_14 : CoherenceTree 12 := .box box20987_14_gram0

theorem box20987_14_checked : box20987_14.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box20987_14_gram0)
    box20987_14_start_eq box20987_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
