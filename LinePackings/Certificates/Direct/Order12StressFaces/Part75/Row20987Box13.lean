module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.box20987_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.box20987_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.box20987_13_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.box20987_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.box20987_13_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.box20987_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.box20987_13_gram54

/-! # Gram checks for row 20987 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_13_gram19 : Tree 12 := .split 2 0x73647640 0 11 (107733321427542) box20987_13_gram20 box20987_13_gram31
private theorem box20987_13_gram19_checked : box20987_13_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_13_gram19_run box20987_13_gram19_left_eq box20987_13_gram19_right_eq box20987_13_gram20_checked box20987_13_gram31_checked

def box20987_13_gram17 : Tree 12 := .split 0 0x0 0 7 (80440053941638) box20987_13_gram18 box20987_13_gram19
private theorem box20987_13_gram17_checked : box20987_13_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_13_gram17_run box20987_13_gram17_left_eq box20987_13_gram17_right_eq box20987_13_gram18_checked box20987_13_gram19_checked

def box20987_13_gram44 : Tree 12 := .split 2 0x73647640 0 11 (175217764366229) box20987_13_gram45 box20987_13_gram54
private theorem box20987_13_gram44_checked : box20987_13_gram44.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box20987_13_gram44_run box20987_13_gram44_left_eq box20987_13_gram44_right_eq box20987_13_gram45_checked box20987_13_gram54_checked

def box20987_13_gram42 : Tree 12 := .split 1 0xb640 0 7 (80440053941638) box20987_13_gram43 box20987_13_gram44
private theorem box20987_13_gram42_checked : box20987_13_gram42.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box20987_13_gram42_run box20987_13_gram42_left_eq box20987_13_gram42_right_eq box20987_13_gram43_checked box20987_13_gram44_checked

def box20987_13_gram16 : Tree 12 := .split 2 0x70323210 0 11 (141475542896886) box20987_13_gram17 box20987_13_gram42
private theorem box20987_13_gram16_checked : box20987_13_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_13_gram16_run box20987_13_gram16_left_eq box20987_13_gram16_right_eq box20987_13_gram17_checked box20987_13_gram42_checked

def box20987_13_gram0 : Tree 12 := .split 5 0x5471b475853163406310 0 11 (73991099958199) box20987_13_gram1 box20987_13_gram16
private theorem box20987_13_gram0_checked : box20987_13_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_start = true :=
  Tree.checkToFrom_split_eq box20987_13_gram0_run box20987_13_gram0_left_eq box20987_13_gram0_right_eq box20987_13_gram1_checked box20987_13_gram16_checked

def box20987_13 : CoherenceTree 12 := .box box20987_13_gram0

theorem box20987_13_checked : box20987_13.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box20987_13_gram0)
    box20987_13_start_eq box20987_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
