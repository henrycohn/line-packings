module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.box20987_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.box20987_12_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.box20987_12_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.box20987_12_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.box20987_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.box20987_12_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.box20987_12_gram52

/-! # Gram checks for row 20987 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_12_gram19 : Tree 12 := .split 2 0x73647640 0 11 (106159064234310) box20987_12_gram20 box20987_12_gram29
private theorem box20987_12_gram19_checked : box20987_12_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_12_gram19_run box20987_12_gram19_left_eq box20987_12_gram19_right_eq box20987_12_gram20_checked box20987_12_gram29_checked

def box20987_12_gram17 : Tree 12 := .split 0 0x0 0 7 (80121421439806) box20987_12_gram18 box20987_12_gram19
private theorem box20987_12_gram17_checked : box20987_12_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_12_gram17_run box20987_12_gram17_left_eq box20987_12_gram17_right_eq box20987_12_gram18_checked box20987_12_gram19_checked

def box20987_12_gram42 : Tree 12 := .split 2 0x73647640 0 11 (174446721363863) box20987_12_gram43 box20987_12_gram52
private theorem box20987_12_gram42_checked : box20987_12_gram42.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box20987_12_gram42_run box20987_12_gram42_left_eq box20987_12_gram42_right_eq box20987_12_gram43_checked box20987_12_gram52_checked

def box20987_12_gram40 : Tree 12 := .split 0 0x0 0 7 (80121421439806) box20987_12_gram41 box20987_12_gram42
private theorem box20987_12_gram40_checked : box20987_12_gram40.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box20987_12_gram40_run box20987_12_gram40_left_eq box20987_12_gram40_right_eq box20987_12_gram41_checked box20987_12_gram42_checked

def box20987_12_gram16 : Tree 12 := .split 2 0x70323210 0 11 (140302892799087) box20987_12_gram17 box20987_12_gram40
private theorem box20987_12_gram16_checked : box20987_12_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_12_gram16_run box20987_12_gram16_left_eq box20987_12_gram16_right_eq box20987_12_gram17_checked box20987_12_gram40_checked

def box20987_12_gram0 : Tree 12 := .split 4 0x5471853163406310 0 11 (72015235669534) box20987_12_gram1 box20987_12_gram16
private theorem box20987_12_gram0_checked : box20987_12_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_start = true :=
  Tree.checkToFrom_split_eq box20987_12_gram0_run box20987_12_gram0_left_eq box20987_12_gram0_right_eq box20987_12_gram1_checked box20987_12_gram16_checked

def box20987_12 : CoherenceTree 12 := .box box20987_12_gram0

theorem box20987_12_checked : box20987_12.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box20987_12_gram0)
    box20987_12_start_eq box20987_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
