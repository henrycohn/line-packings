module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.box20987_15_gram68

/-! # Gram checks for row 20987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_15_gram1 : Tree 12 := .split 23 0x5410502121303210b073215370322130321021532130321073642153213032102153764221303210215321303210 0 11 (12209199023968) box20987_15_gram2 box20987_15_gram3
private theorem box20987_15_gram1_checked : box20987_15_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_15_gram1_run box20987_15_gram1_left_eq box20987_15_gram1_right_eq box20987_15_gram2_checked box20987_15_gram3_checked

def box20987_15_gram35 : Tree 12 := .split 1 0xb672 0 7 (104761215295874) box20987_15_gram36 box20987_15_gram43
private theorem box20987_15_gram35_checked : box20987_15_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box20987_15_gram35_run box20987_15_gram35_left_eq box20987_15_gram35_right_eq box20987_15_gram36_checked box20987_15_gram43_checked

def box20987_15_gram21 : Tree 12 := .split 2 0x73647640 0 11 (110954014210500) box20987_15_gram22 box20987_15_gram35
private theorem box20987_15_gram21_checked : box20987_15_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_15_gram21_run box20987_15_gram21_left_eq box20987_15_gram21_right_eq box20987_15_gram22_checked box20987_15_gram35_checked

def box20987_15_gram19 : Tree 12 := .split 0 0x0 0 7 (81092104722880) box20987_15_gram20 box20987_15_gram21
private theorem box20987_15_gram19_checked : box20987_15_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box20987_15_gram19_run box20987_15_gram19_left_eq box20987_15_gram19_right_eq box20987_15_gram20_checked box20987_15_gram21_checked

def box20987_15_gram56 : Tree 12 := .split 2 0x73647640 0 11 (176783909836459) box20987_15_gram57 box20987_15_gram68
private theorem box20987_15_gram56_checked : box20987_15_gram56.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box20987_15_gram56_run box20987_15_gram56_left_eq box20987_15_gram56_right_eq box20987_15_gram57_checked box20987_15_gram68_checked

def box20987_15_gram54 : Tree 12 := .split 1 0xb640 0 7 (81092104722880) box20987_15_gram55 box20987_15_gram56
private theorem box20987_15_gram54_checked : box20987_15_gram54.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box20987_15_gram54_run box20987_15_gram54_left_eq box20987_15_gram54_right_eq box20987_15_gram55_checked box20987_15_gram56_checked

def box20987_15_gram18 : Tree 12 := .split 2 0x73647642 0 11 (143868962023480) box20987_15_gram19 box20987_15_gram54
private theorem box20987_15_gram18_checked : box20987_15_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_15_gram18_run box20987_15_gram18_left_eq box20987_15_gram18_right_eq box20987_15_gram19_checked box20987_15_gram54_checked

def box20987_15_gram0 : Tree 12 := .split 7 0xb475b27342538531634054206310 0 11 (78039066397521) box20987_15_gram1 box20987_15_gram18
private theorem box20987_15_gram0_checked : box20987_15_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_start = true :=
  Tree.checkToFrom_split_eq box20987_15_gram0_run box20987_15_gram0_left_eq box20987_15_gram0_right_eq box20987_15_gram1_checked box20987_15_gram18_checked

def box20987_15 : CoherenceTree 12 := .box box20987_15_gram0

theorem box20987_15_checked : box20987_15.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box20987_15_gram0)
    box20987_15_start_eq box20987_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
