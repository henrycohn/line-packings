module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.box29424_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.box29424_13_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.box29424_13_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.box29424_13_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.box29424_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.box29424_13_gram74

/-! # Gram checks for row 29424 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_13_gram45 : Tree 12 := .split 2 0x76426042 0 8 (189293024215259) box29424_13_gram46 box29424_13_gram59
private theorem box29424_13_gram45_checked : box29424_13_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram45_run box29424_13_gram45_left_eq box29424_13_gram45_right_eq box29424_13_gram46_checked box29424_13_gram59_checked

def box29424_13_gram43 : Tree 12 := .split 0 0x0 2 4 (-135416667640549) box29424_13_gram44 box29424_13_gram45
private theorem box29424_13_gram43_checked : box29424_13_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram43_run box29424_13_gram43_left_eq box29424_13_gram43_right_eq box29424_13_gram44_checked box29424_13_gram45_checked

def box29424_13_gram21 : Tree 12 := .split 0 0x0 0 8 (169626062594946) box29424_13_gram22 box29424_13_gram43
private theorem box29424_13_gram21_checked : box29424_13_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram21_run box29424_13_gram21_left_eq box29424_13_gram21_right_eq box29424_13_gram22_checked box29424_13_gram43_checked

def box29424_13_gram20 : Tree 12 := .split 0 0x0 2 4 (-102867562511673) box29424_13_gram21 box29424_13_gram74
private theorem box29424_13_gram20_checked : box29424_13_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram20_run box29424_13_gram20_left_eq box29424_13_gram20_right_eq box29424_13_gram21_checked box29424_13_gram74_checked

def box29424_13_gram0 : Tree 12 := .split 2 0x71407130 0 8 (130292139354320) box29424_13_gram1 box29424_13_gram20
private theorem box29424_13_gram0_checked : box29424_13_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_start = true :=
  Tree.checkToFrom_split_eq box29424_13_gram0_run box29424_13_gram0_left_eq box29424_13_gram0_right_eq box29424_13_gram1_checked box29424_13_gram20_checked

def box29424_13 : CoherenceTree 12 := .box box29424_13_gram0

theorem box29424_13_checked : box29424_13.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29424_13_gram0)
    box29424_13_start_eq box29424_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
