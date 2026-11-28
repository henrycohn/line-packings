module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.box6980_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.box6980_5_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.box6980_5_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.box6980_5_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.box6980_5_gram46

/-! # Gram checks for row 6980 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_5_gram12 : Tree 12 := .split 0 0x0 3 5 (-77675387396312) box6980_5_gram13 box6980_5_gram34
private theorem box6980_5_gram12_checked : box6980_5_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram12_run box6980_5_gram12_left_eq box6980_5_gram12_right_eq box6980_5_gram13_checked box6980_5_gram34_checked

def box6980_5_gram11 : Tree 12 := .split 0 0x0 1 5 (25034355029098) box6980_5_gram12 box6980_5_gram45
private theorem box6980_5_gram11_checked : box6980_5_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram11_run box6980_5_gram11_left_eq box6980_5_gram11_right_eq box6980_5_gram12_checked box6980_5_gram45_checked

def box6980_5_gram10 : Tree 12 := .split 18 0x517021307063326176212130321050727261326121303210326121303210326121303210 3 4 (112494026408898) box6980_5_gram11 box6980_5_gram46
private theorem box6980_5_gram10_checked : box6980_5_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_5_gram10_run box6980_5_gram10_left_eq box6980_5_gram10_right_eq box6980_5_gram11_checked box6980_5_gram46_checked

def box6980_5_gram0 : Tree 12 := .split 4 0x326197859586b083 1 5 (-38488029304764) box6980_5_gram1 box6980_5_gram10
private theorem box6980_5_gram0_checked : box6980_5_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_start = true :=
  Tree.checkToFrom_split_eq box6980_5_gram0_run box6980_5_gram0_left_eq box6980_5_gram0_right_eq box6980_5_gram1_checked box6980_5_gram10_checked

def box6980_5 : CoherenceTree 12 := .box box6980_5_gram0

theorem box6980_5_checked : box6980_5.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box6980_5_gram0)
    box6980_5_start_eq box6980_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
