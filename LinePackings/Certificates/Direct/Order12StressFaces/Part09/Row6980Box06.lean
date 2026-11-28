module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.box6980_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.box6980_6_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.box6980_6_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.box6980_6_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.box6980_6_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.box6980_6_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.box6980_6_gram50

/-! # Gram checks for row 6980 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_6_gram14 : Tree 12 := .split 2 0x64314031 1 5 (-6958847151316) box6980_6_gram15 box6980_6_gram28
private theorem box6980_6_gram14_checked : box6980_6_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram14_run box6980_6_gram14_left_eq box6980_6_gram14_right_eq box6980_6_gram15_checked box6980_6_gram28_checked

def box6980_6_gram13 : Tree 12 := .split 8 0x70637251762121707251217051637251 3 4 (66641564686244) box6980_6_gram14 box6980_6_gram35
private theorem box6980_6_gram13_checked : box6980_6_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram13_run box6980_6_gram13_left_eq box6980_6_gram13_right_eq box6980_6_gram14_checked box6980_6_gram35_checked

def box6980_6_gram12 : Tree 12 := .split 0 0x0 3 5 (-77722186654860) box6980_6_gram13 box6980_6_gram38
private theorem box6980_6_gram12_checked : box6980_6_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram12_run box6980_6_gram12_left_eq box6980_6_gram12_right_eq box6980_6_gram13_checked box6980_6_gram38_checked

def box6980_6_gram11 : Tree 12 := .split 0 0x0 1 5 (25265237203520) box6980_6_gram12 box6980_6_gram49
private theorem box6980_6_gram11_checked : box6980_6_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram11_run box6980_6_gram11_left_eq box6980_6_gram11_right_eq box6980_6_gram12_checked box6980_6_gram49_checked

def box6980_6_gram10 : Tree 12 := .split 19 0x5170706376212130321032612130321050727261326121303210326121303210326121303210 3 4 (113219021286510) box6980_6_gram11 box6980_6_gram50
private theorem box6980_6_gram10_checked : box6980_6_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_6_gram10_run box6980_6_gram10_left_eq box6980_6_gram10_right_eq box6980_6_gram11_checked box6980_6_gram50_checked

def box6980_6_gram0 : Tree 12 := .split 4 0x326197859586b083 1 5 (-37859502095839) box6980_6_gram1 box6980_6_gram10
private theorem box6980_6_gram0_checked : box6980_6_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_start = true :=
  Tree.checkToFrom_split_eq box6980_6_gram0_run box6980_6_gram0_left_eq box6980_6_gram0_right_eq box6980_6_gram1_checked box6980_6_gram10_checked

def box6980_6 : CoherenceTree 12 := .box box6980_6_gram0

theorem box6980_6_checked : box6980_6.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box6980_6_gram0)
    box6980_6_start_eq box6980_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
