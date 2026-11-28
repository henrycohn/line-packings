module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.box6980_15_gram96

/-! # Gram checks for row 6980 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_15_gram36 : Tree 12 := .split 2 0x87536153 1 5 (-11288291719080) box6980_15_gram37 box6980_15_gram60
private theorem box6980_15_gram36_checked : box6980_15_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram36_run box6980_15_gram36_left_eq box6980_15_gram36_right_eq box6980_15_gram37_checked box6980_15_gram60_checked

def box6980_15_gram34 : Tree 12 := .split 3 0x421064314031 3 5 (-99978852665146) box6980_15_gram35 box6980_15_gram36
private theorem box6980_15_gram34_checked : box6980_15_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram34_run box6980_15_gram34_left_eq box6980_15_gram34_right_eq box6980_15_gram35_checked box6980_15_gram36_checked

def box6980_15_gram33 : Tree 12 := .split 13 0x7251217087308163706353616083867361535361765172515163 3 4 (71980063031881) box6980_15_gram34 box6980_15_gram71
private theorem box6980_15_gram33_checked : box6980_15_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram33_run box6980_15_gram33_left_eq box6980_15_gram33_right_eq box6980_15_gram34_checked box6980_15_gram71_checked

def box6980_15_gram32 : Tree 12 := .split 0 0x0 3 5 (-78106775513600) box6980_15_gram33 box6980_15_gram74
private theorem box6980_15_gram32_checked : box6980_15_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram32_run box6980_15_gram32_left_eq box6980_15_gram32_right_eq box6980_15_gram33_checked box6980_15_gram74_checked

def box6980_15_gram31 : Tree 12 := .split 0 0x0 1 5 (26469537120761) box6980_15_gram32 box6980_15_gram95
private theorem box6980_15_gram31_checked : box6980_15_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram31_run box6980_15_gram31_left_eq box6980_15_gram31_right_eq box6980_15_gram32_checked box6980_15_gram95_checked

def box6980_15_gram30 : Tree 12 := .split 19 0x7621213032612130321021303210726132612130321032612130326121303210326121303210 3 4 (114083754110161) box6980_15_gram31 box6980_15_gram96
private theorem box6980_15_gram30_checked : box6980_15_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram30_run box6980_15_gram30_left_eq box6980_15_gram30_right_eq box6980_15_gram31_checked box6980_15_gram96_checked

def box6980_15_gram0 : Tree 12 := .split 3 0x958632612130 1 5 (-32391229532391) box6980_15_gram1 box6980_15_gram30
private theorem box6980_15_gram0_checked : box6980_15_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_start = true :=
  Tree.checkToFrom_split_eq box6980_15_gram0_run box6980_15_gram0_left_eq box6980_15_gram0_right_eq box6980_15_gram1_checked box6980_15_gram30_checked

def box6980_15 : CoherenceTree 12 := .box box6980_15_gram0

theorem box6980_15_checked : box6980_15.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box6980_15_gram0)
    box6980_15_start_eq box6980_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
