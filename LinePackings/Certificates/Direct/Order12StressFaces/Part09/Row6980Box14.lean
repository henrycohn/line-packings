module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.box6980_14_gram96

/-! # Gram checks for row 6980 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_14_gram36 : Tree 12 := .split 3 0x421060838753 1 5 (-10714422352197) box6980_14_gram37 box6980_14_gram60
private theorem box6980_14_gram36_checked : box6980_14_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram36_run box6980_14_gram36_left_eq box6980_14_gram36_right_eq box6980_14_gram37_checked box6980_14_gram60_checked

def box6980_14_gram34 : Tree 12 := .split 2 0x64314031 3 5 (-100833199127074) box6980_14_gram35 box6980_14_gram36
private theorem box6980_14_gram34_checked : box6980_14_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram34_run box6980_14_gram34_left_eq box6980_14_gram34_right_eq box6980_14_gram35_checked box6980_14_gram36_checked

def box6980_14_gram33 : Tree 12 := .split 15 0x536172512170816370636153536186736153536176516153536172515163 3 4 (71396953552772) box6980_14_gram34 box6980_14_gram71
private theorem box6980_14_gram33_checked : box6980_14_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram33_run box6980_14_gram33_left_eq box6980_14_gram33_right_eq box6980_14_gram34_checked box6980_14_gram71_checked

def box6980_14_gram32 : Tree 12 := .split 0 0x0 3 5 (-78047815318841) box6980_14_gram33 box6980_14_gram74
private theorem box6980_14_gram32_checked : box6980_14_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram32_run box6980_14_gram32_left_eq box6980_14_gram32_right_eq box6980_14_gram33_checked box6980_14_gram74_checked

def box6980_14_gram31 : Tree 12 := .split 0 0x0 1 5 (26531312623614) box6980_14_gram32 box6980_14_gram95
private theorem box6980_14_gram31_checked : box6980_14_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram31_run box6980_14_gram31_left_eq box6980_14_gram31_right_eq box6980_14_gram32_checked box6980_14_gram95_checked

def box6980_14_gram30 : Tree 12 := .split 18 0x213032107261326121303210326176212130321032612130321032612130321032612130 3 4 (114015544846834) box6980_14_gram31 box6980_14_gram96
private theorem box6980_14_gram30_checked : box6980_14_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram30_run box6980_14_gram30_left_eq box6980_14_gram30_right_eq box6980_14_gram31_checked box6980_14_gram96_checked

def box6980_14_gram0 : Tree 12 := .split 1 0x9586 1 5 (-32902614389916) box6980_14_gram1 box6980_14_gram30
private theorem box6980_14_gram0_checked : box6980_14_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_start = true :=
  Tree.checkToFrom_split_eq box6980_14_gram0_run box6980_14_gram0_left_eq box6980_14_gram0_right_eq box6980_14_gram1_checked box6980_14_gram30_checked

def box6980_14 : CoherenceTree 12 := .box box6980_14_gram0

theorem box6980_14_checked : box6980_14.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box6980_14_gram0)
    box6980_14_start_eq box6980_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
