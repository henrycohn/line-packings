module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.box6980_13_gram90

/-! # Gram checks for row 6980 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_13_gram30 : Tree 12 := .split 4 0x4210608387536153 1 5 (-10216698527305) box6980_13_gram31 box6980_13_gram54
private theorem box6980_13_gram30_checked : box6980_13_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram30_run box6980_13_gram30_left_eq box6980_13_gram30_right_eq box6980_13_gram31_checked box6980_13_gram54_checked

def box6980_13_gram28 : Tree 12 := .split 0 0x0 3 5 (-101708796626916) box6980_13_gram29 box6980_13_gram30
private theorem box6980_13_gram28_checked : box6980_13_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram28_run box6980_13_gram28_left_eq box6980_13_gram28_right_eq box6980_13_gram29_checked box6980_13_gram30_checked

def box6980_13_gram27 : Tree 12 := .split 19 0xb286536182707251217087308673706361535361765172512170706361535361765172515163 3 4 (70811856537165) box6980_13_gram28 box6980_13_gram65
private theorem box6980_13_gram27_checked : box6980_13_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram27_run box6980_13_gram27_left_eq box6980_13_gram27_right_eq box6980_13_gram28_checked box6980_13_gram65_checked

def box6980_13_gram26 : Tree 12 := .split 0 0x0 3 5 (-78011526242645) box6980_13_gram27 box6980_13_gram68
private theorem box6980_13_gram26_checked : box6980_13_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram26_run box6980_13_gram26_left_eq box6980_13_gram26_right_eq box6980_13_gram27_checked box6980_13_gram68_checked

def box6980_13_gram25 : Tree 12 := .split 2 0x64314031 1 5 (26436699119026) box6980_13_gram26 box6980_13_gram89
private theorem box6980_13_gram25_checked : box6980_13_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram25_run box6980_13_gram25_left_eq box6980_13_gram25_right_eq box6980_13_gram26_checked box6980_13_gram89_checked

def box6980_13_gram24 : Tree 12 := .split 18 0x213032107261326176212130321032612130321032612130321032612130321032612130 3 4 (113941420972003) box6980_13_gram25 box6980_13_gram90
private theorem box6980_13_gram24_checked : box6980_13_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram24_run box6980_13_gram24_left_eq box6980_13_gram24_right_eq box6980_13_gram25_checked box6980_13_gram90_checked

def box6980_13_gram0 : Tree 12 := .split 1 0x9586 1 5 (-33511372229863) box6980_13_gram1 box6980_13_gram24
private theorem box6980_13_gram0_checked : box6980_13_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_start = true :=
  Tree.checkToFrom_split_eq box6980_13_gram0_run box6980_13_gram0_left_eq box6980_13_gram0_right_eq box6980_13_gram1_checked box6980_13_gram24_checked

def box6980_13 : CoherenceTree 12 := .box box6980_13_gram0

theorem box6980_13_checked : box6980_13.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box6980_13_gram0)
    box6980_13_start_eq box6980_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
