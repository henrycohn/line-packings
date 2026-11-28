module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.box22008_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.box22008_13_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.box22008_13_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.box22008_13_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.box22008_13_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.box22008_13_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.box22008_13_gram88

/-! # Gram checks for row 22008 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22008_13_gram51 : Tree 12 := .split 0 0x0 3 11 (-117705448095290) box22008_13_gram52 box22008_13_gram65
private theorem box22008_13_gram51_checked : box22008_13_gram51.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram51_run box22008_13_gram51_left_eq box22008_13_gram51_right_eq box22008_13_gram52_checked box22008_13_gram65_checked

def box22008_13_gram50 : Tree 12 := .split 0 0x0 1 11 (91184172392273) box22008_13_gram51 box22008_13_gram82
private theorem box22008_13_gram50_checked : box22008_13_gram50.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram50_run box22008_13_gram50_left_eq box22008_13_gram50_right_eq box22008_13_gram51_checked box22008_13_gram82_checked

def box22008_13_gram49 : Tree 12 := .split 0 0x0 3 11 (-101566476930783) box22008_13_gram50 box22008_13_gram87
private theorem box22008_13_gram49_checked : box22008_13_gram49.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram49_run box22008_13_gram49_left_eq box22008_13_gram49_right_eq box22008_13_gram50_checked box22008_13_gram87_checked

def box22008_13_gram27 : Tree 12 := .split 5 0x7120b397703273b973b8 1 11 (70748238912716) box22008_13_gram28 box22008_13_gram49
private theorem box22008_13_gram27_checked : box22008_13_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram27_run box22008_13_gram27_left_eq box22008_13_gram27_right_eq box22008_13_gram28_checked box22008_13_gram49_checked

def box22008_13_gram1 : Tree 12 := .split 20 0x50212130321021533210215321303210215321303210215321303210215321303210215321303210 3 11 (-133844419259797) box22008_13_gram2 box22008_13_gram27
private theorem box22008_13_gram1_checked : box22008_13_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram1_run box22008_13_gram1_left_eq box22008_13_gram1_right_eq box22008_13_gram2_checked box22008_13_gram27_checked

def box22008_13_gram0 : Tree 12 := .split 13 0x2130321021532130321080515021213032102130321073852185 1 11 (111620105871831) box22008_13_gram1 box22008_13_gram88
private theorem box22008_13_gram0_checked : box22008_13_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_start = true :=
  Tree.checkToFrom_split_eq box22008_13_gram0_run box22008_13_gram0_left_eq box22008_13_gram0_right_eq box22008_13_gram1_checked box22008_13_gram88_checked

def box22008_13 : CoherenceTree 12 := .box box22008_13_gram0

theorem box22008_13_checked : box22008_13.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22008_13_gram0)
    box22008_13_start_eq box22008_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
