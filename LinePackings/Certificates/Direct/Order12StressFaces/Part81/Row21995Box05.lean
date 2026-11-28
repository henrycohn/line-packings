module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.box21995_5_gram122

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_5_gram59 : Tree 12 := .split 1 0x5310 1 11 (100805217387496) box21995_5_gram60 box21995_5_gram75
private theorem box21995_5_gram59_checked : box21995_5_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram59_run box21995_5_gram59_left_eq box21995_5_gram59_right_eq box21995_5_gram60_checked box21995_5_gram75_checked

def box21995_5_gram49 : Tree 12 := .split 0 0x0 0 5 (184471777903999) box21995_5_gram50 box21995_5_gram59
private theorem box21995_5_gram49_checked : box21995_5_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram49_run box21995_5_gram49_left_eq box21995_5_gram49_right_eq box21995_5_gram50_checked box21995_5_gram59_checked

def box21995_5_gram19 : Tree 12 := .split 0 0x0 1 11 (89116408366095) box21995_5_gram20 box21995_5_gram49
private theorem box21995_5_gram19_checked : box21995_5_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram19_run box21995_5_gram19_left_eq box21995_5_gram19_right_eq box21995_5_gram20_checked box21995_5_gram49_checked

def box21995_5_gram17 : Tree 12 := .split 0 0x0 0 5 (162939057227888) box21995_5_gram18 box21995_5_gram19
private theorem box21995_5_gram17_checked : box21995_5_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram17_run box21995_5_gram17_left_eq box21995_5_gram17_right_eq box21995_5_gram18_checked box21995_5_gram19_checked

def box21995_5_gram1 : Tree 12 := .split 4 0x5021213032102153 1 11 (65738790323292) box21995_5_gram2 box21995_5_gram17
private theorem box21995_5_gram1_checked : box21995_5_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram1_run box21995_5_gram1_left_eq box21995_5_gram1_right_eq box21995_5_gram2_checked box21995_5_gram17_checked

def box21995_5_gram93 : Tree 12 := .split 0 0x0 1 11 (135871644451701) box21995_5_gram94 box21995_5_gram115
private theorem box21995_5_gram93_checked : box21995_5_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram91_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram93_run box21995_5_gram93_left_eq box21995_5_gram93_right_eq box21995_5_gram94_checked box21995_5_gram115_checked

def box21995_5_gram91 : Tree 12 := .split 0 0x0 0 5 (162939057227888) box21995_5_gram92 box21995_5_gram93
private theorem box21995_5_gram91_checked : box21995_5_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram90_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram91_run box21995_5_gram91_left_eq box21995_5_gram91_right_eq box21995_5_gram92_checked box21995_5_gram93_checked

def box21995_5_gram90 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (159249262494504) box21995_5_gram91 box21995_5_gram122
private theorem box21995_5_gram90_checked : box21995_5_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram90_run box21995_5_gram90_left_eq box21995_5_gram90_right_eq box21995_5_gram91_checked box21995_5_gram122_checked

def box21995_5_gram0 : Tree 12 := .split 14 0x21303210215380515021213032107185718321537385946021303210 1 11 (112494026408898) box21995_5_gram1 box21995_5_gram90
private theorem box21995_5_gram0_checked : box21995_5_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_start = true :=
  Tree.checkToFrom_split_eq box21995_5_gram0_run box21995_5_gram0_left_eq box21995_5_gram0_right_eq box21995_5_gram1_checked box21995_5_gram90_checked

def box21995_5 : CoherenceTree 12 := .box box21995_5_gram0

theorem box21995_5_checked : box21995_5.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21995_5_gram0)
    box21995_5_start_eq box21995_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
