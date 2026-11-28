module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.box21998_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.box21998_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.box21998_10_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.box21998_10_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.box21998_10_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.box21998_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.box21998_10_gram68

/-! # Gram checks for row 21998 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_10_gram3 : Tree 12 := .split 0 0x0 0 8 (163038303686166) box21998_10_gram4 box21998_10_gram13
private theorem box21998_10_gram3_checked : box21998_10_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram3_run box21998_10_gram3_left_eq box21998_10_gram3_right_eq box21998_10_gram4_checked box21998_10_gram13_checked

def box21998_10_gram45 : Tree 12 := .split 1 0x7120 0 8 (185444990900470) box21998_10_gram46 box21998_10_gram51
private theorem box21998_10_gram45_checked : box21998_10_gram45.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram45_run box21998_10_gram45_left_eq box21998_10_gram45_right_eq box21998_10_gram46_checked box21998_10_gram51_checked

def box21998_10_gram44 : Tree 12 := .split 1 0x9083 2 8 (158373670053106) box21998_10_gram45 box21998_10_gram68
private theorem box21998_10_gram44_checked : box21998_10_gram44.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram44_run box21998_10_gram44_left_eq box21998_10_gram44_right_eq box21998_10_gram45_checked box21998_10_gram68_checked

def box21998_10_gram42 : Tree 12 := .split 0 0x0 0 8 (163038303686166) box21998_10_gram43 box21998_10_gram44
private theorem box21998_10_gram42_checked : box21998_10_gram42.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram42_run box21998_10_gram42_left_eq box21998_10_gram42_right_eq box21998_10_gram43_checked box21998_10_gram44_checked

def box21998_10_gram2 : Tree 12 := .split 10 0xb132502121303210b25321532130321021533210 2 8 (113717686323487) box21998_10_gram3 box21998_10_gram42
private theorem box21998_10_gram2_checked : box21998_10_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram2_run box21998_10_gram2_left_eq box21998_10_gram2_right_eq box21998_10_gram3_checked box21998_10_gram42_checked

def box21998_10_gram0 : Tree 12 := .split 19 0x2130321021533210b253215321303210b275b7532153213032107398b0932153853121303210 0 8 (118224929257558) box21998_10_gram1 box21998_10_gram2
private theorem box21998_10_gram0_checked : box21998_10_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_start = true :=
  Tree.checkToFrom_split_eq box21998_10_gram0_run box21998_10_gram0_left_eq box21998_10_gram0_right_eq box21998_10_gram1_checked box21998_10_gram2_checked

def box21998_10 : CoherenceTree 12 := .box box21998_10_gram0

theorem box21998_10_checked : box21998_10.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21998_10_gram0)
    box21998_10_start_eq box21998_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
