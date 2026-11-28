module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.box21998_11_gram74

/-! # Gram checks for row 21998 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_11_gram17 : Tree 12 := .split 2 0x71208230 2 8 (73646817821042) box21998_11_gram18 box21998_11_gram25
private theorem box21998_11_gram17_checked : box21998_11_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram17_run box21998_11_gram17_left_eq box21998_11_gram17_right_eq box21998_11_gram18_checked box21998_11_gram25_checked

def box21998_11_gram3 : Tree 12 := .split 0 0x0 0 8 (163571857746970) box21998_11_gram4 box21998_11_gram17
private theorem box21998_11_gram3_checked : box21998_11_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram3_run box21998_11_gram3_left_eq box21998_11_gram3_right_eq box21998_11_gram4_checked box21998_11_gram17_checked

def box21998_11_gram58 : Tree 12 := .split 0 0x0 0 8 (197058799953022) box21998_11_gram59 box21998_11_gram64
private theorem box21998_11_gram58_checked : box21998_11_gram58.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram58_run box21998_11_gram58_left_eq box21998_11_gram58_right_eq box21998_11_gram59_checked box21998_11_gram64_checked

def box21998_11_gram57 : Tree 12 := .split 5 0x91839083918081308410 2 8 (136987092725139) box21998_11_gram58 box21998_11_gram71
private theorem box21998_11_gram57_checked : box21998_11_gram57.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram57_run box21998_11_gram57_left_eq box21998_11_gram57_right_eq box21998_11_gram58_checked box21998_11_gram71_checked

def box21998_11_gram51 : Tree 12 := .split 1 0x7120 0 8 (185896485884338) box21998_11_gram52 box21998_11_gram57
private theorem box21998_11_gram51_checked : box21998_11_gram51.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram51_run box21998_11_gram51_left_eq box21998_11_gram51_right_eq box21998_11_gram52_checked box21998_11_gram57_checked

def box21998_11_gram50 : Tree 12 := .split 0 0x0 2 8 (159285317189148) box21998_11_gram51 box21998_11_gram74
private theorem box21998_11_gram50_checked : box21998_11_gram50.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram50_run box21998_11_gram50_left_eq box21998_11_gram50_right_eq box21998_11_gram51_checked box21998_11_gram74_checked

def box21998_11_gram48 : Tree 12 := .split 0 0x0 0 8 (163571857746970) box21998_11_gram49 box21998_11_gram50
private theorem box21998_11_gram48_checked : box21998_11_gram48.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram48_run box21998_11_gram48_left_eq box21998_11_gram48_right_eq box21998_11_gram49_checked box21998_11_gram50_checked

def box21998_11_gram2 : Tree 12 := .split 10 0x2153502121303210215321303210215321303210 2 8 (114688868261131) box21998_11_gram3 box21998_11_gram48
private theorem box21998_11_gram2_checked : box21998_11_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram2_run box21998_11_gram2_left_eq box21998_11_gram2_right_eq box21998_11_gram3_checked box21998_11_gram48_checked

def box21998_11_gram0 : Tree 12 := .split 20 0xb253215321303210215321303210215321303210b275b7532153213032107398b093215385312130 0 8 (118922601472234) box21998_11_gram1 box21998_11_gram2
private theorem box21998_11_gram0_checked : box21998_11_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_start = true :=
  Tree.checkToFrom_split_eq box21998_11_gram0_run box21998_11_gram0_left_eq box21998_11_gram0_right_eq box21998_11_gram1_checked box21998_11_gram2_checked

def box21998_11 : CoherenceTree 12 := .box box21998_11_gram0

theorem box21998_11_checked : box21998_11.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21998_11_gram0)
    box21998_11_start_eq box21998_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
