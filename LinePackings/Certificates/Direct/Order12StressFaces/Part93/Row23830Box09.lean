module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.box23830_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.box23830_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.box23830_9_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.box23830_9_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.box23830_9_gram52

/-! # Gram checks for row 23830 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_9_gram5 : Tree 12 := .split 0 0x0 1 11 (90892233129131) box23830_9_gram6 box23830_9_gram27
private theorem box23830_9_gram5_checked : box23830_9_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram5_run box23830_9_gram5_left_eq box23830_9_gram5_right_eq box23830_9_gram6_checked box23830_9_gram27_checked

def box23830_9_gram3 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box23830_9_gram4 box23830_9_gram5
private theorem box23830_9_gram3_checked : box23830_9_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram3_run box23830_9_gram3_left_eq box23830_9_gram3_right_eq box23830_9_gram4_checked box23830_9_gram5_checked

def box23830_9_gram1 : Tree 12 := .split 8 0x50212130321021532130321021533210 1 11 (68367291040059) box23830_9_gram2 box23830_9_gram3
private theorem box23830_9_gram1_checked : box23830_9_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram1_run box23830_9_gram1_left_eq box23830_9_gram1_right_eq box23830_9_gram2_checked box23830_9_gram3_checked

def box23830_9_gram0 : Tree 12 := .split 9 0x805150212130321061942153439121303210 1 11 (113417175218204) box23830_9_gram1 box23830_9_gram52
private theorem box23830_9_gram0_checked : box23830_9_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_start = true :=
  Tree.checkToFrom_split_eq box23830_9_gram0_run box23830_9_gram0_left_eq box23830_9_gram0_right_eq box23830_9_gram1_checked box23830_9_gram52_checked

def box23830_9 : CoherenceTree 12 := .box box23830_9_gram0

theorem box23830_9_checked : box23830_9.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23830_9_gram0)
    box23830_9_start_eq box23830_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
