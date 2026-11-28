module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.box30129_13_gram174

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_13_gram24 : Tree 12 := .split 3 0xb194b4859154 2 8 (-174481804124896) box30129_13_gram25 box30129_13_gram42
private theorem box30129_13_gram24_checked : box30129_13_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram24_run box30129_13_gram24_left_eq box30129_13_gram24_right_eq box30129_13_gram25_checked box30129_13_gram42_checked

def box30129_13_gram4 : Tree 12 := .split 2 0x85baba85 4 5 (74447340409643) box30129_13_gram5 box30129_13_gram24
private theorem box30129_13_gram4_checked : box30129_13_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram4_run box30129_13_gram4_left_eq box30129_13_gram4_right_eq box30129_13_gram5_checked box30129_13_gram24_checked

def box30129_13_gram3 : Tree 12 := .split 0 0x0 5 8 (-86565624506368) box30129_13_gram4 box30129_13_gram59
private theorem box30129_13_gram3_checked : box30129_13_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram3_run box30129_13_gram3_left_eq box30129_13_gram3_right_eq box30129_13_gram4_checked box30129_13_gram59_checked

def box30129_13_gram82 : Tree 12 := .split 0 0x0 5 8 (-86565624506368) box30129_13_gram83 box30129_13_gram102
private theorem box30129_13_gram82_checked : box30129_13_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram82_run box30129_13_gram82_left_eq box30129_13_gram82_right_eq box30129_13_gram83_checked box30129_13_gram102_checked

def box30129_13_gram2 : Tree 12 := .split 1 0x4295 2 8 (-140003622414219) box30129_13_gram3 box30129_13_gram82
private theorem box30129_13_gram2_checked : box30129_13_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram2_run box30129_13_gram2_left_eq box30129_13_gram2_right_eq box30129_13_gram3_checked box30129_13_gram82_checked

def box30129_13_gram1 : Tree 12 := .split 0 0x0 4 5 (117210918677219) box30129_13_gram2 box30129_13_gram119
private theorem box30129_13_gram1_checked : box30129_13_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram1_run box30129_13_gram1_left_eq box30129_13_gram1_right_eq box30129_13_gram2_checked box30129_13_gram119_checked

def box30129_13_gram0 : Tree 12 := .split 6 0x65b285baba8585ba82b554a1 2 8 (-71047258992864) box30129_13_gram1 box30129_13_gram174
private theorem box30129_13_gram0_checked : box30129_13_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_start = true :=
  Tree.checkToFrom_split_eq box30129_13_gram0_run box30129_13_gram0_left_eq box30129_13_gram0_right_eq box30129_13_gram1_checked box30129_13_gram174_checked

def box30129_13 : CoherenceTree 12 := .box box30129_13_gram0

theorem box30129_13_checked : box30129_13.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30129_13_gram0)
    box30129_13_start_eq box30129_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
