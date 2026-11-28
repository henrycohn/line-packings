module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.box30493_5_gram122

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_5_gram39 : Tree 12 := .split 2 0x87929832 3 5 (-89116408366095) box30493_5_gram40 box30493_5_gram59
private theorem box30493_5_gram39_checked : box30493_5_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram39_run box30493_5_gram39_left_eq box30493_5_gram39_right_eq box30493_5_gram40_checked box30493_5_gram59_checked

def box30493_5_gram70 : Tree 12 := .split 2 0xb3613120 3 5 (-89116408366095) box30493_5_gram71 box30493_5_gram84
private theorem box30493_5_gram70_checked : box30493_5_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram70_run box30493_5_gram70_left_eq box30493_5_gram70_right_eq box30493_5_gram71_checked box30493_5_gram84_checked

def box30493_5_gram38 : Tree 12 := .split 1 0x2153 2 3 (89116408366095) box30493_5_gram39 box30493_5_gram70
private theorem box30493_5_gram38_checked : box30493_5_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram38_run box30493_5_gram38_left_eq box30493_5_gram38_right_eq box30493_5_gram39_checked box30493_5_gram70_checked

def box30493_5_gram97 : Tree 12 := .split 1 0xb375 2 3 (89116408366095) box30493_5_gram98 box30493_5_gram109
private theorem box30493_5_gram97_checked : box30493_5_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram97_run box30493_5_gram97_left_eq box30493_5_gram97_right_eq box30493_5_gram98_checked box30493_5_gram109_checked

def box30493_5_gram37 : Tree 12 := .split 0 0x0 3 5 (-65738790323292) box30493_5_gram38 box30493_5_gram97
private theorem box30493_5_gram37_checked : box30493_5_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram37_run box30493_5_gram37_left_eq box30493_5_gram37_right_eq box30493_5_gram38_checked box30493_5_gram97_checked

def box30493_5_gram27 : Tree 12 := .split 0 0x0 2 3 (65738790323292) box30493_5_gram28 box30493_5_gram37
private theorem box30493_5_gram27_checked : box30493_5_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram27_run box30493_5_gram27_left_eq box30493_5_gram27_right_eq box30493_5_gram28_checked box30493_5_gram37_checked

def box30493_5_gram1 : Tree 12 := .split 0 0x0 3 5 (-112494026408898) box30493_5_gram2 box30493_5_gram27
private theorem box30493_5_gram1_checked : box30493_5_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram1_run box30493_5_gram1_left_eq box30493_5_gram1_right_eq box30493_5_gram2_checked box30493_5_gram27_checked

def box30493_5_gram0 : Tree 12 := .split 2 0xb1655061 2 3 (112494026408898) box30493_5_gram1 box30493_5_gram122
private theorem box30493_5_gram0_checked : box30493_5_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_start = true :=
  Tree.checkToFrom_split_eq box30493_5_gram0_run box30493_5_gram0_left_eq box30493_5_gram0_right_eq box30493_5_gram1_checked box30493_5_gram122_checked

def box30493_5 : CoherenceTree 12 := .box box30493_5_gram0

theorem box30493_5_checked : box30493_5.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30493_5_gram0)
    box30493_5_start_eq box30493_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
