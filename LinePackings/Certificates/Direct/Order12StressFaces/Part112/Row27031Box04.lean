module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram222
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram297
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram350
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram411
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.box27031_4_gram450

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_4_gram2 : Tree 12 := .split 0 0x0 0 7 (111770001300543) box27031_4_gram3 box27031_4_gram74
private theorem box27031_4_gram2_checked : box27031_4_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram2_run box27031_4_gram2_left_eq box27031_4_gram2_right_eq box27031_4_gram3_checked box27031_4_gram74_checked

def box27031_4_gram221 : Tree 12 := .split 1 0x7320 4 7 (-111770001300544) box27031_4_gram222 box27031_4_gram297
private theorem box27031_4_gram221_checked : box27031_4_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram131_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram221_run box27031_4_gram221_left_eq box27031_4_gram221_right_eq box27031_4_gram222_checked box27031_4_gram297_checked

def box27031_4_gram131 : Tree 12 := .split 0 0x0 0 7 (111770001300543) box27031_4_gram132 box27031_4_gram221
private theorem box27031_4_gram131_checked : box27031_4_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram131_run box27031_4_gram131_left_eq box27031_4_gram131_right_eq box27031_4_gram132_checked box27031_4_gram221_checked

def box27031_4_gram1 : Tree 12 := .split 0 0x0 0 10 (-110635304775611) box27031_4_gram2 box27031_4_gram131
private theorem box27031_4_gram1_checked : box27031_4_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram1_run box27031_4_gram1_left_eq box27031_4_gram1_right_eq box27031_4_gram2_checked box27031_4_gram131_checked

def box27031_4_gram349 : Tree 12 := .split 0 0x0 4 7 (-111770001300544) box27031_4_gram350 box27031_4_gram411
private theorem box27031_4_gram349_checked : box27031_4_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram348_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram349_run box27031_4_gram349_left_eq box27031_4_gram349_right_eq box27031_4_gram350_checked box27031_4_gram411_checked

def box27031_4_gram348 : Tree 12 := .split 0 0x0 0 10 (79364211019521) box27031_4_gram349 box27031_4_gram450
private theorem box27031_4_gram348_checked : box27031_4_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram348_run box27031_4_gram348_left_eq box27031_4_gram348_right_eq box27031_4_gram349_checked box27031_4_gram450_checked

def box27031_4_gram0 : Tree 12 := .split 7 0x2130421032102130321021303210 0 10 (-15635546878045) box27031_4_gram1 box27031_4_gram348
private theorem box27031_4_gram0_checked : box27031_4_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_start = true :=
  Tree.checkToFrom_split_eq box27031_4_gram0_run box27031_4_gram0_left_eq box27031_4_gram0_right_eq box27031_4_gram1_checked box27031_4_gram348_checked

def box27031_4 : CoherenceTree 12 := .box box27031_4_gram0

theorem box27031_4_checked : box27031_4.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27031_4_gram0)
    box27031_4_start_eq box27031_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
