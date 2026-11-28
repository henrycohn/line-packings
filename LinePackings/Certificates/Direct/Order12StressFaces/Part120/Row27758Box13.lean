module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.box27758_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.box27758_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.box27758_13_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.box27758_13_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.box27758_13_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.box27758_13_gram136

/-! # Gram checks for row 27758 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_13_gram1 : Tree 12 := .split 0 0x0 1 9 (132560542895746) box27758_13_gram2 box27758_13_gram11
private theorem box27758_13_gram1_checked : box27758_13_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram1_run box27758_13_gram1_left_eq box27758_13_gram1_right_eq box27758_13_gram2_checked box27758_13_gram11_checked

def box27758_13_gram41 : Tree 12 := .split 3 0x954090535091 4 6 (-76002818065445) box27758_13_gram42 box27758_13_gram65
private theorem box27758_13_gram41_checked : box27758_13_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram41_run box27758_13_gram41_left_eq box27758_13_gram41_right_eq box27758_13_gram42_checked box27758_13_gram65_checked

def box27758_13_gram102 : Tree 12 := .split 0 0x0 4 6 (-76002818065445) box27758_13_gram103 box27758_13_gram136
private theorem box27758_13_gram102_checked : box27758_13_gram102.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram102_run box27758_13_gram102_left_eq box27758_13_gram102_right_eq box27758_13_gram103_checked box27758_13_gram136_checked

def box27758_13_gram40 : Tree 12 := .split 0 0x0 1 9 (132560542895746) box27758_13_gram41 box27758_13_gram102
private theorem box27758_13_gram40_checked : box27758_13_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram40_run box27758_13_gram40_left_eq box27758_13_gram40_right_eq box27758_13_gram41_checked box27758_13_gram102_checked

def box27758_13_gram0 : Tree 12 := .split 4 0xb398978491538531 4 6 (-120321873988821) box27758_13_gram1 box27758_13_gram40
private theorem box27758_13_gram0_checked : box27758_13_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_start = true :=
  Tree.checkToFrom_split_eq box27758_13_gram0_run box27758_13_gram0_left_eq box27758_13_gram0_right_eq box27758_13_gram1_checked box27758_13_gram40_checked

def box27758_13 : CoherenceTree 12 := .box box27758_13_gram0

theorem box27758_13_checked : box27758_13.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27758_13_gram0)
    box27758_13_start_eq box27758_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
