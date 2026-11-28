module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram202
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram331
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.box27034_5_gram404

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_5_gram7 : Tree 12 := .split 0 0x0 4 6 (-112494026408898) box27034_5_gram8 box27034_5_gram71
private theorem box27034_5_gram7_checked : box27034_5_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram7_run box27034_5_gram7_left_eq box27034_5_gram7_right_eq box27034_5_gram8_checked box27034_5_gram71_checked

def box27034_5_gram1 : Tree 12 := .split 0 0x0 0 11 (-78402284636676) box27034_5_gram2 box27034_5_gram7
private theorem box27034_5_gram1_checked : box27034_5_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram1_run box27034_5_gram1_left_eq box27034_5_gram1_right_eq box27034_5_gram2_checked box27034_5_gram7_checked

def box27034_5_gram201 : Tree 12 := .split 1 0x6120 4 6 (-112494026408898) box27034_5_gram202 box27034_5_gram277
private theorem box27034_5_gram201_checked : box27034_5_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram201_run box27034_5_gram201_left_eq box27034_5_gram201_right_eq box27034_5_gram202_checked box27034_5_gram277_checked

def box27034_5_gram111 : Tree 12 := .split 0 0x0 0 6 (112494026408898) box27034_5_gram112 box27034_5_gram201
private theorem box27034_5_gram111_checked : box27034_5_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram110_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram111_run box27034_5_gram111_left_eq box27034_5_gram111_right_eq box27034_5_gram112_checked box27034_5_gram201_checked

def box27034_5_gram330 : Tree 12 := .split 0 0x0 0 6 (112494026408898) box27034_5_gram331 box27034_5_gram404
private theorem box27034_5_gram330_checked : box27034_5_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram110_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram330_run box27034_5_gram330_left_eq box27034_5_gram330_right_eq box27034_5_gram331_checked box27034_5_gram404_checked

def box27034_5_gram110 : Tree 12 := .split 0 0x0 0 11 (111202237507848) box27034_5_gram111 box27034_5_gram330
private theorem box27034_5_gram110_checked : box27034_5_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram110_run box27034_5_gram110_left_eq box27034_5_gram110_right_eq box27034_5_gram111_checked box27034_5_gram330_checked

def box27034_5_gram0 : Tree 12 := .split 11 0x213032104230213032102130321021303210b0512130 0 11 (16399976435586) box27034_5_gram1 box27034_5_gram110
private theorem box27034_5_gram0_checked : box27034_5_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_start = true :=
  Tree.checkToFrom_split_eq box27034_5_gram0_run box27034_5_gram0_left_eq box27034_5_gram0_right_eq box27034_5_gram1_checked box27034_5_gram110_checked

def box27034_5 : CoherenceTree 12 := .box box27034_5_gram0

theorem box27034_5_checked : box27034_5.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27034_5_gram0)
    box27034_5_start_eq box27034_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
