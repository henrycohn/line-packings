module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram218
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram291
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram409
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.box27031_5_gram448

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_5_gram2 : Tree 12 := .split 0 0x0 0 7 (112494026408898) box27031_5_gram3 box27031_5_gram70
private theorem box27031_5_gram2_checked : box27031_5_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram2_run box27031_5_gram2_left_eq box27031_5_gram2_right_eq box27031_5_gram3_checked box27031_5_gram70_checked

def box27031_5_gram217 : Tree 12 := .split 1 0x7320 4 7 (-112494026408898) box27031_5_gram218 box27031_5_gram291
private theorem box27031_5_gram217_checked : box27031_5_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram127_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram217_run box27031_5_gram217_left_eq box27031_5_gram217_right_eq box27031_5_gram218_checked box27031_5_gram291_checked

def box27031_5_gram127 : Tree 12 := .split 0 0x0 0 7 (112494026408898) box27031_5_gram128 box27031_5_gram217
private theorem box27031_5_gram127_checked : box27031_5_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram127_run box27031_5_gram127_left_eq box27031_5_gram127_right_eq box27031_5_gram128_checked box27031_5_gram217_checked

def box27031_5_gram1 : Tree 12 := .split 0 0x0 0 10 (-111202237507849) box27031_5_gram2 box27031_5_gram127
private theorem box27031_5_gram1_checked : box27031_5_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram1_run box27031_5_gram1_left_eq box27031_5_gram1_right_eq box27031_5_gram2_checked box27031_5_gram127_checked

def box27031_5_gram345 : Tree 12 := .split 0 0x0 4 7 (-112494026408898) box27031_5_gram346 box27031_5_gram409
private theorem box27031_5_gram345_checked : box27031_5_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram344_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram345_run box27031_5_gram345_left_eq box27031_5_gram345_right_eq box27031_5_gram346_checked box27031_5_gram409_checked

def box27031_5_gram344 : Tree 12 := .split 0 0x0 0 10 (78402284636675) box27031_5_gram345 box27031_5_gram448
private theorem box27031_5_gram344_checked : box27031_5_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram344_run box27031_5_gram344_left_eq box27031_5_gram344_right_eq box27031_5_gram345_checked box27031_5_gram448_checked

def box27031_5_gram0 : Tree 12 := .split 7 0x423021303210213032102130a083 0 10 (-16399976435587) box27031_5_gram1 box27031_5_gram344
private theorem box27031_5_gram0_checked : box27031_5_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_start = true :=
  Tree.checkToFrom_split_eq box27031_5_gram0_run box27031_5_gram0_left_eq box27031_5_gram0_right_eq box27031_5_gram1_checked box27031_5_gram344_checked

def box27031_5 : CoherenceTree 12 := .box box27031_5_gram0

theorem box27031_5_checked : box27031_5.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27031_5_gram0)
    box27031_5_start_eq box27031_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
