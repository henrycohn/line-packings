module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram293
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram358
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram431
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.box27031_8_gram472

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_8_gram2 : Tree 12 := .split 0 0x0 0 7 (114671920349500) box27031_8_gram3 box27031_8_gram66
private theorem box27031_8_gram2_checked : box27031_8_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram2_run box27031_8_gram2_left_eq box27031_8_gram2_right_eq box27031_8_gram3_checked box27031_8_gram66_checked

def box27031_8_gram213 : Tree 12 := .split 1 0x7320 4 7 (-114671920349500) box27031_8_gram214 box27031_8_gram293
private theorem box27031_8_gram213_checked : box27031_8_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram123_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram213_run box27031_8_gram213_left_eq box27031_8_gram213_right_eq box27031_8_gram214_checked box27031_8_gram293_checked

def box27031_8_gram123 : Tree 12 := .split 0 0x0 0 7 (114671920349500) box27031_8_gram124 box27031_8_gram213
private theorem box27031_8_gram123_checked : box27031_8_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram123_run box27031_8_gram123_left_eq box27031_8_gram123_right_eq box27031_8_gram124_checked box27031_8_gram213_checked

def box27031_8_gram1 : Tree 12 := .split 0 0x0 0 10 (-112916795758729) box27031_8_gram2 box27031_8_gram123
private theorem box27031_8_gram1_checked : box27031_8_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram1_run box27031_8_gram1_left_eq box27031_8_gram1_right_eq box27031_8_gram2_checked box27031_8_gram123_checked

def box27031_8_gram357 : Tree 12 := .split 0 0x0 4 7 (-114671920349500) box27031_8_gram358 box27031_8_gram431
private theorem box27031_8_gram357_checked : box27031_8_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram357_run box27031_8_gram357_left_eq box27031_8_gram357_right_eq box27031_8_gram358_checked box27031_8_gram431_checked

def box27031_8_gram356 : Tree 12 := .split 0 0x0 0 10 (75475225325629) box27031_8_gram357 box27031_8_gram472
private theorem box27031_8_gram356_checked : box27031_8_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram356_run box27031_8_gram356_left_eq box27031_8_gram356_right_eq box27031_8_gram357_checked box27031_8_gram472_checked

def box27031_8_gram0 : Tree 12 := .split 8 0x2130421032102130321021303210a083 0 10 (-18720785216550) box27031_8_gram1 box27031_8_gram356
private theorem box27031_8_gram0_checked : box27031_8_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_start = true :=
  Tree.checkToFrom_split_eq box27031_8_gram0_run box27031_8_gram0_left_eq box27031_8_gram0_right_eq box27031_8_gram1_checked box27031_8_gram356_checked

def box27031_8 : CoherenceTree 12 := .box box27031_8_gram0

theorem box27031_8_checked : box27031_8.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27031_8_gram0)
    box27031_8_start_eq box27031_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
