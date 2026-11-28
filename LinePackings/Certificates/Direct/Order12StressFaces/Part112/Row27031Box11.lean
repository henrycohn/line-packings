module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram358
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram435
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.box27031_11_gram490

/-! # Gram checks for row 27031 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_11_gram2 : Tree 12 := .split 0 0x0 0 7 (116858542213402) box27031_11_gram3 box27031_11_gram60
private theorem box27031_11_gram2_checked : box27031_11_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram2_run box27031_11_gram2_left_eq box27031_11_gram2_right_eq box27031_11_gram3_checked box27031_11_gram60_checked

def box27031_11_gram211 : Tree 12 := .split 1 0x7320 4 7 (-116858542213403) box27031_11_gram212 box27031_11_gram289
private theorem box27031_11_gram211_checked : box27031_11_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram211_run box27031_11_gram211_left_eq box27031_11_gram211_right_eq box27031_11_gram212_checked box27031_11_gram289_checked

def box27031_11_gram111 : Tree 12 := .split 0 0x0 0 7 (116858542213402) box27031_11_gram112 box27031_11_gram211
private theorem box27031_11_gram111_checked : box27031_11_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram111_run box27031_11_gram111_left_eq box27031_11_gram111_right_eq box27031_11_gram112_checked box27031_11_gram211_checked

def box27031_11_gram1 : Tree 12 := .split 0 0x0 0 10 (-114652071974593) box27031_11_gram2 box27031_11_gram111
private theorem box27031_11_gram1_checked : box27031_11_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram1_run box27031_11_gram1_left_eq box27031_11_gram1_right_eq box27031_11_gram2_checked box27031_11_gram111_checked

def box27031_11_gram357 : Tree 12 := .split 0 0x0 4 7 (-116858542213403) box27031_11_gram358 box27031_11_gram435
private theorem box27031_11_gram357_checked : box27031_11_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram357_run box27031_11_gram357_left_eq box27031_11_gram357_right_eq box27031_11_gram358_checked box27031_11_gram435_checked

def box27031_11_gram356 : Tree 12 := .split 0 0x0 0 10 (72486012119635) box27031_11_gram357 box27031_11_gram490
private theorem box27031_11_gram356_checked : box27031_11_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram356_run box27031_11_gram356_left_eq box27031_11_gram356_right_eq box27031_11_gram357_checked box27031_11_gram490_checked

def box27031_11_gram0 : Tree 12 := .split 8 0x4230213032102130321021303210a083 0 10 (-21083029927479) box27031_11_gram1 box27031_11_gram356
private theorem box27031_11_gram0_checked : box27031_11_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_start = true :=
  Tree.checkToFrom_split_eq box27031_11_gram0_run box27031_11_gram0_left_eq box27031_11_gram0_right_eq box27031_11_gram1_checked box27031_11_gram356_checked

def box27031_11 : CoherenceTree 12 := .box box27031_11_gram0

theorem box27031_11_checked : box27031_11.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27031_11_gram0)
    box27031_11_start_eq box27031_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
