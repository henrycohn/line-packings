module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.box27034_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.box27034_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.box27034_15_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.box27034_15_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.box27034_15_gram256
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.box27034_15_gram333
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.box27034_15_gram400

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_15_gram9 : Tree 12 := .split 0 0x0 4 6 (-119787614801521) box27034_15_gram10 box27034_15_gram89
private theorem box27034_15_gram9_checked : box27034_15_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram9_run box27034_15_gram9_left_eq box27034_15_gram9_right_eq box27034_15_gram10_checked box27034_15_gram89_checked

def box27034_15_gram1 : Tree 12 := .split 0 0x0 0 11 (-68403194650733) box27034_15_gram2 box27034_15_gram9
private theorem box27034_15_gram1_checked : box27034_15_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram1_run box27034_15_gram1_left_eq box27034_15_gram1_right_eq box27034_15_gram2_checked box27034_15_gram9_checked

def box27034_15_gram255 : Tree 12 := .split 1 0x6120 4 6 (-119787614801521) box27034_15_gram256 box27034_15_gram333
private theorem box27034_15_gram255_checked : box27034_15_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram153_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram255_run box27034_15_gram255_left_eq box27034_15_gram255_right_eq box27034_15_gram256_checked box27034_15_gram333_checked

def box27034_15_gram153 : Tree 12 := .split 0 0x0 0 6 (119787614801520) box27034_15_gram154 box27034_15_gram255
private theorem box27034_15_gram153_checked : box27034_15_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram152_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram153_run box27034_15_gram153_left_eq box27034_15_gram153_right_eq box27034_15_gram154_checked box27034_15_gram255_checked

def box27034_15_gram152 : Tree 12 := .split 0 0x0 0 11 (116998173549381) box27034_15_gram153 box27034_15_gram400
private theorem box27034_15_gram152_checked : box27034_15_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram152_run box27034_15_gram152_left_eq box27034_15_gram152_right_eq box27034_15_gram153_checked box27034_15_gram400_checked

def box27034_15_gram0 : Tree 12 := .split 8 0x4210321021303210213032102130b051 0 11 (24297489449324) box27034_15_gram1 box27034_15_gram152
private theorem box27034_15_gram0_checked : box27034_15_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_start = true :=
  Tree.checkToFrom_split_eq box27034_15_gram0_run box27034_15_gram0_left_eq box27034_15_gram0_right_eq box27034_15_gram1_checked box27034_15_gram152_checked

def box27034_15 : CoherenceTree 12 := .box box27034_15_gram0

theorem box27034_15_checked : box27034_15.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27034_15_gram0)
    box27034_15_start_eq box27034_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
