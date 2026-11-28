module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.box11439_5_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.box11439_5_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.box11439_5_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.box11439_5_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.box11439_5_gram58

/-! # Gram checks for row 11439 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_5_gram12 : Tree 12 := .split 0 0x0 0 5 (65738790323292) box11439_5_gram13 box11439_5_gram14
private theorem box11439_5_gram12_checked : box11439_5_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram12_run box11439_5_gram12_left_eq box11439_5_gram12_right_eq box11439_5_gram13_checked box11439_5_gram14_checked

def box11439_5_gram2 : Tree 12 := .split 0 0x0 3 5 (-103536750626720) box11439_5_gram3 box11439_5_gram12
private theorem box11439_5_gram2_checked : box11439_5_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram2_run box11439_5_gram2_left_eq box11439_5_gram2_right_eq box11439_5_gram3_checked box11439_5_gram12_checked

def box11439_5_gram1 : Tree 12 := .split 0 0x0 3 10 (-112494026408898) box11439_5_gram2 box11439_5_gram39
private theorem box11439_5_gram1_checked : box11439_5_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram1_run box11439_5_gram1_left_eq box11439_5_gram1_right_eq box11439_5_gram2_checked box11439_5_gram39_checked

def box11439_5_gram0 : Tree 12 := .split 4 0x2130425363723270 0 5 (112494026408898) box11439_5_gram1 box11439_5_gram58
private theorem box11439_5_gram0_checked : box11439_5_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_start = true :=
  Tree.checkToFrom_split_eq box11439_5_gram0_run box11439_5_gram0_left_eq box11439_5_gram0_right_eq box11439_5_gram1_checked box11439_5_gram58_checked

def box11439_5 : CoherenceTree 12 := .box box11439_5_gram0

theorem box11439_5_checked : box11439_5.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11439_5_gram0)
    box11439_5_start_eq box11439_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
