module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.box27924_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.box27924_5_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.box27924_5_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.box27924_5_gram46

/-! # Gram checks for row 27924 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_5_gram17 : Tree 12 := .split 0 0x0 1 7 (-65738790323292) box27924_5_gram18 box27924_5_gram43
private theorem box27924_5_gram17_checked : box27924_5_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram17_run box27924_5_gram17_left_eq box27924_5_gram17_right_eq box27924_5_gram18_checked box27924_5_gram43_checked

def box27924_5_gram16 : Tree 12 := .split 0 0x0 3 7 (96602344186542) box27924_5_gram17 box27924_5_gram46
private theorem box27924_5_gram16_checked : box27924_5_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram16_run box27924_5_gram16_left_eq box27924_5_gram16_right_eq box27924_5_gram17_checked box27924_5_gram46_checked

def box27924_5_gram0 : Tree 12 := .split 5 0x3210a0412150a184b093 1 7 (-112494026408898) box27924_5_gram1 box27924_5_gram16
private theorem box27924_5_gram0_checked : box27924_5_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_start = true :=
  Tree.checkToFrom_split_eq box27924_5_gram0_run box27924_5_gram0_left_eq box27924_5_gram0_right_eq box27924_5_gram1_checked box27924_5_gram16_checked

def box27924_5 : CoherenceTree 12 := .box box27924_5_gram0

theorem box27924_5_checked : box27924_5.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27924_5_gram0)
    box27924_5_start_eq box27924_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
