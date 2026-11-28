module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.box30654_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.box30654_5_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.box30654_5_gram52

/-! # Gram checks for row 30654 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_5_gram1 : Tree 12 := .split 0 0x0 6 8 (-112494026408898) box30654_5_gram2 box30654_5_gram11
private theorem box30654_5_gram1_checked : box30654_5_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram1_run box30654_5_gram1_left_eq box30654_5_gram1_right_eq box30654_5_gram2_checked box30654_5_gram11_checked

def box30654_5_gram0 : Tree 12 := .split 1 0xa384 6 7 (112494026408898) box30654_5_gram1 box30654_5_gram52
private theorem box30654_5_gram0_checked : box30654_5_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_start = true :=
  Tree.checkToFrom_split_eq box30654_5_gram0_run box30654_5_gram0_left_eq box30654_5_gram0_right_eq box30654_5_gram1_checked box30654_5_gram52_checked

def box30654_5 : CoherenceTree 12 := .box box30654_5_gram0

theorem box30654_5_checked : box30654_5.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30654_5_gram0)
    box30654_5_start_eq box30654_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
