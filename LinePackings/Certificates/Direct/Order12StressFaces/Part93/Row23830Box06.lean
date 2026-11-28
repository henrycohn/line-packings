module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.box23830_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.box23830_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.box23830_6_gram38

/-! # Gram checks for row 23830 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_6_gram1 : Tree 12 := .split 14 0x50212130321021534251213032102153213032102153213032102153 1 11 (66565018421401) box23830_6_gram2 box23830_6_gram5
private theorem box23830_6_gram1_checked : box23830_6_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram1_run box23830_6_gram1_left_eq box23830_6_gram1_right_eq box23830_6_gram2_checked box23830_6_gram5_checked

def box23830_6_gram0 : Tree 12 := .split 8 0x80515021213032106194215343902130 1 11 (113065928756824) box23830_6_gram1 box23830_6_gram38
private theorem box23830_6_gram0_checked : box23830_6_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_start = true :=
  Tree.checkToFrom_split_eq box23830_6_gram0_run box23830_6_gram0_left_eq box23830_6_gram0_right_eq box23830_6_gram1_checked box23830_6_gram38_checked

def box23830_6 : CoherenceTree 12 := .box box23830_6_gram0

theorem box23830_6_checked : box23830_6.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23830_6_gram0)
    box23830_6_start_eq box23830_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
