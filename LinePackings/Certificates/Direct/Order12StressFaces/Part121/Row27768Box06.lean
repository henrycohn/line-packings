module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.box27768_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.box27768_6_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.box27768_6_gram40

/-! # Gram checks for row 27768 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_6_gram1 : Tree 12 := .split 0 0x0 1 2 (85889272239705) box27768_6_gram2 box27768_6_gram29
private theorem box27768_6_gram1_checked : box27768_6_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram1_run box27768_6_gram1_left_eq box27768_6_gram1_right_eq box27768_6_gram2_checked box27768_6_gram29_checked

def box27768_6_gram0 : Tree 12 := .split 5 0x213087a175a192403210 0 5 (115447380884958) box27768_6_gram1 box27768_6_gram40
private theorem box27768_6_gram0_checked : box27768_6_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_start = true :=
  Tree.checkToFrom_split_eq box27768_6_gram0_run box27768_6_gram0_left_eq box27768_6_gram0_right_eq box27768_6_gram1_checked box27768_6_gram40_checked

def box27768_6 : CoherenceTree 12 := .box box27768_6_gram0

theorem box27768_6_checked : box27768_6.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27768_6_gram0)
    box27768_6_start_eq box27768_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
