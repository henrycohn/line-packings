module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.box11663_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.box11663_2_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.box11663_2_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.box11663_2_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.box11663_2_gram94

/-! # Gram checks for row 11663 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_2_gram53 : Tree 12 := .split 0 0x0 0 11 (127553589530170) box11663_2_gram54 box11663_2_gram81
private theorem box11663_2_gram53_checked : box11663_2_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram53_run box11663_2_gram53_left_eq box11663_2_gram53_right_eq box11663_2_gram54_checked box11663_2_gram81_checked

def box11663_2_gram33 : Tree 12 := .split 0 0x0 8 11 (-110324860391599) box11663_2_gram34 box11663_2_gram53
private theorem box11663_2_gram33_checked : box11663_2_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram33_run box11663_2_gram33_left_eq box11663_2_gram33_right_eq box11663_2_gram34_checked box11663_2_gram53_checked

def box11663_2_gram32 : Tree 12 := .split 0 0x0 3 11 (110324860391599) box11663_2_gram33 box11663_2_gram94
private theorem box11663_2_gram32_checked : box11663_2_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram32_run box11663_2_gram32_left_eq box11663_2_gram32_right_eq box11663_2_gram33_checked box11663_2_gram94_checked

def box11663_2_gram0 : Tree 12 := .split 9 0x95a460323260a495b2637263b06390414031 0 11 (50210988201028) box11663_2_gram1 box11663_2_gram32
private theorem box11663_2_gram0_checked : box11663_2_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_start = true :=
  Tree.checkToFrom_split_eq box11663_2_gram0_run box11663_2_gram0_left_eq box11663_2_gram0_right_eq box11663_2_gram1_checked box11663_2_gram32_checked

def box11663_2 : CoherenceTree 12 := .box box11663_2_gram0

theorem box11663_2_checked : box11663_2.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11663_2_gram0)
    box11663_2_start_eq box11663_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
