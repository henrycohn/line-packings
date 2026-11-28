module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.box11439_4_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.box11439_4_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.box11439_4_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.box11439_4_gram58

/-! # Gram checks for row 11439 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_4_gram2 : Tree 12 := .split 0 0x0 3 5 (-103692110081250) box11439_4_gram3 box11439_4_gram12
private theorem box11439_4_gram2_checked : box11439_4_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram2_run box11439_4_gram2_left_eq box11439_4_gram2_right_eq box11439_4_gram3_checked box11439_4_gram12_checked

def box11439_4_gram1 : Tree 12 := .split 0 0x0 3 10 (-111770001300544) box11439_4_gram2 box11439_4_gram37
private theorem box11439_4_gram1_checked : box11439_4_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram1_run box11439_4_gram1_left_eq box11439_4_gram1_right_eq box11439_4_gram2_checked box11439_4_gram37_checked

def box11439_4_gram0 : Tree 12 := .split 6 0x213042536372617240313270 0 5 (111770001300543) box11439_4_gram1 box11439_4_gram58
private theorem box11439_4_gram0_checked : box11439_4_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_start = true :=
  Tree.checkToFrom_split_eq box11439_4_gram0_run box11439_4_gram0_left_eq box11439_4_gram0_right_eq box11439_4_gram1_checked box11439_4_gram58_checked

def box11439_4 : CoherenceTree 12 := .box box11439_4_gram0

theorem box11439_4_checked : box11439_4.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11439_4_gram0)
    box11439_4_start_eq box11439_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
