module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.box11663_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.box11663_4_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.box11663_4_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.box11663_4_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.box11663_4_gram100

/-! # Gram checks for row 11663 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_4_gram53 : Tree 12 := .split 0 0x0 0 11 (129687539653020) box11663_4_gram54 box11663_4_gram83
private theorem box11663_4_gram53_checked : box11663_4_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram53_run box11663_4_gram53_left_eq box11663_4_gram53_right_eq box11663_4_gram54_checked box11663_4_gram83_checked

def box11663_4_gram33 : Tree 12 := .split 0 0x0 8 11 (-111770001300544) box11663_4_gram34 box11663_4_gram53
private theorem box11663_4_gram33_checked : box11663_4_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram33_run box11663_4_gram33_left_eq box11663_4_gram33_right_eq box11663_4_gram34_checked box11663_4_gram53_checked

def box11663_4_gram32 : Tree 12 := .split 0 0x0 3 11 (111770001300543) box11663_4_gram33 box11663_4_gram100
private theorem box11663_4_gram32_checked : box11663_4_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram32_run box11663_4_gram32_left_eq box11663_4_gram32_right_eq box11663_4_gram33_checked box11663_4_gram100_checked

def box11663_4_gram0 : Tree 12 := .split 8 0x95a460323260b263b063603290414031 0 11 (53740016632864) box11663_4_gram1 box11663_4_gram32
private theorem box11663_4_gram0_checked : box11663_4_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_start = true :=
  Tree.checkToFrom_split_eq box11663_4_gram0_run box11663_4_gram0_left_eq box11663_4_gram0_right_eq box11663_4_gram1_checked box11663_4_gram32_checked

def box11663_4 : CoherenceTree 12 := .box box11663_4_gram0

theorem box11663_4_checked : box11663_4.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11663_4_gram0)
    box11663_4_start_eq box11663_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
