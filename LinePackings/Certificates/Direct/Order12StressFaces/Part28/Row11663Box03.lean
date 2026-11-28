module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.box11663_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.box11663_3_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.box11663_3_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.box11663_3_gram100

/-! # Gram checks for row 11663 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_3_gram33 : Tree 12 := .split 0 0x0 8 11 (-111046945961444) box11663_3_gram34 box11663_3_gram53
private theorem box11663_3_gram33_checked : box11663_3_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram33_run box11663_3_gram33_left_eq box11663_3_gram33_right_eq box11663_3_gram34_checked box11663_3_gram53_checked

def box11663_3_gram32 : Tree 12 := .split 0 0x0 3 11 (111046945961443) box11663_3_gram33 box11663_3_gram100
private theorem box11663_3_gram32_checked : box11663_3_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram32_run box11663_3_gram32_left_eq box11663_3_gram32_right_eq box11663_3_gram33_checked box11663_3_gram100_checked

def box11663_3_gram0 : Tree 12 := .split 10 0x95a460323260a495b263b0636032904140313260 0 11 (51961886253140) box11663_3_gram1 box11663_3_gram32
private theorem box11663_3_gram0_checked : box11663_3_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_start = true :=
  Tree.checkToFrom_split_eq box11663_3_gram0_run box11663_3_gram0_left_eq box11663_3_gram0_right_eq box11663_3_gram1_checked box11663_3_gram32_checked

def box11663_3 : CoherenceTree 12 := .box box11663_3_gram0

theorem box11663_3_checked : box11663_3.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11663_3_gram0)
    box11663_3_start_eq box11663_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
