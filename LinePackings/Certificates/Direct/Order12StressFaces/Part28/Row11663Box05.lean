module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.box11663_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.box11663_5_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.box11663_5_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.box11663_5_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.box11663_5_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.box11663_5_gram108

/-! # Gram checks for row 11663 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_5_gram54 : Tree 12 := .split 0 0x0 3 11 (65738790323292) box11663_5_gram55 box11663_5_gram68
private theorem box11663_5_gram54_checked : box11663_5_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram54_run box11663_5_gram54_left_eq box11663_5_gram54_right_eq box11663_5_gram55_checked box11663_5_gram68_checked

def box11663_5_gram53 : Tree 12 := .split 0 0x0 0 11 (130775167587075) box11663_5_gram54 box11663_5_gram91
private theorem box11663_5_gram53_checked : box11663_5_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram53_run box11663_5_gram53_left_eq box11663_5_gram53_right_eq box11663_5_gram54_checked box11663_5_gram91_checked

def box11663_5_gram33 : Tree 12 := .split 0 0x0 8 11 (-112494026408898) box11663_5_gram34 box11663_5_gram53
private theorem box11663_5_gram33_checked : box11663_5_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram33_run box11663_5_gram33_left_eq box11663_5_gram33_right_eq box11663_5_gram34_checked box11663_5_gram53_checked

def box11663_5_gram32 : Tree 12 := .split 0 0x0 3 11 (112494026408898) box11663_5_gram33 box11663_5_gram108
private theorem box11663_5_gram32_checked : box11663_5_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram32_run box11663_5_gram32_left_eq box11663_5_gram32_right_eq box11663_5_gram33_checked box11663_5_gram108_checked

def box11663_5_gram0 : Tree 12 := .split 9 0x6032a49595a4b2637263b063904140313260 0 11 (55545836594040) box11663_5_gram1 box11663_5_gram32
private theorem box11663_5_gram0_checked : box11663_5_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_start = true :=
  Tree.checkToFrom_split_eq box11663_5_gram0_run box11663_5_gram0_left_eq box11663_5_gram0_right_eq box11663_5_gram1_checked box11663_5_gram32_checked

def box11663_5 : CoherenceTree 12 := .box box11663_5_gram0

theorem box11663_5_checked : box11663_5.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11663_5_gram0)
    box11663_5_start_eq box11663_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
