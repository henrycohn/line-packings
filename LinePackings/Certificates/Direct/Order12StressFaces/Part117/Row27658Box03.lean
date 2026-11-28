module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.box27658_3_gram116

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_3_gram24 : Tree 12 := .split 1 0x5471 0 7 (87492275760242) box27658_3_gram25 box27658_3_gram44
private theorem box27658_3_gram24_checked : box27658_3_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram24_run box27658_3_gram24_left_eq box27658_3_gram24_right_eq box27658_3_gram25_checked box27658_3_gram44_checked

def box27658_3_gram18 : Tree 12 := .split 2 0x80717130 1 7 (-128061894460295) box27658_3_gram19 box27658_3_gram24
private theorem box27658_3_gram18_checked : box27658_3_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram18_run box27658_3_gram18_left_eq box27658_3_gram18_right_eq box27658_3_gram19_checked box27658_3_gram24_checked

def box27658_3_gram2 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27658_3_gram3 box27658_3_gram18
private theorem box27658_3_gram2_checked : box27658_3_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram2_run box27658_3_gram2_left_eq box27658_3_gram2_right_eq box27658_3_gram3_checked box27658_3_gram18_checked

def box27658_3_gram62 : Tree 12 := .split 0 0x0 1 7 (-82090393066412) box27658_3_gram63 box27658_3_gram84
private theorem box27658_3_gram62_checked : box27658_3_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram62_run box27658_3_gram62_left_eq box27658_3_gram62_right_eq box27658_3_gram63_checked box27658_3_gram84_checked

def box27658_3_gram54 : Tree 12 := .split 2 0x85415471 0 7 (87492275760242) box27658_3_gram55 box27658_3_gram62
private theorem box27658_3_gram54_checked : box27658_3_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram53_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram54_run box27658_3_gram54_left_eq box27658_3_gram54_right_eq box27658_3_gram55_checked box27658_3_gram62_checked

def box27658_3_gram53 : Tree 12 := .split 0 0x0 1 7 (-60336350429822) box27658_3_gram54 box27658_3_gram93
private theorem box27658_3_gram53_checked : box27658_3_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram51_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram53_run box27658_3_gram53_left_eq box27658_3_gram53_right_eq box27658_3_gram54_checked box27658_3_gram93_checked

def box27658_3_gram51 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27658_3_gram52 box27658_3_gram53
private theorem box27658_3_gram51_checked : box27658_3_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram51_run box27658_3_gram51_left_eq box27658_3_gram51_right_eq box27658_3_gram52_checked box27658_3_gram53_checked

def box27658_3_gram1 : Tree 12 := .split 0 0x0 1 7 (-103844435703002) box27658_3_gram2 box27658_3_gram51
private theorem box27658_3_gram1_checked : box27658_3_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram1_run box27658_3_gram1_left_eq box27658_3_gram1_right_eq box27658_3_gram2_checked box27658_3_gram51_checked

def box27658_3_gram94 : Tree 12 := .split 0 0x0 1 7 (-77195144695124) box27658_3_gram95 box27658_3_gram116
private theorem box27658_3_gram94_checked : box27658_3_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram94_run box27658_3_gram94_left_eq box27658_3_gram94_right_eq box27658_3_gram95_checked box27658_3_gram116_checked

def box27658_3_gram0 : Tree 12 := .split 5 0x32102150b18476536152 0 7 (111046945961443) box27658_3_gram1 box27658_3_gram94
private theorem box27658_3_gram0_checked : box27658_3_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_start = true :=
  Tree.checkToFrom_split_eq box27658_3_gram0_run box27658_3_gram0_left_eq box27658_3_gram0_right_eq box27658_3_gram1_checked box27658_3_gram94_checked

def box27658_3 : CoherenceTree 12 := .box box27658_3_gram0

theorem box27658_3_checked : box27658_3.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27658_3_gram0)
    box27658_3_start_eq box27658_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
