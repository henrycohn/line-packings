module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.box23860_19_gram88

/-! # Gram checks for row 23860 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_19_gram24 : Tree 12 := .split 1 0x9530 1 11 (80524082727970) box23860_19_gram25 box23860_19_gram32
private theorem box23860_19_gram24_checked : box23860_19_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram24_run box23860_19_gram24_left_eq box23860_19_gram24_right_eq box23860_19_gram25_checked box23860_19_gram32_checked

def box23860_19_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (186980824145202) box23860_19_gram7 box23860_19_gram24
private theorem box23860_19_gram6_checked : box23860_19_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram6_run box23860_19_gram6_left_eq box23860_19_gram6_right_eq box23860_19_gram7_checked box23860_19_gram24_checked

def box23860_19_gram41 : Tree 12 := .split 1 0x54b1 0 5 (186980824145202) box23860_19_gram42 box23860_19_gram51
private theorem box23860_19_gram41_checked : box23860_19_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram41_run box23860_19_gram41_left_eq box23860_19_gram41_right_eq box23860_19_gram42_checked box23860_19_gram51_checked

def box23860_19_gram5 : Tree 12 := .split 0 0x0 1 11 (91856635189411) box23860_19_gram6 box23860_19_gram41
private theorem box23860_19_gram5_checked : box23860_19_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram5_run box23860_19_gram5_left_eq box23860_19_gram5_right_eq box23860_19_gram6_checked box23860_19_gram41_checked

def box23860_19_gram3 : Tree 12 := .split 0 0x0 0 5 (166479406082563) box23860_19_gram4 box23860_19_gram5
private theorem box23860_19_gram3_checked : box23860_19_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram3_run box23860_19_gram3_left_eq box23860_19_gram3_right_eq box23860_19_gram4_checked box23860_19_gram5_checked

def box23860_19_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 1 11 (69191530266530) box23860_19_gram2 box23860_19_gram3
private theorem box23860_19_gram1_checked : box23860_19_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram1_run box23860_19_gram1_left_eq box23860_19_gram1_right_eq box23860_19_gram2_checked box23860_19_gram3_checked

def box23860_19_gram67 : Tree 12 := .split 0 0x0 0 5 (166479406082563) box23860_19_gram68 box23860_19_gram69
private theorem box23860_19_gram67_checked : box23860_19_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram66_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram67_run box23860_19_gram67_left_eq box23860_19_gram67_right_eq box23860_19_gram68_checked box23860_19_gram69_checked

def box23860_19_gram66 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (159851949958056) box23860_19_gram67 box23860_19_gram88
private theorem box23860_19_gram66_checked : box23860_19_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram66_run box23860_19_gram66_left_eq box23860_19_gram66_right_eq box23860_19_gram67_checked box23860_19_gram88_checked

def box23860_19_gram0 : Tree 12 := .split 2 0x21532130 1 11 (114521740112293) box23860_19_gram1 box23860_19_gram66
private theorem box23860_19_gram0_checked : box23860_19_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_start = true :=
  Tree.checkToFrom_split_eq box23860_19_gram0_run box23860_19_gram0_left_eq box23860_19_gram0_right_eq box23860_19_gram1_checked box23860_19_gram66_checked

def box23860_19 : CoherenceTree 12 := .box box23860_19_gram0

theorem box23860_19_checked : box23860_19.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (207297524254374, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (207297524254374, 207482242207841)) (t := box23860_19_gram0)
    box23860_19_start_eq box23860_19_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
