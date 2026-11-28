module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.box23860_18_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.box23860_18_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.box23860_18_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.box23860_18_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.box23860_18_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.box23860_18_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.box23860_18_gram62

/-! # Gram checks for row 23860 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_18_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (186786853439995) box23860_18_gram7 box23860_18_gram22
private theorem box23860_18_gram6_checked : box23860_18_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram6_run box23860_18_gram6_left_eq box23860_18_gram6_right_eq box23860_18_gram7_checked box23860_18_gram22_checked

def box23860_18_gram37 : Tree 12 := .split 1 0x54b1 0 5 (186786853439995) box23860_18_gram38 box23860_18_gram47
private theorem box23860_18_gram37_checked : box23860_18_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram37_run box23860_18_gram37_left_eq box23860_18_gram37_right_eq box23860_18_gram38_checked box23860_18_gram47_checked

def box23860_18_gram5 : Tree 12 := .split 0 0x0 1 11 (91685914883365) box23860_18_gram6 box23860_18_gram37
private theorem box23860_18_gram5_checked : box23860_18_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram5_run box23860_18_gram5_left_eq box23860_18_gram5_right_eq box23860_18_gram6_checked box23860_18_gram37_checked

def box23860_18_gram3 : Tree 12 := .split 0 0x0 0 5 (166276182625617) box23860_18_gram4 box23860_18_gram5
private theorem box23860_18_gram3_checked : box23860_18_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram3_run box23860_18_gram3_left_eq box23860_18_gram3_right_eq box23860_18_gram4_checked box23860_18_gram5_checked

def box23860_18_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 1 11 (68896412209548) box23860_18_gram2 box23860_18_gram3
private theorem box23860_18_gram1_checked : box23860_18_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram1_run box23860_18_gram1_left_eq box23860_18_gram1_right_eq box23860_18_gram2_checked box23860_18_gram3_checked

def box23860_18_gram0 : Tree 12 := .split 4 0x2153213032102153 1 11 (114475417557182) box23860_18_gram1 box23860_18_gram62
private theorem box23860_18_gram0_checked : box23860_18_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_start = true :=
  Tree.checkToFrom_split_eq box23860_18_gram0_run box23860_18_gram0_left_eq box23860_18_gram0_right_eq box23860_18_gram1_checked box23860_18_gram62_checked

def box23860_18 : CoherenceTree 12 := .box box23860_18_gram0

theorem box23860_18_checked : box23860_18.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (207112806300908, 207297524254374) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207297524254374)) (t := box23860_18_gram0)
    box23860_18_start_eq box23860_18_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
