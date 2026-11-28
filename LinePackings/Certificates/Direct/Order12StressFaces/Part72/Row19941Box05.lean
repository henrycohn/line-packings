module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.box19941_5_gram154

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_5_gram18 : Tree 12 := .split 0 0x0 4 11 (63442039038289) box19941_5_gram19 box19941_5_gram56
private theorem box19941_5_gram18_checked : box19941_5_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram18_run box19941_5_gram18_left_eq box19941_5_gram18_right_eq box19941_5_gram19_checked box19941_5_gram56_checked

def box19941_5_gram4 : Tree 12 := .split 0 0x0 3 11 (-157744806918971) box19941_5_gram5 box19941_5_gram18
private theorem box19941_5_gram4_checked : box19941_5_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram4_run box19941_5_gram4_left_eq box19941_5_gram4_right_eq box19941_5_gram5_checked box19941_5_gram18_checked

def box19941_5_gram67 : Tree 12 := .split 1 0xb731 4 11 (63442039038289) box19941_5_gram68 box19941_5_gram93
private theorem box19941_5_gram67_checked : box19941_5_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram67_run box19941_5_gram67_left_eq box19941_5_gram67_right_eq box19941_5_gram68_checked box19941_5_gram93_checked

def box19941_5_gram3 : Tree 12 := .split 0 0x0 1 11 (63442039038289) box19941_5_gram4 box19941_5_gram67
private theorem box19941_5_gram3_checked : box19941_5_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram3_run box19941_5_gram3_left_eq box19941_5_gram3_right_eq box19941_5_gram4_checked box19941_5_gram67_checked

def box19941_5_gram2 : Tree 12 := .split 1 0x93b8 4 11 (110593422978630) box19941_5_gram3 box19941_5_gram98
private theorem box19941_5_gram2_checked : box19941_5_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram2_run box19941_5_gram2_left_eq box19941_5_gram2_right_eq box19941_5_gram3_checked box19941_5_gram98_checked

def box19941_5_gram1 : Tree 12 := .split 23 0x65326320605275326032502182302130321021532130421032107253215321303210215321303210215321303210 3 11 (-110593422978630) box19941_5_gram2 box19941_5_gram117
private theorem box19941_5_gram1_checked : box19941_5_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram1_run box19941_5_gram1_left_eq box19941_5_gram1_right_eq box19941_5_gram2_checked box19941_5_gram117_checked

def box19941_5_gram0 : Tree 12 := .split 25 0x6571612060526032502121303210615321532130321021532130321021532130321021532130321021533251753121303210 1 11 (110593422978630) box19941_5_gram1 box19941_5_gram154
private theorem box19941_5_gram0_checked : box19941_5_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_start = true :=
  Tree.checkToFrom_split_eq box19941_5_gram0_run box19941_5_gram0_left_eq box19941_5_gram0_right_eq box19941_5_gram1_checked box19941_5_gram154_checked

def box19941_5 : CoherenceTree 12 := .box box19941_5_gram0

theorem box19941_5_checked : box19941_5.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (204711472905845, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (204711472905845, 204896190859312)) (t := box19941_5_gram0)
    box19941_5_start_eq box19941_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
