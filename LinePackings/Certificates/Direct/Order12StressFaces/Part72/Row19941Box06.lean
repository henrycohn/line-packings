module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.box19941_6_gram152

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_6_gram16 : Tree 12 := .split 0 0x0 4 11 (63891426070676) box19941_6_gram17 box19941_6_gram54
private theorem box19941_6_gram16_checked : box19941_6_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram16_run box19941_6_gram16_left_eq box19941_6_gram16_right_eq box19941_6_gram17_checked box19941_6_gram54_checked

def box19941_6_gram4 : Tree 12 := .split 0 0x0 3 11 (-158017747898744) box19941_6_gram5 box19941_6_gram16
private theorem box19941_6_gram4_checked : box19941_6_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram4_run box19941_6_gram4_left_eq box19941_6_gram4_right_eq box19941_6_gram5_checked box19941_6_gram16_checked

def box19941_6_gram65 : Tree 12 := .split 2 0xb051b731 4 11 (63891426070676) box19941_6_gram66 box19941_6_gram89
private theorem box19941_6_gram65_checked : box19941_6_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram65_run box19941_6_gram65_left_eq box19941_6_gram65_right_eq box19941_6_gram66_checked box19941_6_gram89_checked

def box19941_6_gram3 : Tree 12 := .split 0 0x0 1 11 (63891426070676) box19941_6_gram4 box19941_6_gram65
private theorem box19941_6_gram3_checked : box19941_6_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram3_run box19941_6_gram3_left_eq box19941_6_gram3_right_eq box19941_6_gram4_checked box19941_6_gram65_checked

def box19941_6_gram2 : Tree 12 := .split 1 0x93b8 4 11 (110954586984710) box19941_6_gram3 box19941_6_gram94
private theorem box19941_6_gram2_checked : box19941_6_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram2_run box19941_6_gram2_left_eq box19941_6_gram2_right_eq box19941_6_gram3_checked box19941_6_gram94_checked

def box19941_6_gram1 : Tree 12 := .split 19 0x6532632060527532502182302130321021532130321072532153213042103210215321303210 3 11 (-110954586984710) box19941_6_gram2 box19941_6_gram111
private theorem box19941_6_gram1_checked : box19941_6_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram1_run box19941_6_gram1_left_eq box19941_6_gram1_right_eq box19941_6_gram2_checked box19941_6_gram111_checked

def box19941_6_gram0 : Tree 12 := .split 35 0x65716120615360526032502121306320321021536052502121303210215321303210215321303210215321303210215321303210215321303210215321303210215375312130 1 11 (110954586984710) box19941_6_gram1 box19941_6_gram152
private theorem box19941_6_gram0_checked : box19941_6_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_start = true :=
  Tree.checkToFrom_split_eq box19941_6_gram0_run box19941_6_gram0_left_eq box19941_6_gram0_right_eq box19941_6_gram1_checked box19941_6_gram152_checked

def box19941_6 : CoherenceTree 12 := .box box19941_6_gram0

theorem box19941_6_checked : box19941_6.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (204896190859312, 205080908812778) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205080908812778)) (t := box19941_6_gram0)
    box19941_6_start_eq box19941_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
