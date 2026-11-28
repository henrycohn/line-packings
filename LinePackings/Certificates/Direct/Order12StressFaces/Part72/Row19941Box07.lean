module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.box19941_7_gram172

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_7_gram19 : Tree 12 := .split 0 0x0 1 11 (40853768433245) box19941_7_gram20 box19941_7_gram39
private theorem box19941_7_gram19_checked : box19941_7_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram19_run box19941_7_gram19_left_eq box19941_7_gram19_right_eq box19941_7_gram20_checked box19941_7_gram39_checked

def box19941_7_gram18 : Tree 12 := .split 0 0x0 4 11 (64341176766531) box19941_7_gram19 box19941_7_gram60
private theorem box19941_7_gram18_checked : box19941_7_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram18_run box19941_7_gram18_left_eq box19941_7_gram18_right_eq box19941_7_gram19_checked box19941_7_gram60_checked

def box19941_7_gram4 : Tree 12 := .split 0 0x0 3 11 (-158290810099674) box19941_7_gram5 box19941_7_gram18
private theorem box19941_7_gram4_checked : box19941_7_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram4_run box19941_7_gram4_left_eq box19941_7_gram4_right_eq box19941_7_gram5_checked box19941_7_gram18_checked

def box19941_7_gram3 : Tree 12 := .split 0 0x0 1 11 (64341176766531) box19941_7_gram4 box19941_7_gram71
private theorem box19941_7_gram3_checked : box19941_7_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram3_run box19941_7_gram3_left_eq box19941_7_gram3_right_eq box19941_7_gram4_checked box19941_7_gram71_checked

def box19941_7_gram2 : Tree 12 := .split 1 0x93b8 4 11 (111315993433102) box19941_7_gram3 box19941_7_gram102
private theorem box19941_7_gram2_checked : box19941_7_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram2_run box19941_7_gram2_left_eq box19941_7_gram2_right_eq box19941_7_gram3_checked box19941_7_gram102_checked

def box19941_7_gram1 : Tree 12 := .split 24 0x657163206120421060526032502182302130321072536153215321303210215321303210215321303210215321303210 3 11 (-111315993433103) box19941_7_gram2 box19941_7_gram117
private theorem box19941_7_gram1_checked : box19941_7_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram1_run box19941_7_gram1_left_eq box19941_7_gram1_right_eq box19941_7_gram2_checked box19941_7_gram117_checked

def box19941_7_gram0 : Tree 12 := .split 16 0x2153213032102153213032102153213032102153213032102153753121303210 1 11 (111315993433102) box19941_7_gram1 box19941_7_gram172
private theorem box19941_7_gram0_checked : box19941_7_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_start = true :=
  Tree.checkToFrom_split_eq box19941_7_gram0_run box19941_7_gram0_left_eq box19941_7_gram0_right_eq box19941_7_gram1_checked box19941_7_gram172_checked

def box19941_7 : CoherenceTree 12 := .box box19941_7_gram0

theorem box19941_7_checked : box19941_7.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (205080908812778, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (205080908812778, 205265626766245)) (t := box19941_7_gram0)
    box19941_7_start_eq box19941_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
