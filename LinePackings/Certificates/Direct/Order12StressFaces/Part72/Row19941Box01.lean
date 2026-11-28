module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.box19941_1_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.box19941_1_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.box19941_1_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.box19941_1_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.box19941_1_gram112

/-! # Gram checks for row 19941 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_1_gram3 : Tree 12 := .split 0 0x0 1 11 (61648127543458) box19941_1_gram4 box19941_1_gram57
private theorem box19941_1_gram3_checked : box19941_1_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram3_run box19941_1_gram3_left_eq box19941_1_gram3_right_eq box19941_1_gram4_checked box19941_1_gram57_checked

def box19941_1_gram2 : Tree 12 := .split 1 0x93b8 4 11 (109151191377454) box19941_1_gram3 box19941_1_gram78
private theorem box19941_1_gram2_checked : box19941_1_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram2_run box19941_1_gram2_left_eq box19941_1_gram2_right_eq box19941_1_gram3_checked box19941_1_gram78_checked

def box19941_1_gram1 : Tree 12 := .split 20 0x65326320605275326032502182302130421032107253215321303210215321303210215321303210 3 11 (-109151191377454) box19941_1_gram2 box19941_1_gram95
private theorem box19941_1_gram1_checked : box19941_1_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram1_run box19941_1_gram1_left_eq box19941_1_gram1_right_eq box19941_1_gram2_checked box19941_1_gram95_checked

def box19941_1_gram0 : Tree 12 := .split 22 0x6571612021536052603232106153215350212130321021532130321021532130321021533251753121303210 1 11 (109151191377454) box19941_1_gram1 box19941_1_gram112
private theorem box19941_1_gram0_checked : box19941_1_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_start = true :=
  Tree.checkToFrom_split_eq box19941_1_gram0_run box19941_1_gram0_left_eq box19941_1_gram0_right_eq box19941_1_gram1_checked box19941_1_gram112_checked

def box19941_1 : CoherenceTree 12 := .box box19941_1_gram0

theorem box19941_1_checked : box19941_1.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (203972601091980, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (203972601091980, 204157319045446)) (t := box19941_1_gram0)
    box19941_1_start_eq box19941_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
