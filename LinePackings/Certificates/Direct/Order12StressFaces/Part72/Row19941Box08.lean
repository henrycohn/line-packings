module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.box19941_8_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.box19941_8_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.box19941_8_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.box19941_8_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.box19941_8_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.box19941_8_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.box19941_8_gram180

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_8_gram16 : Tree 12 := .split 0 0x0 4 11 (64791291125860) box19941_8_gram17 box19941_8_gram60
private theorem box19941_8_gram16_checked : box19941_8_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram16_run box19941_8_gram16_left_eq box19941_8_gram16_right_eq box19941_8_gram17_checked box19941_8_gram60_checked

def box19941_8_gram4 : Tree 12 := .split 0 0x0 3 11 (-158563993521761) box19941_8_gram5 box19941_8_gram16
private theorem box19941_8_gram4_checked : box19941_8_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram4_run box19941_8_gram4_left_eq box19941_8_gram4_right_eq box19941_8_gram5_checked box19941_8_gram16_checked

def box19941_8_gram3 : Tree 12 := .split 0 0x0 1 11 (64791291125860) box19941_8_gram4 box19941_8_gram73
private theorem box19941_8_gram3_checked : box19941_8_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram3_run box19941_8_gram3_left_eq box19941_8_gram3_right_eq box19941_8_gram4_checked box19941_8_gram73_checked

def box19941_8_gram2 : Tree 12 := .split 1 0x93b8 4 11 (111677642323810) box19941_8_gram3 box19941_8_gram104
private theorem box19941_8_gram2_checked : box19941_8_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram2_run box19941_8_gram2_left_eq box19941_8_gram2_right_eq box19941_8_gram3_checked box19941_8_gram104_checked

def box19941_8_gram1 : Tree 12 := .split 20 0x63206120213032107253615321536052753260325021213032102153213042103210215321303210 3 11 (-111677642323811) box19941_8_gram2 box19941_8_gram119
private theorem box19941_8_gram1_checked : box19941_8_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram1_run box19941_8_gram1_left_eq box19941_8_gram1_right_eq box19941_8_gram2_checked box19941_8_gram119_checked

def box19941_8_gram0 : Tree 12 := .split 14 0x21532130321021532130321021532130321021533251753121303210 1 11 (111677642323810) box19941_8_gram1 box19941_8_gram180
private theorem box19941_8_gram0_checked : box19941_8_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_start = true :=
  Tree.checkToFrom_split_eq box19941_8_gram0_run box19941_8_gram0_left_eq box19941_8_gram0_right_eq box19941_8_gram1_checked box19941_8_gram180_checked

def box19941_8 : CoherenceTree 12 := .box box19941_8_gram0

theorem box19941_8_checked : box19941_8.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (205265626766245, 205450344719711) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205450344719711)) (t := box19941_8_gram0)
    box19941_8_start_eq box19941_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
