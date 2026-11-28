module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.box19941_9_gram196

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_9_gram19 : Tree 12 := .split 0 0x0 1 11 (41842886894570) box19941_9_gram20 box19941_9_gram49
private theorem box19941_9_gram19_checked : box19941_9_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram19_run box19941_9_gram19_left_eq box19941_9_gram19_right_eq box19941_9_gram20_checked box19941_9_gram49_checked

def box19941_9_gram18 : Tree 12 := .split 0 0x0 4 11 (65241769148657) box19941_9_gram19 box19941_9_gram72
private theorem box19941_9_gram18_checked : box19941_9_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram18_run box19941_9_gram18_left_eq box19941_9_gram18_right_eq box19941_9_gram19_checked box19941_9_gram72_checked

def box19941_9_gram4 : Tree 12 := .split 0 0x0 3 11 (-158837298165004) box19941_9_gram5 box19941_9_gram18
private theorem box19941_9_gram4_checked : box19941_9_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram4_run box19941_9_gram4_left_eq box19941_9_gram4_right_eq box19941_9_gram5_checked box19941_9_gram18_checked

def box19941_9_gram83 : Tree 12 := .split 1 0xb731 4 11 (65241769148657) box19941_9_gram84 box19941_9_gram109
private theorem box19941_9_gram83_checked : box19941_9_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram83_run box19941_9_gram83_left_eq box19941_9_gram83_right_eq box19941_9_gram84_checked box19941_9_gram109_checked

def box19941_9_gram3 : Tree 12 := .split 0 0x0 1 11 (65241769148657) box19941_9_gram4 box19941_9_gram83
private theorem box19941_9_gram3_checked : box19941_9_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram3_run box19941_9_gram3_left_eq box19941_9_gram3_right_eq box19941_9_gram4_checked box19941_9_gram83_checked

def box19941_9_gram2 : Tree 12 := .split 0 0x0 4 11 (112039533656830) box19941_9_gram3 box19941_9_gram116
private theorem box19941_9_gram2_checked : box19941_9_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram2_run box19941_9_gram2_left_eq box19941_9_gram2_right_eq box19941_9_gram3_checked box19941_9_gram116_checked

def box19941_9_gram1 : Tree 12 := .split 24 0x657163206120421060526032502182302130321072536153215321303210215321303210215321303210215321303210 3 11 (-112039533656831) box19941_9_gram2 box19941_9_gram131
private theorem box19941_9_gram1_checked : box19941_9_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram1_run box19941_9_gram1_left_eq box19941_9_gram1_right_eq box19941_9_gram2_checked box19941_9_gram131_checked

def box19941_9_gram0 : Tree 12 := .split 11 0x21303210215321303210215321303210753121303210 1 11 (112039533656830) box19941_9_gram1 box19941_9_gram196
private theorem box19941_9_gram0_checked : box19941_9_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_start = true :=
  Tree.checkToFrom_split_eq box19941_9_gram0_run box19941_9_gram0_left_eq box19941_9_gram0_right_eq box19941_9_gram1_checked box19941_9_gram196_checked

def box19941_9 : CoherenceTree 12 := .box box19941_9_gram0

theorem box19941_9_checked : box19941_9.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (205450344719711, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (205450344719711, 205635062673177)) (t := box19941_9_gram0)
    box19941_9_start_eq box19941_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
