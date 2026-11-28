module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.box19941_2_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.box19941_2_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.box19941_2_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.box19941_2_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.box19941_2_gram124

/-! # Gram checks for row 19941 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_2_gram3 : Tree 12 := .split 0 0x0 1 11 (62096059921958) box19941_2_gram4 box19941_2_gram59
private theorem box19941_2_gram3_checked : box19941_2_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram3_run box19941_2_gram3_left_eq box19941_2_gram3_right_eq box19941_2_gram4_checked box19941_2_gram59_checked

def box19941_2_gram2 : Tree 12 := .split 1 0x93b8 4 11 (109511385614276) box19941_2_gram3 box19941_2_gram82
private theorem box19941_2_gram2_checked : box19941_2_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram2_run box19941_2_gram2_left_eq box19941_2_gram2_right_eq box19941_2_gram3_checked box19941_2_gram82_checked

def box19941_2_gram1 : Tree 12 := .split 21 0x653263208230213042103210725361532153605275326032502121303210215321303210215321303210 3 11 (-109511385614276) box19941_2_gram2 box19941_2_gram99
private theorem box19941_2_gram1_checked : box19941_2_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram1_run box19941_2_gram1_left_eq box19941_2_gram1_right_eq box19941_2_gram2_checked box19941_2_gram99_checked

def box19941_2_gram0 : Tree 12 := .split 25 0x2130321021536571612032102153605260325021213032102153213032102153213032102153213032102153753121303210 1 11 (109511385614276) box19941_2_gram1 box19941_2_gram124
private theorem box19941_2_gram0_checked : box19941_2_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_start = true :=
  Tree.checkToFrom_split_eq box19941_2_gram0_run box19941_2_gram0_left_eq box19941_2_gram0_right_eq box19941_2_gram1_checked box19941_2_gram124_checked

def box19941_2 : CoherenceTree 12 := .box box19941_2_gram0

theorem box19941_2_checked : box19941_2.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (204157319045446, 204342036998912) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204342036998912)) (t := box19941_2_gram0)
    box19941_2_start_eq box19941_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
