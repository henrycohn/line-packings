module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.box19941_3_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.box19941_3_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.box19941_3_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.box19941_3_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.box19941_3_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.box19941_3_gram132

/-! # Gram checks for row 19941 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_3_gram4 : Tree 12 := .split 0 0x0 3 11 (-157199288622897) box19941_3_gram5 box19941_3_gram18
private theorem box19941_3_gram4_checked : box19941_3_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram4_run box19941_3_gram4_left_eq box19941_3_gram4_right_eq box19941_3_gram5_checked box19941_3_gram18_checked

def box19941_3_gram3 : Tree 12 := .split 0 0x0 1 11 (62544355963930) box19941_3_gram4 box19941_3_gram63
private theorem box19941_3_gram3_checked : box19941_3_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram3_run box19941_3_gram3_left_eq box19941_3_gram3_right_eq box19941_3_gram4_checked box19941_3_gram63_checked

def box19941_3_gram2 : Tree 12 := .split 1 0x93b8 4 11 (109871822293413) box19941_3_gram3 box19941_3_gram86
private theorem box19941_3_gram2_checked : box19941_3_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram2_run box19941_3_gram2_left_eq box19941_3_gram2_right_eq box19941_3_gram3_checked box19941_3_gram86_checked

def box19941_3_gram1 : Tree 12 := .split 19 0x6532603263204210321060527532502121303210725321533210215321303210215321303210 3 11 (-109871822293414) box19941_3_gram2 box19941_3_gram105
private theorem box19941_3_gram1_checked : box19941_3_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram1_run box19941_3_gram1_left_eq box19941_3_gram1_right_eq box19941_3_gram2_checked box19941_3_gram105_checked

def box19941_3_gram0 : Tree 12 := .split 25 0x2130215365716120321061532153605260325021213032102153213032102153213032102153213032102153753121303210 1 11 (109871822293413) box19941_3_gram1 box19941_3_gram132
private theorem box19941_3_gram0_checked : box19941_3_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_start = true :=
  Tree.checkToFrom_split_eq box19941_3_gram0_run box19941_3_gram0_left_eq box19941_3_gram0_right_eq box19941_3_gram1_checked box19941_3_gram132_checked

def box19941_3 : CoherenceTree 12 := .box box19941_3_gram0

theorem box19941_3_checked : box19941_3.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (204342036998912, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (204342036998912, 204526754952379)) (t := box19941_3_gram0)
    box19941_3_start_eq box19941_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
