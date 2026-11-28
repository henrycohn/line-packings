module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.box27768_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.box27768_8_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.box27768_8_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.box27768_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.box27768_8_gram42

/-! # Gram checks for row 27768 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_8_gram6 : Tree 12 := .split 0 0x0 1 2 (54873979622446) box27768_8_gram7 box27768_8_gram16
private theorem box27768_8_gram6_checked : box27768_8_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram6_run box27768_8_gram6_left_eq box27768_8_gram6_right_eq box27768_8_gram7_checked box27768_8_gram16_checked

def box27768_8_gram2 : Tree 12 := .split 0 0x0 0 5 (71693881273668) box27768_8_gram3 box27768_8_gram6
private theorem box27768_8_gram2_checked : box27768_8_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram2_run box27768_8_gram2_left_eq box27768_8_gram2_right_eq box27768_8_gram3_checked box27768_8_gram6_checked

def box27768_8_gram1 : Tree 12 := .split 0 0x0 1 2 (87516924846800) box27768_8_gram2 box27768_8_gram29
private theorem box27768_8_gram1_checked : box27768_8_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram1_run box27768_8_gram1_left_eq box27768_8_gram1_right_eq box27768_8_gram2_checked box27768_8_gram29_checked

def box27768_8_gram0 : Tree 12 := .split 7 0x21303210926487a175a121303210 0 5 (116833522949415) box27768_8_gram1 box27768_8_gram42
private theorem box27768_8_gram0_checked : box27768_8_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_start = true :=
  Tree.checkToFrom_split_eq box27768_8_gram0_run box27768_8_gram0_left_eq box27768_8_gram0_right_eq box27768_8_gram1_checked box27768_8_gram42_checked

def box27768_8 : CoherenceTree 12 := .box box27768_8_gram0

theorem box27768_8_checked : box27768_8.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27768_8_gram0)
    box27768_8_start_eq box27768_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
