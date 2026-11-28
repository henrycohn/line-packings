module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.box27768_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.box27768_7_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.box27768_7_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.box27768_7_gram40

/-! # Gram checks for row 27768 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_7_gram2 : Tree 12 := .split 0 0x0 0 5 (70838004121503) box27768_7_gram3 box27768_7_gram6
private theorem box27768_7_gram2_checked : box27768_7_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram2_run box27768_7_gram2_left_eq box27768_7_gram2_right_eq box27768_7_gram3_checked box27768_7_gram6_checked

def box27768_7_gram1 : Tree 12 := .split 0 0x0 1 2 (86702370399419) box27768_7_gram2 box27768_7_gram29
private theorem box27768_7_gram1_checked : box27768_7_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram1_run box27768_7_gram1_left_eq box27768_7_gram1_right_eq box27768_7_gram2_checked box27768_7_gram29_checked

def box27768_7_gram0 : Tree 12 := .split 7 0x2130321087a175a1924021303210 0 5 (116139792878994) box27768_7_gram1 box27768_7_gram40
private theorem box27768_7_gram0_checked : box27768_7_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_start = true :=
  Tree.checkToFrom_split_eq box27768_7_gram0_run box27768_7_gram0_left_eq box27768_7_gram0_right_eq box27768_7_gram1_checked box27768_7_gram40_checked

def box27768_7 : CoherenceTree 12 := .box box27768_7_gram0

theorem box27768_7_checked : box27768_7.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27768_7_gram0)
    box27768_7_start_eq box27768_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
