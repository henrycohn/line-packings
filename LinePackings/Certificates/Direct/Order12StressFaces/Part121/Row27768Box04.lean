module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.box27768_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.box27768_4_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.box27768_4_gram28

/-! # Gram checks for row 27768 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_4_gram1 : Tree 12 := .split 0 0x0 1 2 (84267444761791) box27768_4_gram2 box27768_4_gram21
private theorem box27768_4_gram1_checked : box27768_4_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_4_gram1_run box27768_4_gram1_left_eq box27768_4_gram1_right_eq box27768_4_gram2_checked box27768_4_gram21_checked

def box27768_4_gram0 : Tree 12 := .split 4 0x2130926487a175a1 0 5 (114066519206825) box27768_4_gram1 box27768_4_gram28
private theorem box27768_4_gram0_checked : box27768_4_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_start = true :=
  Tree.checkToFrom_split_eq box27768_4_gram0_run box27768_4_gram0_left_eq box27768_4_gram0_right_eq box27768_4_gram1_checked box27768_4_gram28_checked

def box27768_4 : CoherenceTree 12 := .box box27768_4_gram0

theorem box27768_4_checked : box27768_4.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27768_4_gram0)
    box27768_4_start_eq box27768_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
