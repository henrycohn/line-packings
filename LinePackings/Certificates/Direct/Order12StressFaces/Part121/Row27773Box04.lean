module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04.box27773_4_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04.box27773_4_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04.box27773_4_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04.box27773_4_gram24

/-! # Gram checks for row 27773 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_4_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (68282247473649) box27773_4_gram3 box27773_4_gram4
private theorem box27773_4_gram2_checked : box27773_4_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram2_run box27773_4_gram2_left_eq box27773_4_gram2_right_eq box27773_4_gram3_checked box27773_4_gram4_checked

def box27773_4_gram1 : Tree 12 := .split 0 0x0 1 2 (84267444761791) box27773_4_gram2 box27773_4_gram19
private theorem box27773_4_gram1_checked : box27773_4_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram1_run box27773_4_gram1_left_eq box27773_4_gram1_right_eq box27773_4_gram2_checked box27773_4_gram19_checked

def box27773_4_gram0 : Tree 12 := .split 6 0x213032102130a6b49264a781 0 5 (114066519206825) box27773_4_gram1 box27773_4_gram24
private theorem box27773_4_gram0_checked : box27773_4_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_start = true :=
  Tree.checkToFrom_split_eq box27773_4_gram0_run box27773_4_gram0_left_eq box27773_4_gram0_right_eq box27773_4_gram1_checked box27773_4_gram24_checked

def box27773_4 : CoherenceTree 12 := .box box27773_4_gram0

theorem box27773_4_checked : box27773_4.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27773_4_gram0)
    box27773_4_start_eq box27773_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
