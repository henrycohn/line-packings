module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box05.box27773_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box05.box27773_5_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box05.box27773_5_gram30

/-! # Gram checks for row 27773 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_5_gram1 : Tree 12 := .split 0 0x0 1 2 (85077630362261) box27773_5_gram2 box27773_5_gram23
private theorem box27773_5_gram1_checked : box27773_5_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_5_gram1_run box27773_5_gram1_left_eq box27773_5_gram1_right_eq box27773_5_gram2_checked box27773_5_gram23_checked

def box27773_5_gram0 : Tree 12 := .split 5 0x21303210a6b49264a781 0 5 (114756288986714) box27773_5_gram1 box27773_5_gram30
private theorem box27773_5_gram0_checked : box27773_5_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_start = true :=
  Tree.checkToFrom_split_eq box27773_5_gram0_run box27773_5_gram0_left_eq box27773_5_gram0_right_eq box27773_5_gram1_checked box27773_5_gram30_checked

def box27773_5 : CoherenceTree 12 := .box box27773_5_gram0

theorem box27773_5_checked : box27773_5.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27773_5_gram0)
    box27773_5_start_eq box27773_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
