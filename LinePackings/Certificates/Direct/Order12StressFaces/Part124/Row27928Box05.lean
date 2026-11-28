module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.box27928_5_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.box27928_5_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.box27928_5_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.box27928_5_gram34

/-! # Gram checks for row 27928 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_5_gram2 : Tree 12 := .split 0 0x0 1 9 (69132184190016) box27928_5_gram3 box27928_5_gram14
private theorem box27928_5_gram2_checked : box27928_5_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram2_run box27928_5_gram2_left_eq box27928_5_gram2_right_eq box27928_5_gram3_checked box27928_5_gram14_checked

def box27928_5_gram1 : Tree 12 := .split 2 0x82308091 1 6 (89279765705982) box27928_5_gram2 box27928_5_gram25
private theorem box27928_5_gram1_checked : box27928_5_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram1_run box27928_5_gram1_left_eq box27928_5_gram1_right_eq box27928_5_gram2_checked box27928_5_gram25_checked

def box27928_5_gram0 : Tree 12 := .split 5 0x21303210b398b6532130 1 9 (114756288986714) box27928_5_gram1 box27928_5_gram34
private theorem box27928_5_gram0_checked : box27928_5_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_start = true :=
  Tree.checkToFrom_split_eq box27928_5_gram0_run box27928_5_gram0_left_eq box27928_5_gram0_right_eq box27928_5_gram1_checked box27928_5_gram34_checked

def box27928_5 : CoherenceTree 12 := .box box27928_5_gram0

theorem box27928_5_checked : box27928_5.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27928_5_gram0)
    box27928_5_start_eq box27928_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
