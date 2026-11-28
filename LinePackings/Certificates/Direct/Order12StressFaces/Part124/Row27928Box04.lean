module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.box27928_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.box27928_4_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.box27928_4_gram34

/-! # Gram checks for row 27928 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_4_gram1 : Tree 12 := .split 2 0x82308091 1 6 (88296095518898) box27928_4_gram2 box27928_4_gram25
private theorem box27928_4_gram1_checked : box27928_4_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram1_run box27928_4_gram1_left_eq box27928_4_gram1_right_eq box27928_4_gram2_checked box27928_4_gram25_checked

def box27928_4_gram0 : Tree 12 := .split 8 0x213032102130321021303210b398b653 1 9 (114066519206825) box27928_4_gram1 box27928_4_gram34
private theorem box27928_4_gram0_checked : box27928_4_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_start = true :=
  Tree.checkToFrom_split_eq box27928_4_gram0_run box27928_4_gram0_left_eq box27928_4_gram0_right_eq box27928_4_gram1_checked box27928_4_gram34_checked

def box27928_4 : CoherenceTree 12 := .box box27928_4_gram0

theorem box27928_4_checked : box27928_4.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27928_4_gram0)
    box27928_4_start_eq box27928_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
