module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.box27928_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.box27928_6_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.box27928_6_gram44

/-! # Gram checks for row 27928 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_6_gram1 : Tree 12 := .split 2 0x82308091 1 6 (90251488914591) box27928_6_gram2 box27928_6_gram31
private theorem box27928_6_gram1_checked : box27928_6_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram1_run box27928_6_gram1_left_eq box27928_6_gram1_right_eq box27928_6_gram2_checked box27928_6_gram31_checked

def box27928_6_gram0 : Tree 12 := .split 5 0x21303210b398b6532130 1 9 (115294288355272) box27928_6_gram1 box27928_6_gram44
private theorem box27928_6_gram0_checked : box27928_6_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_start = true :=
  Tree.checkToFrom_split_eq box27928_6_gram0_run box27928_6_gram0_left_eq box27928_6_gram0_right_eq box27928_6_gram1_checked box27928_6_gram44_checked

def box27928_6 : CoherenceTree 12 := .box box27928_6_gram0

theorem box27928_6_checked : box27928_6.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27928_6_gram0)
    box27928_6_start_eq box27928_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
