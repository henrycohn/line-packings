module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.box27928_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.box27928_10_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.box27928_10_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.box27928_10_gram52

/-! # Gram checks for row 27928 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_10_gram2 : Tree 12 := .split 0 0x0 1 9 (72108931745805) box27928_10_gram3 box27928_10_gram20
private theorem box27928_10_gram2_checked : box27928_10_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram2_run box27928_10_gram2_left_eq box27928_10_gram2_right_eq box27928_10_gram3_checked box27928_10_gram20_checked

def box27928_10_gram1 : Tree 12 := .split 2 0x82308091 1 6 (94011107858343) box27928_10_gram2 box27928_10_gram39
private theorem box27928_10_gram1_checked : box27928_10_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram1_run box27928_10_gram1_left_eq box27928_10_gram1_right_eq box27928_10_gram2_checked box27928_10_gram39_checked

def box27928_10_gram0 : Tree 12 := .split 6 0x21303210213032105263b653 1 9 (115619683091268) box27928_10_gram1 box27928_10_gram52
private theorem box27928_10_gram0_checked : box27928_10_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_start = true :=
  Tree.checkToFrom_split_eq box27928_10_gram0_run box27928_10_gram0_left_eq box27928_10_gram0_right_eq box27928_10_gram1_checked box27928_10_gram52_checked

def box27928_10 : CoherenceTree 12 := .box box27928_10_gram0

theorem box27928_10_checked : box27928_10.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27928_10_gram0)
    box27928_10_start_eq box27928_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
