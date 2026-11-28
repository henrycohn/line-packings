module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.box27928_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.box27928_8_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.box27928_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.box27928_8_gram54

/-! # Gram checks for row 27928 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_8_gram2 : Tree 12 := .split 0 0x0 1 9 (71010625505894) box27928_8_gram3 box27928_8_gram20
private theorem box27928_8_gram2_checked : box27928_8_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram2_run box27928_8_gram2_left_eq box27928_8_gram2_right_eq box27928_8_gram3_checked box27928_8_gram20_checked

def box27928_8_gram1 : Tree 12 := .split 2 0x82308091 1 6 (92111543833280) box27928_8_gram2 box27928_8_gram39
private theorem box27928_8_gram1_checked : box27928_8_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram1_run box27928_8_gram1_left_eq box27928_8_gram1_right_eq box27928_8_gram2_checked box27928_8_gram39_checked

def box27928_8_gram0 : Tree 12 := .split 6 0x21303210b3985263b6532130 1 9 (115467011413866) box27928_8_gram1 box27928_8_gram54
private theorem box27928_8_gram0_checked : box27928_8_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_start = true :=
  Tree.checkToFrom_split_eq box27928_8_gram0_run box27928_8_gram0_left_eq box27928_8_gram0_right_eq box27928_8_gram1_checked box27928_8_gram54_checked

def box27928_8 : CoherenceTree 12 := .box box27928_8_gram0

theorem box27928_8_checked : box27928_8.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27928_8_gram0)
    box27928_8_start_eq box27928_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
