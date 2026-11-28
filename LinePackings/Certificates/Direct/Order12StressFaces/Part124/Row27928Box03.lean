module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.box27928_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.box27928_3_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.box27928_3_gram32

/-! # Gram checks for row 27928 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_3_gram1 : Tree 12 := .split 2 0x82308091 1 6 (87318666743289) box27928_3_gram2 box27928_3_gram23
private theorem box27928_3_gram1_checked : box27928_3_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram1_run box27928_3_gram1_left_eq box27928_3_gram1_right_eq box27928_3_gram2_checked box27928_3_gram23_checked

def box27928_3_gram0 : Tree 12 := .split 7 0x21303210b3985263b65321303210 1 9 (113378073571005) box27928_3_gram1 box27928_3_gram32
private theorem box27928_3_gram0_checked : box27928_3_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_start = true :=
  Tree.checkToFrom_split_eq box27928_3_gram0_run box27928_3_gram0_left_eq box27928_3_gram0_right_eq box27928_3_gram1_checked box27928_3_gram32_checked

def box27928_3 : CoherenceTree 12 := .box box27928_3_gram0

theorem box27928_3_checked : box27928_3.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27928_3_gram0)
    box27928_3_start_eq box27928_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
