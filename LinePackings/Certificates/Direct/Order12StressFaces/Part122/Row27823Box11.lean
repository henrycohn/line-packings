module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11.box27823_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11.box27823_11_gram24

/-! # Gram checks for row 27823 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_11_gram0 : Tree 12 := .split 9 0xb7a8b1a861a892b5b352b152b05282719140 3 11 (-97617380831736) box27823_11_gram1 box27823_11_gram24
private theorem box27823_11_gram0_checked : box27823_11_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_start = true :=
  Tree.checkToFrom_split_eq box27823_11_gram0_run box27823_11_gram0_left_eq box27823_11_gram0_right_eq box27823_11_gram1_checked box27823_11_gram24_checked

def box27823_11 : CoherenceTree 12 := .box box27823_11_gram0

theorem box27823_11_checked : box27823_11.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27823_11_gram0)
    box27823_11_start_eq box27823_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
