module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14.box11138_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14.box11138_14_gram24

/-! # Gram checks for row 11138 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11138_14_gram0 : Tree 12 := .split 1 0xa042 4 7 (-131655901257777) box11138_14_gram1 box11138_14_gram24
private theorem box11138_14_gram0_checked : box11138_14_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_start = true :=
  Tree.checkToFrom_split_eq box11138_14_gram0_run box11138_14_gram0_left_eq box11138_14_gram0_right_eq box11138_14_gram1_checked box11138_14_gram24_checked

def box11138_14 : CoherenceTree 12 := .box box11138_14_gram0

theorem box11138_14_checked : box11138_14.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11138_14_gram0)
    box11138_14_start_eq box11138_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
