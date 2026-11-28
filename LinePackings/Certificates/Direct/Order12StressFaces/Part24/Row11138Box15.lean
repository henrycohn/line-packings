module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15.box11138_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15.box11138_15_gram26

/-! # Gram checks for row 11138 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11138_15_gram0 : Tree 12 := .split 1 0xa042 4 7 (-133573651212748) box11138_15_gram1 box11138_15_gram26
private theorem box11138_15_gram0_checked : box11138_15_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_start = true :=
  Tree.checkToFrom_split_eq box11138_15_gram0_run box11138_15_gram0_left_eq box11138_15_gram0_right_eq box11138_15_gram1_checked box11138_15_gram26_checked

def box11138_15 : CoherenceTree 12 := .box box11138_15_gram0

theorem box11138_15_checked : box11138_15.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11138_15_gram0)
    box11138_15_start_eq box11138_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
