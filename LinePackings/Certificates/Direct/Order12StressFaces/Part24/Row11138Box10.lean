module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10.box11138_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10.box11138_10_gram26

/-! # Gram checks for row 11138 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11138_10_gram0 : Tree 12 := .split 3 0x74a9a0427261 4 7 (-128077471126078) box11138_10_gram1 box11138_10_gram26
private theorem box11138_10_gram0_checked : box11138_10_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_start = true :=
  Tree.checkToFrom_split_eq box11138_10_gram0_run box11138_10_gram0_left_eq box11138_10_gram0_right_eq box11138_10_gram1_checked box11138_10_gram26_checked

def box11138_10 : CoherenceTree 12 := .box box11138_10_gram0

theorem box11138_10_checked : box11138_10.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11138_10_gram0)
    box11138_10_start_eq box11138_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
