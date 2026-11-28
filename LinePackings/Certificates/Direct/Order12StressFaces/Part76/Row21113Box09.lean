module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.box21113_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.box21113_9_gram8

/-! # Gram checks for row 21113 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21113_9_gram0 : Tree 12 := .split 2 0x54206310 1 2 (87414048031301) box21113_9_gram1 box21113_9_gram8
private theorem box21113_9_gram0_checked : box21113_9_gram0.checkToFrom row21113Orientation.signs (fun _ => false) box21113_9_start = true :=
  Tree.checkToFrom_split_eq box21113_9_gram0_run box21113_9_gram0_left_eq box21113_9_gram0_right_eq box21113_9_gram1_checked box21113_9_gram8_checked

def box21113_9 : CoherenceTree 12 := .box box21113_9_gram0

theorem box21113_9_checked : box21113_9.withAngles row21113Pattern row21113Orientation.signs row21113Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21113Pattern) (s := row21113Orientation.signs) (cuts := row21113Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21113_9_gram0)
    box21113_9_start_eq box21113_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
