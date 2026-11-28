module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10.box27823_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10.box27823_10_gram20

/-! # Gram checks for row 27823 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_10_gram0 : Tree 12 := .split 9 0xb1a861a892b5a265b352b152b05282719140 3 11 (-98148889505492) box27823_10_gram1 box27823_10_gram20
private theorem box27823_10_gram0_checked : box27823_10_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_start = true :=
  Tree.checkToFrom_split_eq box27823_10_gram0_run box27823_10_gram0_left_eq box27823_10_gram0_right_eq box27823_10_gram1_checked box27823_10_gram20_checked

def box27823_10 : CoherenceTree 12 := .box box27823_10_gram0

theorem box27823_10_checked : box27823_10.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27823_10_gram0)
    box27823_10_start_eq box27823_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
