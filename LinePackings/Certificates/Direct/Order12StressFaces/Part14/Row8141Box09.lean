module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09.box8141_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09.box8141_9_gram20

/-! # Gram checks for row 8141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8141_9_gram0 : Tree 12 := .split 11 0xb3988397402185ba87b9a9b8b49872949674a1745142 1 9 (120732618143732) box8141_9_gram1 box8141_9_gram20
private theorem box8141_9_gram0_checked : box8141_9_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_start = true :=
  Tree.checkToFrom_split_eq box8141_9_gram0_run box8141_9_gram0_left_eq box8141_9_gram0_right_eq box8141_9_gram1_checked box8141_9_gram20_checked

def box8141_9 : CoherenceTree 12 := .box box8141_9_gram0

theorem box8141_9_checked : box8141_9.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box8141_9_gram0)
    box8141_9_start_eq box8141_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
