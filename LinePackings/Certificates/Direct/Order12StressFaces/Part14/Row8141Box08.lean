module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08.box8141_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08.box8141_8_gram18

/-! # Gram checks for row 8141 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8141_8_gram0 : Tree 12 := .split 13 0xb3988397402185ba75ba87b9a9b8b49872949674a17491425142 1 9 (119987440105612) box8141_8_gram1 box8141_8_gram18
private theorem box8141_8_gram0_checked : box8141_8_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_start = true :=
  Tree.checkToFrom_split_eq box8141_8_gram0_run box8141_8_gram0_left_eq box8141_8_gram0_right_eq box8141_8_gram1_checked box8141_8_gram18_checked

def box8141_8 : CoherenceTree 12 := .box box8141_8_gram0

theorem box8141_8_checked : box8141_8.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box8141_8_gram0)
    box8141_8_start_eq box8141_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
