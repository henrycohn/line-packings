module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box06.box23860_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box06.box23860_6_gram26

/-! # Gram checks for row 23860 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_6_gram0 : Tree 12 := .split 5 0x21537152213032102153 1 11 (110954586984710) box23860_6_gram1 box23860_6_gram26
private theorem box23860_6_gram0_checked : box23860_6_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_6_start = true :=
  Tree.checkToFrom_split_eq box23860_6_gram0_run box23860_6_gram0_left_eq box23860_6_gram0_right_eq box23860_6_gram1_checked box23860_6_gram26_checked

def box23860_6 : CoherenceTree 12 := .box box23860_6_gram0

theorem box23860_6_checked : box23860_6.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (204896190859312, 205080908812778) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205080908812778)) (t := box23860_6_gram0)
    box23860_6_start_eq box23860_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
