module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box02.box27029_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box02.box27029_2_gram24

/-! # Gram checks for row 27029 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_2_gram0 : Tree 12 := .split 7 0x502121505410321050212150b352 1 11 (116213013286207) box27029_2_gram1 box27029_2_gram24
private theorem box27029_2_gram0_checked : box27029_2_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_start = true :=
  Tree.checkToFrom_split_eq box27029_2_gram0_run box27029_2_gram0_left_eq box27029_2_gram0_right_eq box27029_2_gram1_checked box27029_2_gram24_checked

def box27029_2 : CoherenceTree 12 := .box box27029_2_gram0

theorem box27029_2_checked : box27029_2.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27029_2_gram0)
    box27029_2_start_eq box27029_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
