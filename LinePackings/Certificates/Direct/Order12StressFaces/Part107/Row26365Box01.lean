module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01.box26365_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01.box26365_1_gram44

/-! # Gram checks for row 26365 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_1_gram0 : Tree 12 := .split 8 0x2160b2879043b3826081526180618531 2 9 (-109603744591010) box26365_1_gram1 box26365_1_gram44
private theorem box26365_1_gram0_checked : box26365_1_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_start = true :=
  Tree.checkToFrom_split_eq box26365_1_gram0_run box26365_1_gram0_left_eq box26365_1_gram0_right_eq box26365_1_gram1_checked box26365_1_gram44_checked

def box26365_1 : CoherenceTree 12 := .box box26365_1_gram0

theorem box26365_1_checked : box26365_1.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box26365_1_gram0)
    box26365_1_start_eq box26365_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
