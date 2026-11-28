module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box02.box5498_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box02.box5498_2_gram54

/-! # Gram checks for row 5498 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_2_gram0 : Tree 12 := .split 23 0x21303210b163716332612130321076b332612130326121303210b37676b3326121303210b37675a4326140312130 2 8 (-110324860391599) box5498_2_gram1 box5498_2_gram54
private theorem box5498_2_gram0_checked : box5498_2_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_start = true :=
  Tree.checkToFrom_split_eq box5498_2_gram0_run box5498_2_gram0_left_eq box5498_2_gram0_right_eq box5498_2_gram1_checked box5498_2_gram54_checked

def box5498_2 : CoherenceTree 12 := .box box5498_2_gram0

theorem box5498_2_checked : box5498_2.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5498_2_gram0)
    box5498_2_start_eq box5498_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
