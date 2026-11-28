module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.box5674_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.box5674_2_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.box5674_2_gram50

/-! # Gram checks for row 5674 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_2_gram1 : Tree 12 := .split 17 0x532050626032321072302130321032612130321032612130321074a9326121303210 1 9 (104912655279292) box5674_2_gram2 box5674_2_gram45
private theorem box5674_2_gram1_checked : box5674_2_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram1_run box5674_2_gram1_left_eq box5674_2_gram1_right_eq box5674_2_gram2_checked box5674_2_gram45_checked

def box5674_2_gram0 : Tree 12 := .split 13 0x326121303210326121303210326121303210a295b16332612130 7 9 (-110324860391599) box5674_2_gram1 box5674_2_gram50
private theorem box5674_2_gram0_checked : box5674_2_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_start = true :=
  Tree.checkToFrom_split_eq box5674_2_gram0_run box5674_2_gram0_left_eq box5674_2_gram0_right_eq box5674_2_gram1_checked box5674_2_gram50_checked

def box5674_2 : CoherenceTree 12 := .box box5674_2_gram0

theorem box5674_2_checked : box5674_2.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5674_2_gram0)
    box5674_2_start_eq box5674_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
