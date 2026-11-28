module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.box5674_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.box5674_1_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.box5674_1_gram44

/-! # Gram checks for row 5674 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_1_gram1 : Tree 12 := .split 18 0x53203210b2635062603272302130321032612130321032612130321074a9326121303210 1 9 (104544126555601) box5674_1_gram2 box5674_1_gram37
private theorem box5674_1_gram1_checked : box5674_1_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram1_run box5674_1_gram1_left_eq box5674_1_gram1_right_eq box5674_1_gram2_checked box5674_1_gram37_checked

def box5674_1_gram0 : Tree 12 := .split 14 0x32612130321032612130321032612130321072a5a295b16332612130 7 9 (-109603744591010) box5674_1_gram1 box5674_1_gram44
private theorem box5674_1_gram0_checked : box5674_1_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_start = true :=
  Tree.checkToFrom_split_eq box5674_1_gram0_run box5674_1_gram0_left_eq box5674_1_gram0_right_eq box5674_1_gram1_checked box5674_1_gram44_checked

def box5674_1 : CoherenceTree 12 := .box box5674_1_gram0

theorem box5674_1_checked : box5674_1.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box5674_1_gram0)
    box5674_1_start_eq box5674_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
