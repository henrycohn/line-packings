module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.box5674_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.box5674_3_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.box5674_3_gram54

/-! # Gram checks for row 5674 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_3_gram1 : Tree 12 := .split 18 0x53205062b1326032321072302130321032612130321032612130321074a9326121303210 1 9 (105279960021136) box5674_3_gram2 box5674_3_gram49
private theorem box5674_3_gram1_checked : box5674_3_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram1_run box5674_3_gram1_left_eq box5674_3_gram1_right_eq box5674_3_gram2_checked box5674_3_gram49_checked

def box5674_3_gram0 : Tree 12 := .split 20 0x21303210326121303210326121303210326121303210326121303210a295b1633261213042103210 7 9 (-111046945961444) box5674_3_gram1 box5674_3_gram54
private theorem box5674_3_gram0_checked : box5674_3_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_start = true :=
  Tree.checkToFrom_split_eq box5674_3_gram0_run box5674_3_gram0_left_eq box5674_3_gram0_right_eq box5674_3_gram1_checked box5674_3_gram54_checked

def box5674_3 : CoherenceTree 12 := .box box5674_3_gram0

theorem box5674_3_checked : box5674_3.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5674_3_gram0)
    box5674_3_start_eq box5674_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
