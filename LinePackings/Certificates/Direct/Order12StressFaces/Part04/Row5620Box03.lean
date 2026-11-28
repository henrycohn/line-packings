module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box03.box5620_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box03.box5620_3_gram44

/-! # Gram checks for row 5620 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_3_gram0 : Tree 12 := .split 21 0x32612130321032612130321032612130321032612130326121303210326121303210a295326121303210 7 9 (-111046945961444) box5620_3_gram1 box5620_3_gram44
private theorem box5620_3_gram0_checked : box5620_3_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_start = true :=
  Tree.checkToFrom_split_eq box5620_3_gram0_run box5620_3_gram0_left_eq box5620_3_gram0_right_eq box5620_3_gram1_checked box5620_3_gram44_checked

def box5620_3 : CoherenceTree 12 := .box box5620_3_gram0

theorem box5620_3_checked : box5620_3.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5620_3_gram0)
    box5620_3_start_eq box5620_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
