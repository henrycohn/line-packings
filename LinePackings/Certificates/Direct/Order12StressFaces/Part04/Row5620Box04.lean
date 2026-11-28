module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box04.box5620_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box04.box5620_4_gram44

/-! # Gram checks for row 5620 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_4_gram0 : Tree 12 := .split 19 0x2130321032612130321032612130321032612130321032612130321072a5a295326121303210 7 9 (-111770001300544) box5620_4_gram1 box5620_4_gram44
private theorem box5620_4_gram0_checked : box5620_4_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_start = true :=
  Tree.checkToFrom_split_eq box5620_4_gram0_run box5620_4_gram0_left_eq box5620_4_gram0_right_eq box5620_4_gram1_checked box5620_4_gram44_checked

def box5620_4 : CoherenceTree 12 := .box box5620_4_gram0

theorem box5620_4_checked : box5620_4.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5620_4_gram0)
    box5620_4_start_eq box5620_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
