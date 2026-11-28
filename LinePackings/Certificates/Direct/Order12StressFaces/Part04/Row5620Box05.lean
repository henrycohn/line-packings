module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box05.box5620_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box05.box5620_5_gram48

/-! # Gram checks for row 5620 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_5_gram0 : Tree 12 := .split 12 0x326121303261213032102130321072a5a295326121303210 7 9 (-112494026408898) box5620_5_gram1 box5620_5_gram48
private theorem box5620_5_gram0_checked : box5620_5_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_start = true :=
  Tree.checkToFrom_split_eq box5620_5_gram0_run box5620_5_gram0_left_eq box5620_5_gram0_right_eq box5620_5_gram1_checked box5620_5_gram48_checked

def box5620_5 : CoherenceTree 12 := .box box5620_5_gram0

theorem box5620_5_checked : box5620_5.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5620_5_gram0)
    box5620_5_start_eq box5620_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
