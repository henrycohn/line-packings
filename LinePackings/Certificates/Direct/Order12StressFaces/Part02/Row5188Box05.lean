module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box05.box5188_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box05.box5188_5_gram30

/-! # Gram checks for row 5188 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_5_gram0 : Tree 12 := .split 17 0x2130321043713261213032107143326140312130321075a465b24371326121303210 2 9 (112494026408898) box5188_5_gram1 box5188_5_gram30
private theorem box5188_5_gram0_checked : box5188_5_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_5_start = true :=
  Tree.checkToFrom_split_eq box5188_5_gram0_run box5188_5_gram0_left_eq box5188_5_gram0_right_eq box5188_5_gram1_checked box5188_5_gram30_checked

def box5188_5 : CoherenceTree 12 := .box box5188_5_gram0

theorem box5188_5_checked : box5188_5.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5188_5_gram0)
    box5188_5_start_eq box5188_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
