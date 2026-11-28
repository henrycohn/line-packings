module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box05.box5498_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box05.box5498_5_gram56

/-! # Gram checks for row 5498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_5_gram0 : Tree 12 := .split 15 0x21303210b16371633261213032612130321076b32130b37675a432612130 2 8 (-112494026408898) box5498_5_gram1 box5498_5_gram56
private theorem box5498_5_gram0_checked : box5498_5_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_start = true :=
  Tree.checkToFrom_split_eq box5498_5_gram0_run box5498_5_gram0_left_eq box5498_5_gram0_right_eq box5498_5_gram1_checked box5498_5_gram56_checked

def box5498_5 : CoherenceTree 12 := .box box5498_5_gram0

theorem box5498_5_checked : box5498_5.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5498_5_gram0)
    box5498_5_start_eq box5498_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
