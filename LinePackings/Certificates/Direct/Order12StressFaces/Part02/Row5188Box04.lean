module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box04.box5188_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box04.box5188_4_gram28

/-! # Gram checks for row 5188 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_4_gram0 : Tree 12 := .split 23 0x21303210437132614031213032107143437132612130321032612130321021303210b48575a4714365b232612130 2 9 (111770001300543) box5188_4_gram1 box5188_4_gram28
private theorem box5188_4_gram0_checked : box5188_4_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_4_start = true :=
  Tree.checkToFrom_split_eq box5188_4_gram0_run box5188_4_gram0_left_eq box5188_4_gram0_right_eq box5188_4_gram1_checked box5188_4_gram28_checked

def box5188_4 : CoherenceTree 12 := .box box5188_4_gram0

theorem box5188_4_checked : box5188_4.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5188_4_gram0)
    box5188_4_start_eq box5188_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
