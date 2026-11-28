module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box08.box5498_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box08.box5498_8_gram76

/-! # Gram checks for row 5498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_8_gram0 : Tree 12 := .split 10 0xb16371633261213076b33261b376b49575a476b3 2 8 (-114671920349500) box5498_8_gram1 box5498_8_gram76
private theorem box5498_8_gram0_checked : box5498_8_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_start = true :=
  Tree.checkToFrom_split_eq box5498_8_gram0_run box5498_8_gram0_left_eq box5498_8_gram0_right_eq box5498_8_gram1_checked box5498_8_gram76_checked

def box5498_8 : CoherenceTree 12 := .box box5498_8_gram0

theorem box5498_8_checked : box5498_8.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5498_8_gram0)
    box5498_8_start_eq box5498_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
