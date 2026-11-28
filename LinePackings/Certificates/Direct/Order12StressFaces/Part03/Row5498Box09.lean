module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box09.box5498_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box09.box5498_9_gram76

/-! # Gram checks for row 5498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_9_gram0 : Tree 12 := .split 19 0xb1637163326121303210b37676b3326121303210326121303210b376b49575a4326121303210 2 8 (-115399824534878) box5498_9_gram1 box5498_9_gram76
private theorem box5498_9_gram0_checked : box5498_9_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_start = true :=
  Tree.checkToFrom_split_eq box5498_9_gram0_run box5498_9_gram0_left_eq box5498_9_gram0_right_eq box5498_9_gram1_checked box5498_9_gram76_checked

def box5498_9 : CoherenceTree 12 := .box box5498_9_gram0

theorem box5498_9_checked : box5498_9.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5498_9_gram0)
    box5498_9_start_eq box5498_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
