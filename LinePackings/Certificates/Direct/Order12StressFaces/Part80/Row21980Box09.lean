module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box09.box21980_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box09.box21980_9_gram28

/-! # Gram checks for row 21980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21980_9_gram0 : Tree 12 := .split 1 0x6185 1 6 (-95905357529278) box21980_9_gram1 box21980_9_gram28
private theorem box21980_9_gram0_checked : box21980_9_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_start = true :=
  Tree.checkToFrom_split_eq box21980_9_gram0_run box21980_9_gram0_left_eq box21980_9_gram0_right_eq box21980_9_gram1_checked box21980_9_gram28_checked

def box21980_9 : CoherenceTree 12 := .box box21980_9_gram0

theorem box21980_9_checked : box21980_9.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21980_9_gram0)
    box21980_9_start_eq box21980_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
