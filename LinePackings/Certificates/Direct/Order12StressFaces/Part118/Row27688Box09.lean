module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box09.box27688_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box09.box27688_9_gram16

/-! # Gram checks for row 27688 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27688_9_gram0 : Tree 12 := .split 9 0x97b476b24351321073a8b27676b254812130 1 7 (-114872357371954) box27688_9_gram1 box27688_9_gram16
private theorem box27688_9_gram0_checked : box27688_9_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_start = true :=
  Tree.checkToFrom_split_eq box27688_9_gram0_run box27688_9_gram0_left_eq box27688_9_gram0_right_eq box27688_9_gram1_checked box27688_9_gram16_checked

def box27688_9 : CoherenceTree 12 := .box box27688_9_gram0

theorem box27688_9_checked : box27688_9.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27688_9_gram0)
    box27688_9_start_eq box27688_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
