module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09.box27516_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09.box27516_9_gram20

/-! # Gram checks for row 27516 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_9_gram0 : Tree 12 := .split 1 0x9184 5 9 (-104439619001835) box27516_9_gram1 box27516_9_gram20
private theorem box27516_9_gram0_checked : box27516_9_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_start = true :=
  Tree.checkToFrom_split_eq box27516_9_gram0_run box27516_9_gram0_left_eq box27516_9_gram0_right_eq box27516_9_gram1_checked box27516_9_gram20_checked

def box27516_9 : CoherenceTree 12 := .box box27516_9_gram0

theorem box27516_9_checked : box27516_9.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27516_9_gram0)
    box27516_9_start_eq box27516_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
