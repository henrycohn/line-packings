module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box09.box17549_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box09.box17549_9_gram4

/-! # Gram checks for row 17549 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17549_9_gram0 : Tree 12 := .split 0 0x0 1 5 (117528569079968) box17549_9_gram1 box17549_9_gram4
private theorem box17549_9_gram0_checked : box17549_9_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_start = true :=
  Tree.checkToFrom_split_eq box17549_9_gram0_run box17549_9_gram0_left_eq box17549_9_gram0_right_eq box17549_9_gram1_checked box17549_9_gram4_checked

def box17549_9 : CoherenceTree 12 := .box box17549_9_gram0

theorem box17549_9_checked : box17549_9.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17549_9_gram0)
    box17549_9_start_eq box17549_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
