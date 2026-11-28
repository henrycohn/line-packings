module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box07.box17549_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box07.box17549_7_gram4

/-! # Gram checks for row 17549 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17549_7_gram0 : Tree 12 := .split 6 0x213032102130321097a52130 1 5 (116139792878994) box17549_7_gram1 box17549_7_gram4
private theorem box17549_7_gram0_checked : box17549_7_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_7_start = true :=
  Tree.checkToFrom_split_eq box17549_7_gram0_run box17549_7_gram0_left_eq box17549_7_gram0_right_eq box17549_7_gram1_checked box17549_7_gram4_checked

def box17549_7 : CoherenceTree 12 := .box box17549_7_gram0

theorem box17549_7_checked : box17549_7.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17549_7_gram0)
    box17549_7_start_eq box17549_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
