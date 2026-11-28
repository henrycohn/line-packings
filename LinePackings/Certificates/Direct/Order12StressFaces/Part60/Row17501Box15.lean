module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15.box17501_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15.box17501_15_gram32

/-! # Gram checks for row 17501 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17501_15_gram0 : Tree 12 := .split 4 0x32804265438184b2 3 6 (-119787614801521) box17501_15_gram1 box17501_15_gram32
private theorem box17501_15_gram0_checked : box17501_15_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_start = true :=
  Tree.checkToFrom_split_eq box17501_15_gram0_run box17501_15_gram0_left_eq box17501_15_gram0_right_eq box17501_15_gram1_checked box17501_15_gram32_checked

def box17501_15 : CoherenceTree 12 := .box box17501_15_gram0

theorem box17501_15_checked : box17501_15.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17501_15_gram0)
    box17501_15_start_eq box17501_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
