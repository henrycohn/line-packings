module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15.box10544_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15.box10544_15_gram24

/-! # Gram checks for row 10544 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10544_15_gram0 : Tree 12 := .split 19 0x403121304310321021303210403121304310321040312130321085b682b6a083908343912130 7 8 (113461056557218) box10544_15_gram1 box10544_15_gram24
private theorem box10544_15_gram0_checked : box10544_15_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_start = true :=
  Tree.checkToFrom_split_eq box10544_15_gram0_run box10544_15_gram0_left_eq box10544_15_gram0_right_eq box10544_15_gram1_checked box10544_15_gram24_checked

def box10544_15 : CoherenceTree 12 := .box box10544_15_gram0

theorem box10544_15_checked : box10544_15.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10544_15_gram0)
    box10544_15_start_eq box10544_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
