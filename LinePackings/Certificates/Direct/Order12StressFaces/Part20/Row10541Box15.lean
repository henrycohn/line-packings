module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15.box10541_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15.box10541_15_gram52

/-! # Gram checks for row 10541 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_15_gram0 : Tree 12 := .split 14 0x7083321087a321303210a38787a32130321098baa387a08321303210 3 6 (119787614801520) box10541_15_gram1 box10541_15_gram52
private theorem box10541_15_gram0_checked : box10541_15_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_start = true :=
  Tree.checkToFrom_split_eq box10541_15_gram0_run box10541_15_gram0_left_eq box10541_15_gram0_right_eq box10541_15_gram1_checked box10541_15_gram52_checked

def box10541_15 : CoherenceTree 12 := .box box10541_15_gram0

theorem box10541_15_checked : box10541_15.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10541_15_gram0)
    box10541_15_start_eq box10541_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
