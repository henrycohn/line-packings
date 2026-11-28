module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06.box10541_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06.box10541_6_gram42

/-! # Gram checks for row 10541 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_6_gram0 : Tree 12 := .split 13 0x87a3708321303210a38787a32130321098baa387a08321303210 3 6 (113219021286510) box10541_6_gram1 box10541_6_gram42
private theorem box10541_6_gram0_checked : box10541_6_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_start = true :=
  Tree.checkToFrom_split_eq box10541_6_gram0_run box10541_6_gram0_left_eq box10541_6_gram0_right_eq box10541_6_gram1_checked box10541_6_gram42_checked

def box10541_6 : CoherenceTree 12 := .box box10541_6_gram0

theorem box10541_6_checked : box10541_6.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10541_6_gram0)
    box10541_6_start_eq box10541_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
