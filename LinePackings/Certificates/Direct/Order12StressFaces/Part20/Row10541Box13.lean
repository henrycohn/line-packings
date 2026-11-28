module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13.box10541_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13.box10541_13_gram52

/-! # Gram checks for row 10541 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_13_gram0 : Tree 12 := .split 15 0x87a370833210a38787a321303210a38787a32130321098baa38787a32130 3 6 (118321138968950) box10541_13_gram1 box10541_13_gram52
private theorem box10541_13_gram0_checked : box10541_13_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_start = true :=
  Tree.checkToFrom_split_eq box10541_13_gram0_run box10541_13_gram0_left_eq box10541_13_gram0_right_eq box10541_13_gram1_checked box10541_13_gram52_checked

def box10541_13 : CoherenceTree 12 := .box box10541_13_gram0

theorem box10541_13_checked : box10541_13.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10541_13_gram0)
    box10541_13_start_eq box10541_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
