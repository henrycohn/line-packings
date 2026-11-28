module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14.box10541_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14.box10541_14_gram48

/-! # Gram checks for row 10541 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_14_gram0 : Tree 12 := .split 16 0x70832130321087a321303210a38787a321303210a3872130321098ba21303210 3 6 (119053892000608) box10541_14_gram1 box10541_14_gram48
private theorem box10541_14_gram0_checked : box10541_14_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_start = true :=
  Tree.checkToFrom_split_eq box10541_14_gram0_run box10541_14_gram0_left_eq box10541_14_gram0_right_eq box10541_14_gram1_checked box10541_14_gram48_checked

def box10541_14 : CoherenceTree 12 := .box box10541_14_gram0

theorem box10541_14_checked : box10541_14.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10541_14_gram0)
    box10541_14_start_eq box10541_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
