module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07.box10541_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07.box10541_7_gram44

/-! # Gram checks for row 10541 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_7_gram0 : Tree 12 := .split 16 0x3210708321303210a3872130321087a32130321098baa38787a3a08321303210 3 6 (113944985933378) box10541_7_gram1 box10541_7_gram44
private theorem box10541_7_gram0_checked : box10541_7_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_start = true :=
  Tree.checkToFrom_split_eq box10541_7_gram0_run box10541_7_gram0_left_eq box10541_7_gram0_right_eq box10541_7_gram1_checked box10541_7_gram44_checked

def box10541_7 : CoherenceTree 12 := .box box10541_7_gram0

theorem box10541_7_checked : box10541_7.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10541_7_gram0)
    box10541_7_start_eq box10541_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
