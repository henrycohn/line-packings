module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12.box10541_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12.box10541_12_gram48

/-! # Gram checks for row 10541 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_12_gram0 : Tree 12 := .split 13 0x70832130321087a321303210a38787a32130321098ba21303210 3 6 (117589355706549) box10541_12_gram1 box10541_12_gram48
private theorem box10541_12_gram0_checked : box10541_12_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_start = true :=
  Tree.checkToFrom_split_eq box10541_12_gram0_run box10541_12_gram0_left_eq box10541_12_gram0_right_eq box10541_12_gram1_checked box10541_12_gram48_checked

def box10541_12 : CoherenceTree 12 := .box box10541_12_gram0

theorem box10541_12_checked : box10541_12.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10541_12_gram0)
    box10541_12_start_eq box10541_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
