module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11.box10541_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11.box10541_11_gram50

/-! # Gram checks for row 10541 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_11_gram0 : Tree 12 := .split 15 0x32102130321087a3708321303210a38787a32130321098baa38787a32130 3 6 (116858542213402) box10541_11_gram1 box10541_11_gram50
private theorem box10541_11_gram0_checked : box10541_11_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_start = true :=
  Tree.checkToFrom_split_eq box10541_11_gram0_run box10541_11_gram0_left_eq box10541_11_gram0_right_eq box10541_11_gram1_checked box10541_11_gram50_checked

def box10541_11 : CoherenceTree 12 := .box box10541_11_gram0

theorem box10541_11_checked : box10541_11.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10541_11_gram0)
    box10541_11_start_eq box10541_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
