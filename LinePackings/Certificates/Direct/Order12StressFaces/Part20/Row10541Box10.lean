module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10.box10541_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10.box10541_10_gram48

/-! # Gram checks for row 10541 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_10_gram0 : Tree 12 := .split 13 0x321070832130321087a321303210a38787a398baa38721303210 3 6 (116128698489512) box10541_10_gram1 box10541_10_gram48
private theorem box10541_10_gram0_checked : box10541_10_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_start = true :=
  Tree.checkToFrom_split_eq box10541_10_gram0_run box10541_10_gram0_left_eq box10541_10_gram0_right_eq box10541_10_gram1_checked box10541_10_gram48_checked

def box10541_10 : CoherenceTree 12 := .box box10541_10_gram0

theorem box10541_10_checked : box10541_10.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10541_10_gram0)
    box10541_10_start_eq box10541_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
