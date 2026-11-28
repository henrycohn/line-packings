module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08.box10541_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08.box10541_8_gram52

/-! # Gram checks for row 10541 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_8_gram0 : Tree 12 := .split 12 0x321070832130321087a32130321098baa38787a321303210 3 6 (114671920349500) box10541_8_gram1 box10541_8_gram52
private theorem box10541_8_gram0_checked : box10541_8_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_start = true :=
  Tree.checkToFrom_split_eq box10541_8_gram0_run box10541_8_gram0_left_eq box10541_8_gram0_right_eq box10541_8_gram1_checked box10541_8_gram52_checked

def box10541_8 : CoherenceTree 12 := .box box10541_8_gram0

theorem box10541_8_checked : box10541_8.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10541_8_gram0)
    box10541_8_start_eq box10541_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
