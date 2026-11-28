module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09.box10541_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09.box10541_9_gram56

/-! # Gram checks for row 10541 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10541_9_gram0 : Tree 12 := .split 13 0x3210708321303210a38787a32130321098baa38787a321303210 3 6 (115399824534877) box10541_9_gram1 box10541_9_gram56
private theorem box10541_9_gram0_checked : box10541_9_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_start = true :=
  Tree.checkToFrom_split_eq box10541_9_gram0_run box10541_9_gram0_left_eq box10541_9_gram0_right_eq box10541_9_gram1_checked box10541_9_gram56_checked

def box10541_9 : CoherenceTree 12 := .box box10541_9_gram0

theorem box10541_9_checked : box10541_9.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10541_9_gram0)
    box10541_9_start_eq box10541_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
