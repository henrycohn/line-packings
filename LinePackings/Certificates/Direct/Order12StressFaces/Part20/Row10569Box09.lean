module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09.box10569_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09.box10569_9_gram14

/-! # Gram checks for row 10569 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10569_9_gram0 : Tree 12 := .split 12 0xa0412130321091a451a4a17421303210b4a8a19792a6a083 4 11 (-114872357371954) box10569_9_gram1 box10569_9_gram14
private theorem box10569_9_gram0_checked : box10569_9_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_start = true :=
  Tree.checkToFrom_split_eq box10569_9_gram0_run box10569_9_gram0_left_eq box10569_9_gram0_right_eq box10569_9_gram1_checked box10569_9_gram14_checked

def box10569_9 : CoherenceTree 12 := .box box10569_9_gram0

theorem box10569_9_checked : box10569_9.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10569_9_gram0)
    box10569_9_start_eq box10569_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
