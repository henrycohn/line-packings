module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box14.box10526_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box14.box10526_14_gram4

/-! # Gram checks for row 10526 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10526_14_gram0 : Tree 12 := .split 4 0x7263326021303210 4 7 (-115280204358798) box10526_14_gram1 box10526_14_gram4
private theorem box10526_14_gram0_checked : box10526_14_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_start = true :=
  Tree.checkToFrom_split_eq box10526_14_gram0_run box10526_14_gram0_left_eq box10526_14_gram0_right_eq box10526_14_gram1_checked box10526_14_gram4_checked

def box10526_14 : CoherenceTree 12 := .box box10526_14_gram0

theorem box10526_14_checked : box10526_14.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10526_14_gram0)
    box10526_14_start_eq box10526_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
