module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14.box10569_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14.box10569_14_gram14

/-! # Gram checks for row 10569 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10569_14_gram0 : Tree 12 := .split 15 0xa0412130321061a991a451a4a17421303210b4a8b3a8a19792a6a0832130 4 11 (-115280204358798) box10569_14_gram1 box10569_14_gram14
private theorem box10569_14_gram0_checked : box10569_14_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_start = true :=
  Tree.checkToFrom_split_eq box10569_14_gram0_run box10569_14_gram0_left_eq box10569_14_gram0_right_eq box10569_14_gram1_checked box10569_14_gram14_checked

def box10569_14 : CoherenceTree 12 := .box box10569_14_gram0

theorem box10569_14_checked : box10569_14.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10569_14_gram0)
    box10569_14_start_eq box10569_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
