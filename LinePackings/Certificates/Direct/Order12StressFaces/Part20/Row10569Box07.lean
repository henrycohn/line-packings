module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07.box10569_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07.box10569_7_gram12

/-! # Gram checks for row 10569 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10569_7_gram0 : Tree 12 := .split 14 0xa0412130321061a991a451a4a17421303210b3a8a197a08321303210 4 11 (-113944985933378) box10569_7_gram1 box10569_7_gram12
private theorem box10569_7_gram0_checked : box10569_7_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_start = true :=
  Tree.checkToFrom_split_eq box10569_7_gram0_run box10569_7_gram0_left_eq box10569_7_gram0_right_eq box10569_7_gram1_checked box10569_7_gram12_checked

def box10569_7 : CoherenceTree 12 := .box box10569_7_gram0

theorem box10569_7_checked : box10569_7.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10569_7_gram0)
    box10569_7_start_eq box10569_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
