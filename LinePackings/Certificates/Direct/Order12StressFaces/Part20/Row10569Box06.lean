module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box06.box10569_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box06.box10569_6_gram12

/-! # Gram checks for row 10569 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10569_6_gram0 : Tree 12 := .split 10 0xa0412130321091a451a4a17421303210a197a083 4 11 (-113219021286511) box10569_6_gram1 box10569_6_gram12
private theorem box10569_6_gram0_checked : box10569_6_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_start = true :=
  Tree.checkToFrom_split_eq box10569_6_gram0_run box10569_6_gram0_left_eq box10569_6_gram0_right_eq box10569_6_gram1_checked box10569_6_gram12_checked

def box10569_6 : CoherenceTree 12 := .box box10569_6_gram0

theorem box10569_6_checked : box10569_6.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10569_6_gram0)
    box10569_6_start_eq box10569_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
