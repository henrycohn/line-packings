module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13.box10569_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13.box10569_13_gram14

/-! # Gram checks for row 10569 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10569_13_gram0 : Tree 12 := .split 11 0xa0412130321061a991a4a1742130b4a8a19792a6a083 4 11 (-115210183657350) box10569_13_gram1 box10569_13_gram14
private theorem box10569_13_gram0_checked : box10569_13_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_start = true :=
  Tree.checkToFrom_split_eq box10569_13_gram0_run box10569_13_gram0_left_eq box10569_13_gram0_right_eq box10569_13_gram1_checked box10569_13_gram14_checked

def box10569_13 : CoherenceTree 12 := .box box10569_13_gram0

theorem box10569_13_checked : box10569_13.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10569_13_gram0)
    box10569_13_start_eq box10569_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
