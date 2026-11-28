module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08.box10569_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08.box10569_8_gram12

/-! # Gram checks for row 10569 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10569_8_gram0 : Tree 12 := .split 18 0xa041403143802130321091a451a4a1744031438021303210a197a0834371403121303210 4 11 (-114671920349500) box10569_8_gram1 box10569_8_gram12
private theorem box10569_8_gram0_checked : box10569_8_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_start = true :=
  Tree.checkToFrom_split_eq box10569_8_gram0_run box10569_8_gram0_left_eq box10569_8_gram0_right_eq box10569_8_gram1_checked box10569_8_gram12_checked

def box10569_8 : CoherenceTree 12 := .box box10569_8_gram0

theorem box10569_8_checked : box10569_8.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10569_8_gram0)
    box10569_8_start_eq box10569_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
