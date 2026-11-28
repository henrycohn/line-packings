module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box12.box10569_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box12.box10569_12_gram14

/-! # Gram checks for row 10569 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10569_12_gram0 : Tree 12 := .split 12 0x21303210a0412130321091a451a4a174b4a8a19792a6a083 4 11 (-115134239152676) box10569_12_gram1 box10569_12_gram14
private theorem box10569_12_gram0_checked : box10569_12_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_start = true :=
  Tree.checkToFrom_split_eq box10569_12_gram0_run box10569_12_gram0_left_eq box10569_12_gram0_right_eq box10569_12_gram1_checked box10569_12_gram14_checked

def box10569_12 : CoherenceTree 12 := .box box10569_12_gram0

theorem box10569_12_checked : box10569_12.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10569_12_gram0)
    box10569_12_start_eq box10569_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
