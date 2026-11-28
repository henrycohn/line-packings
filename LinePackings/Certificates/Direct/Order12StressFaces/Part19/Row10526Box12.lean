module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box12.box10526_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box12.box10526_12_gram6

/-! # Gram checks for row 10526 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10526_12_gram0 : Tree 12 := .split 4 0x2130a08372633260 4 7 (-115134239152676) box10526_12_gram1 box10526_12_gram6
private theorem box10526_12_gram0_checked : box10526_12_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_12_start = true :=
  Tree.checkToFrom_split_eq box10526_12_gram0_run box10526_12_gram0_left_eq box10526_12_gram0_right_eq box10526_12_gram1_checked box10526_12_gram6_checked

def box10526_12 : CoherenceTree 12 := .box box10526_12_gram0

theorem box10526_12_checked : box10526_12.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10526_12_gram0)
    box10526_12_start_eq box10526_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
