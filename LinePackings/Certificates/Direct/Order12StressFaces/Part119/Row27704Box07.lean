module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07.box27704_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07.box27704_7_gram32

/-! # Gram checks for row 27704 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_7_gram0 : Tree 12 := .split 7 0x321021303210a6b586b365b3b963 0 8 (116139792878994) box27704_7_gram1 box27704_7_gram32
private theorem box27704_7_gram0_checked : box27704_7_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_start = true :=
  Tree.checkToFrom_split_eq box27704_7_gram0_run box27704_7_gram0_left_eq box27704_7_gram0_right_eq box27704_7_gram1_checked box27704_7_gram32_checked

def box27704_7 : CoherenceTree 12 := .box box27704_7_gram0

theorem box27704_7_checked : box27704_7.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27704_7_gram0)
    box27704_7_start_eq box27704_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
