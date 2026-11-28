module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06.box27704_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06.box27704_6_gram28

/-! # Gram checks for row 27704 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_6_gram0 : Tree 12 := .split 5 0x32102130a6b565b3b963 0 8 (115447380884958) box27704_6_gram1 box27704_6_gram28
private theorem box27704_6_gram0_checked : box27704_6_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_start = true :=
  Tree.checkToFrom_split_eq box27704_6_gram0_run box27704_6_gram0_left_eq box27704_6_gram0_right_eq box27704_6_gram1_checked box27704_6_gram28_checked

def box27704_6 : CoherenceTree 12 := .box box27704_6_gram0

theorem box27704_6_checked : box27704_6.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27704_6_gram0)
    box27704_6_start_eq box27704_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
