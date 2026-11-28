module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08.box27704_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08.box27704_8_gram38

/-! # Gram checks for row 27704 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_8_gram0 : Tree 12 := .split 3 0x65b3b9633210 0 8 (116833522949415) box27704_8_gram1 box27704_8_gram38
private theorem box27704_8_gram0_checked : box27704_8_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_start = true :=
  Tree.checkToFrom_split_eq box27704_8_gram0_run box27704_8_gram0_left_eq box27704_8_gram0_right_eq box27704_8_gram1_checked box27704_8_gram38_checked

def box27704_8 : CoherenceTree 12 := .box box27704_8_gram0

theorem box27704_8_checked : box27704_8.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27704_8_gram0)
    box27704_8_start_eq box27704_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
