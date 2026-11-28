module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box08.box17606_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box08.box17606_8_gram10

/-! # Gram checks for row 17606 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17606_8_gram0 : Tree 12 := .split 4 0x2130321021303210 0 5 (116833522949415) box17606_8_gram1 box17606_8_gram10
private theorem box17606_8_gram0_checked : box17606_8_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_start = true :=
  Tree.checkToFrom_split_eq box17606_8_gram0_run box17606_8_gram0_left_eq box17606_8_gram0_right_eq box17606_8_gram1_checked box17606_8_gram10_checked

def box17606_8 : CoherenceTree 12 := .box box17606_8_gram0

theorem box17606_8_checked : box17606_8.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17606_8_gram0)
    box17606_8_start_eq box17606_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
