module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08.box30343_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08.box30343_8_gram20

/-! # Gram checks for row 30343 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_8_gram0 : Tree 12 := .split 9 0x74ba6398ba86a9b471b4b154719354b17230 1 7 (-78781724858182) box30343_8_gram1 box30343_8_gram20
private theorem box30343_8_gram0_checked : box30343_8_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_start = true :=
  Tree.checkToFrom_split_eq box30343_8_gram0_run box30343_8_gram0_left_eq box30343_8_gram0_right_eq box30343_8_gram1_checked box30343_8_gram20_checked

def box30343_8 : CoherenceTree 12 := .box box30343_8_gram0

theorem box30343_8_checked : box30343_8.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30343_8_gram0)
    box30343_8_start_eq box30343_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
