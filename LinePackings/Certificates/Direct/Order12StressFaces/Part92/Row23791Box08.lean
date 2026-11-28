module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08.box23791_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08.box23791_8_gram24

/-! # Gram checks for row 23791 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_8_gram0 : Tree 12 := .split 2 0x73822160 0 7 (121448180767880) box23791_8_gram1 box23791_8_gram24
private theorem box23791_8_gram0_checked : box23791_8_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_start = true :=
  Tree.checkToFrom_split_eq box23791_8_gram0_run box23791_8_gram0_left_eq box23791_8_gram0_right_eq box23791_8_gram1_checked box23791_8_gram24_checked

def box23791_8 : CoherenceTree 12 := .box box23791_8_gram0

theorem box23791_8_checked : box23791_8.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23791_8_gram0)
    box23791_8_start_eq box23791_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
