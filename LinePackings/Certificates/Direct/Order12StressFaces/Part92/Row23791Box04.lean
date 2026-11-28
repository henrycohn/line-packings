module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box04.box23791_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box04.box23791_4_gram14

/-! # Gram checks for row 23791 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_4_gram0 : Tree 12 := .split 6 0x216573826152216021303210 0 7 (117767039395453) box23791_4_gram1 box23791_4_gram14
private theorem box23791_4_gram0_checked : box23791_4_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_start = true :=
  Tree.checkToFrom_split_eq box23791_4_gram0_run box23791_4_gram0_left_eq box23791_4_gram0_right_eq box23791_4_gram1_checked box23791_4_gram14_checked

def box23791_4 : CoherenceTree 12 := .box box23791_4_gram0

theorem box23791_4_checked : box23791_4.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23791_4_gram0)
    box23791_4_start_eq box23791_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
