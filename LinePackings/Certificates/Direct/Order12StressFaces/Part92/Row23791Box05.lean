module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box05.box23791_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box05.box23791_5_gram16

/-! # Gram checks for row 23791 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_5_gram0 : Tree 12 := .split 2 0x21602130 0 7 (118685836862441) box23791_5_gram1 box23791_5_gram16
private theorem box23791_5_gram0_checked : box23791_5_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_start = true :=
  Tree.checkToFrom_split_eq box23791_5_gram0_run box23791_5_gram0_left_eq box23791_5_gram0_right_eq box23791_5_gram1_checked box23791_5_gram16_checked

def box23791_5 : CoherenceTree 12 := .box box23791_5_gram0

theorem box23791_5_checked : box23791_5.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23791_5_gram0)
    box23791_5_start_eq box23791_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
