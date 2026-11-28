module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06.box23791_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06.box23791_6_gram20

/-! # Gram checks for row 23791 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_6_gram0 : Tree 12 := .split 1 0x2160 0 7 (119606036366248) box23791_6_gram1 box23791_6_gram20
private theorem box23791_6_gram0_checked : box23791_6_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_start = true :=
  Tree.checkToFrom_split_eq box23791_6_gram0_run box23791_6_gram0_left_eq box23791_6_gram0_right_eq box23791_6_gram1_checked box23791_6_gram20_checked

def box23791_6 : CoherenceTree 12 := .box box23791_6_gram0

theorem box23791_6_checked : box23791_6.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23791_6_gram0)
    box23791_6_start_eq box23791_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
