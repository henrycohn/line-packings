module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box07.box23791_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box07.box23791_7_gram22

/-! # Gram checks for row 23791 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_7_gram0 : Tree 12 := .split 2 0x21657382 0 7 (120527042369204) box23791_7_gram1 box23791_7_gram22
private theorem box23791_7_gram0_checked : box23791_7_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_7_start = true :=
  Tree.checkToFrom_split_eq box23791_7_gram0_run box23791_7_gram0_left_eq box23791_7_gram0_right_eq box23791_7_gram1_checked box23791_7_gram22_checked

def box23791_7 : CoherenceTree 12 := .box box23791_7_gram0

theorem box23791_7_checked : box23791_7.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23791_7_gram0)
    box23791_7_start_eq box23791_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
