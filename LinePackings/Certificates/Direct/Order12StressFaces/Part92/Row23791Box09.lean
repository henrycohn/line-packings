module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09.box23791_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09.box23791_9_gram32

/-! # Gram checks for row 23791 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_9_gram0 : Tree 12 := .split 1 0x7382 0 7 (122368685581373) box23791_9_gram1 box23791_9_gram32
private theorem box23791_9_gram0_checked : box23791_9_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_start = true :=
  Tree.checkToFrom_split_eq box23791_9_gram0_run box23791_9_gram0_left_eq box23791_9_gram0_right_eq box23791_9_gram1_checked box23791_9_gram32_checked

def box23791_9 : CoherenceTree 12 := .box box23791_9_gram0

theorem box23791_9_checked : box23791_9.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23791_9_gram0)
    box23791_9_start_eq box23791_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
