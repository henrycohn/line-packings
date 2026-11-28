module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box09.box22006_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box09.box22006_9_gram4

/-! # Gram checks for row 22006 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22006_9_gram0 : Tree 12 := .split 16 0x2153805150212130321021533210a3977385718561852153a042946021303210 7 11 (-116026646068587) box22006_9_gram1 box22006_9_gram4
private theorem box22006_9_gram0_checked : box22006_9_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_start = true :=
  Tree.checkToFrom_split_eq box22006_9_gram0_run box22006_9_gram0_left_eq box22006_9_gram0_right_eq box22006_9_gram1_checked box22006_9_gram4_checked

def box22006_9 : CoherenceTree 12 := .box box22006_9_gram0

theorem box22006_9_checked : box22006_9.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22006_9_gram0)
    box22006_9_start_eq box22006_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
