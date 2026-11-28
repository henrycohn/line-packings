module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box10.box30204_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box10.box30204_10_gram14

/-! # Gram checks for row 30204 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30204_10_gram0 : Tree 12 := .split 4 0x98a682a642a66194 3 4 (80868708554103) box30204_10_gram1 box30204_10_gram14
private theorem box30204_10_gram0_checked : box30204_10_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_10_start = true :=
  Tree.checkToFrom_split_eq box30204_10_gram0_run box30204_10_gram0_left_eq box30204_10_gram0_right_eq box30204_10_gram1_checked box30204_10_gram14_checked

def box30204_10 : CoherenceTree 12 := .box box30204_10_gram0

theorem box30204_10_checked : box30204_10.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30204_10_gram0)
    box30204_10_start_eq box30204_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
