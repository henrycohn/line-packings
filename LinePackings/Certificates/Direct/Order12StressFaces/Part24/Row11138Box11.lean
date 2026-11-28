module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11.box11138_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11.box11138_11_gram24

/-! # Gram checks for row 11138 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11138_11_gram0 : Tree 12 := .split 2 0xa0427261 4 7 (-128646254042440) box11138_11_gram1 box11138_11_gram24
private theorem box11138_11_gram0_checked : box11138_11_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_start = true :=
  Tree.checkToFrom_split_eq box11138_11_gram0_run box11138_11_gram0_left_eq box11138_11_gram0_right_eq box11138_11_gram1_checked box11138_11_gram24_checked

def box11138_11 : CoherenceTree 12 := .box box11138_11_gram0

theorem box11138_11_checked : box11138_11.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11138_11_gram0)
    box11138_11_start_eq box11138_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
