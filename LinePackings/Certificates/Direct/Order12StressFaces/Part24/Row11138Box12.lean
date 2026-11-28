module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12.box11138_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12.box11138_12_gram26

/-! # Gram checks for row 11138 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11138_12_gram0 : Tree 12 := .split 2 0xa0427261 4 7 (-129216384023914) box11138_12_gram1 box11138_12_gram26
private theorem box11138_12_gram0_checked : box11138_12_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_start = true :=
  Tree.checkToFrom_split_eq box11138_12_gram0_run box11138_12_gram0_left_eq box11138_12_gram0_right_eq box11138_12_gram1_checked box11138_12_gram26_checked

def box11138_12 : CoherenceTree 12 := .box box11138_12_gram0

theorem box11138_12_checked : box11138_12.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11138_12_gram0)
    box11138_12_start_eq box11138_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
