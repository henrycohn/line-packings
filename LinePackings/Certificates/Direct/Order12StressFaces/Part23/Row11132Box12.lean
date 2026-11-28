module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12.box11132_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12.box11132_12_gram26

/-! # Gram checks for row 11132 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11132_12_gram0 : Tree 12 := .split 4 0x82a4b384a3423210 4 7 (-129216384023914) box11132_12_gram1 box11132_12_gram26
private theorem box11132_12_gram0_checked : box11132_12_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_start = true :=
  Tree.checkToFrom_split_eq box11132_12_gram0_run box11132_12_gram0_left_eq box11132_12_gram0_right_eq box11132_12_gram1_checked box11132_12_gram26_checked

def box11132_12 : CoherenceTree 12 := .box box11132_12_gram0

theorem box11132_12_checked : box11132_12.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11132_12_gram0)
    box11132_12_start_eq box11132_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
