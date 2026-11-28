module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13.box11394_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13.box11394_13_gram12

/-! # Gram checks for row 11394 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11394_13_gram0 : Tree 12 := .split 16 0x40313270b4a9a2b6b27681434381a4b9b4a9b384a384a1848143b372a372b072 5 11 (-98294842694564) box11394_13_gram1 box11394_13_gram12
private theorem box11394_13_gram0_checked : box11394_13_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_start = true :=
  Tree.checkToFrom_split_eq box11394_13_gram0_run box11394_13_gram0_left_eq box11394_13_gram0_right_eq box11394_13_gram1_checked box11394_13_gram12_checked

def box11394_13 : CoherenceTree 12 := .box box11394_13_gram0

theorem box11394_13_checked : box11394_13.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11394_13_gram0)
    box11394_13_start_eq box11394_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
