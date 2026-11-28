module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13.box12271_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13.box12271_13_gram28

/-! # Gram checks for row 12271 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12271_13_gram0 : Tree 12 := .split 13 0xb285213082b5b285321082b5b285213082b564b9b3a8b1a4b052 0 11 (19696926516630) box12271_13_gram1 box12271_13_gram28
private theorem box12271_13_gram0_checked : box12271_13_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_start = true :=
  Tree.checkToFrom_split_eq box12271_13_gram0_run box12271_13_gram0_left_eq box12271_13_gram0_right_eq box12271_13_gram1_checked box12271_13_gram28_checked

def box12271_13 : CoherenceTree 12 := .box box12271_13_gram0

theorem box12271_13_checked : box12271_13.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12271_13_gram0)
    box12271_13_start_eq box12271_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
