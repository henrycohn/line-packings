module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14.box12271_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14.box12271_14_gram34

/-! # Gram checks for row 12271 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12271_14_gram0 : Tree 12 := .split 15 0xb2852130321082b5b285213082b5b2853210b3a882b5b1a4a083b0524031 0 11 (20544032110176) box12271_14_gram1 box12271_14_gram34
private theorem box12271_14_gram0_checked : box12271_14_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_start = true :=
  Tree.checkToFrom_split_eq box12271_14_gram0_run box12271_14_gram0_left_eq box12271_14_gram0_right_eq box12271_14_gram1_checked box12271_14_gram34_checked

def box12271_14 : CoherenceTree 12 := .box box12271_14_gram0

theorem box12271_14_checked : box12271_14.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12271_14_gram0)
    box12271_14_start_eq box12271_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
