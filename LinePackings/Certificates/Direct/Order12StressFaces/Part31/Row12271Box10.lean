module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10.box12271_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10.box12271_10_gram26

/-! # Gram checks for row 12271 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12271_10_gram0 : Tree 12 := .split 12 0xb28582b5b285213082b5b285321082b5b285213082b5b285 0 11 (17181417501436) box12271_10_gram1 box12271_10_gram26
private theorem box12271_10_gram0_checked : box12271_10_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_start = true :=
  Tree.checkToFrom_split_eq box12271_10_gram0_run box12271_10_gram0_left_eq box12271_10_gram0_right_eq box12271_10_gram1_checked box12271_10_gram26_checked

def box12271_10 : CoherenceTree 12 := .box box12271_10_gram0

theorem box12271_10_checked : box12271_10.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12271_10_gram0)
    box12271_10_start_eq box12271_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
