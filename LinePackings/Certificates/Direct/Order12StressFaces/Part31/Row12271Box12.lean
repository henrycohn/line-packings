module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12.box12271_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12.box12271_12_gram26

/-! # Gram checks for row 12271 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12271_12_gram0 : Tree 12 := .split 13 0xb2852130321082b5b285213064b982b5b285b375b1a4a083b052 0 11 (18854127303719) box12271_12_gram1 box12271_12_gram26
private theorem box12271_12_gram0_checked : box12271_12_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_start = true :=
  Tree.checkToFrom_split_eq box12271_12_gram0_run box12271_12_gram0_left_eq box12271_12_gram0_right_eq box12271_12_gram1_checked box12271_12_gram26_checked

def box12271_12 : CoherenceTree 12 := .box box12271_12_gram0

theorem box12271_12_checked : box12271_12.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12271_12_gram0)
    box12271_12_start_eq box12271_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
