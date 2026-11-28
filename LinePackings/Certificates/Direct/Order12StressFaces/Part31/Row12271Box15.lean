module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15.box12271_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15.box12271_15_gram42

/-! # Gram checks for row 12271 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12271_15_gram0 : Tree 12 := .split 16 0xb2852130321082b5b2852130321082b5b2852130321082b52130b1a4a083b052 0 11 (21395451713758) box12271_15_gram1 box12271_15_gram42
private theorem box12271_15_gram0_checked : box12271_15_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_start = true :=
  Tree.checkToFrom_split_eq box12271_15_gram0_run box12271_15_gram0_left_eq box12271_15_gram0_right_eq box12271_15_gram1_checked box12271_15_gram42_checked

def box12271_15 : CoherenceTree 12 := .box box12271_15_gram0

theorem box12271_15_checked : box12271_15.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12271_15_gram0)
    box12271_15_start_eq box12271_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
