module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15.box14457_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15.box14457_15_gram26

/-! # Gram checks for row 14457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14457_15_gram0 : Tree 12 := .split 2 0xb6974381 4 7 (-103141253175654) box14457_15_gram1 box14457_15_gram26
private theorem box14457_15_gram0_checked : box14457_15_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_start = true :=
  Tree.checkToFrom_split_eq box14457_15_gram0_run box14457_15_gram0_left_eq box14457_15_gram0_right_eq box14457_15_gram1_checked box14457_15_gram26_checked

def box14457_15 : CoherenceTree 12 := .box box14457_15_gram0

theorem box14457_15_checked : box14457_15.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14457_15_gram0)
    box14457_15_start_eq box14457_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
