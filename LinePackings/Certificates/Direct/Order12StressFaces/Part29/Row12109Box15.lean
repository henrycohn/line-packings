module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15.box12109_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15.box12109_15_gram36

/-! # Gram checks for row 12109 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12109_15_gram0 : Tree 12 := .split 7 0x75b8a8976497a8b5917443714031 2 8 (-119787614801521) box12109_15_gram1 box12109_15_gram36
private theorem box12109_15_gram0_checked : box12109_15_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_start = true :=
  Tree.checkToFrom_split_eq box12109_15_gram0_run box12109_15_gram0_left_eq box12109_15_gram0_right_eq box12109_15_gram1_checked box12109_15_gram36_checked

def box12109_15 : CoherenceTree 12 := .box box12109_15_gram0

theorem box12109_15_checked : box12109_15.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12109_15_gram0)
    box12109_15_start_eq box12109_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
