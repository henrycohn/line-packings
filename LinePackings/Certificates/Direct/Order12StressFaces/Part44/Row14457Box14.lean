module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14.box14457_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14.box14457_14_gram24

/-! # Gram checks for row 14457 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14457_14_gram0 : Tree 12 := .split 5 0x4081b697a06343817230 4 7 (-104521073367484) box14457_14_gram1 box14457_14_gram24
private theorem box14457_14_gram0_checked : box14457_14_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_start = true :=
  Tree.checkToFrom_split_eq box14457_14_gram0_run box14457_14_gram0_left_eq box14457_14_gram0_right_eq box14457_14_gram1_checked box14457_14_gram24_checked

def box14457_14 : CoherenceTree 12 := .box box14457_14_gram0

theorem box14457_14_checked : box14457_14.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box14457_14_gram0)
    box14457_14_start_eq box14457_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
