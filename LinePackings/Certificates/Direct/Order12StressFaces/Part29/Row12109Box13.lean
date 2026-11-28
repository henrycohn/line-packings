module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13.box12109_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13.box12109_13_gram34

/-! # Gram checks for row 12109 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12109_13_gram0 : Tree 12 := .split 7 0x403175b8a8976497a8b591744371 2 8 (-118321138968951) box12109_13_gram1 box12109_13_gram34
private theorem box12109_13_gram0_checked : box12109_13_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_start = true :=
  Tree.checkToFrom_split_eq box12109_13_gram0_run box12109_13_gram0_left_eq box12109_13_gram0_right_eq box12109_13_gram1_checked box12109_13_gram34_checked

def box12109_13 : CoherenceTree 12 := .box box12109_13_gram0

theorem box12109_13_checked : box12109_13.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12109_13_gram0)
    box12109_13_start_eq box12109_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
