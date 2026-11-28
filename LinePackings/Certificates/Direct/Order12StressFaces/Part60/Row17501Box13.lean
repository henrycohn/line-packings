module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.box17501_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.box17501_13_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.box17501_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.box17501_13_gram32

/-! # Gram checks for row 17501 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17501_13_gram2 : Tree 12 := .split 0 0x0 3 6 (-163640562402262) box17501_13_gram3 box17501_13_gram10
private theorem box17501_13_gram2_checked : box17501_13_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram2_run box17501_13_gram2_left_eq box17501_13_gram2_right_eq box17501_13_gram3_checked box17501_13_gram10_checked

def box17501_13_gram1 : Tree 12 := .split 0 0x0 2 3 (78097984525596) box17501_13_gram2 box17501_13_gram31
private theorem box17501_13_gram1_checked : box17501_13_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram1_run box17501_13_gram1_left_eq box17501_13_gram1_right_eq box17501_13_gram2_checked box17501_13_gram31_checked

def box17501_13_gram0 : Tree 12 := .split 7 0x32804265438197a5649584b27382 3 6 (-118321138968951) box17501_13_gram1 box17501_13_gram32
private theorem box17501_13_gram0_checked : box17501_13_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_start = true :=
  Tree.checkToFrom_split_eq box17501_13_gram0_run box17501_13_gram0_left_eq box17501_13_gram0_right_eq box17501_13_gram1_checked box17501_13_gram32_checked

def box17501_13 : CoherenceTree 12 := .box box17501_13_gram0

theorem box17501_13_checked : box17501_13.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17501_13_gram0)
    box17501_13_start_eq box17501_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
