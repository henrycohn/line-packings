module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.box30498_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.box30498_5_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.box30498_5_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.box30498_5_gram46

/-! # Gram checks for row 30498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_5_gram3 : Tree 12 := .split 0 0x0 2 10 (-65738790323292) box30498_5_gram4 box30498_5_gram41
private theorem box30498_5_gram3_checked : box30498_5_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram3_run box30498_5_gram3_left_eq box30498_5_gram3_right_eq box30498_5_gram4_checked box30498_5_gram41_checked

def box30498_5_gram2 : Tree 12 := .split 0 0x0 5 10 (100682575136051) box30498_5_gram3 box30498_5_gram46
private theorem box30498_5_gram2_checked : box30498_5_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram2_run box30498_5_gram2_left_eq box30498_5_gram2_right_eq box30498_5_gram3_checked box30498_5_gram46_checked

def box30498_5_gram0 : Tree 12 := .split 3 0x549795746082 2 10 (-112494026408898) box30498_5_gram1 box30498_5_gram2
private theorem box30498_5_gram0_checked : box30498_5_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_start = true :=
  Tree.checkToFrom_split_eq box30498_5_gram0_run box30498_5_gram0_left_eq box30498_5_gram0_right_eq box30498_5_gram1_checked box30498_5_gram2_checked

def box30498_5 : CoherenceTree 12 := .box box30498_5_gram0

theorem box30498_5_checked : box30498_5.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30498_5_gram0)
    box30498_5_start_eq box30498_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
