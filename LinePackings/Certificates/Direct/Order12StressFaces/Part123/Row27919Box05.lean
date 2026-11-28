module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.box27919_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.box27919_5_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.box27919_5_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.box27919_5_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.box27919_5_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.box27919_5_gram114

/-! # Gram checks for row 27919 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_5_gram60 : Tree 12 := .split 0 0x0 1 7 (-89116408366095) box27919_5_gram61 box27919_5_gram76
private theorem box27919_5_gram60_checked : box27919_5_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram60_run box27919_5_gram60_left_eq box27919_5_gram60_right_eq box27919_5_gram61_checked box27919_5_gram76_checked

def box27919_5_gram26 : Tree 12 := .split 0 0x0 3 7 (65738790323292) box27919_5_gram27 box27919_5_gram60
private theorem box27919_5_gram26_checked : box27919_5_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram26_run box27919_5_gram26_left_eq box27919_5_gram26_right_eq box27919_5_gram27_checked box27919_5_gram60_checked

def box27919_5_gram25 : Tree 12 := .split 0 0x0 1 7 (-65738790323292) box27919_5_gram26 box27919_5_gram103
private theorem box27919_5_gram25_checked : box27919_5_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram25_run box27919_5_gram25_left_eq box27919_5_gram25_right_eq box27919_5_gram26_checked box27919_5_gram103_checked

def box27919_5_gram24 : Tree 12 := .split 0 0x0 3 7 (112494026408898) box27919_5_gram25 box27919_5_gram114
private theorem box27919_5_gram24_checked : box27919_5_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram24_run box27919_5_gram24_left_eq box27919_5_gram24_right_eq box27919_5_gram25_checked box27919_5_gram114_checked

def box27919_5_gram0 : Tree 12 := .split 4 0x92b5b095b1525021 1 7 (-112494026408898) box27919_5_gram1 box27919_5_gram24
private theorem box27919_5_gram0_checked : box27919_5_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_start = true :=
  Tree.checkToFrom_split_eq box27919_5_gram0_run box27919_5_gram0_left_eq box27919_5_gram0_right_eq box27919_5_gram1_checked box27919_5_gram24_checked

def box27919_5 : CoherenceTree 12 := .box box27919_5_gram0

theorem box27919_5_checked : box27919_5.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27919_5_gram0)
    box27919_5_start_eq box27919_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
