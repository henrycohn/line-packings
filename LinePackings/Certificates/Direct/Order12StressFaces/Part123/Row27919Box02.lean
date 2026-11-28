module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.box27919_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.box27919_2_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.box27919_2_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.box27919_2_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.box27919_2_gram106

/-! # Gram checks for row 27919 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_2_gram28 : Tree 12 := .split 1 0x8271 3 7 (63039195157742) box27919_2_gram29 box27919_2_gram62
private theorem box27919_2_gram28_checked : box27919_2_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram28_run box27919_2_gram28_left_eq box27919_2_gram28_right_eq box27919_2_gram29_checked box27919_2_gram62_checked

def box27919_2_gram27 : Tree 12 := .split 0 0x0 1 7 (-63039195157743) box27919_2_gram28 box27919_2_gram97
private theorem box27919_2_gram27_checked : box27919_2_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram27_run box27919_2_gram27_left_eq box27919_2_gram27_right_eq box27919_2_gram28_checked box27919_2_gram97_checked

def box27919_2_gram26 : Tree 12 := .split 0 0x0 3 7 (110324860391599) box27919_2_gram27 box27919_2_gram106
private theorem box27919_2_gram26_checked : box27919_2_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram26_run box27919_2_gram26_left_eq box27919_2_gram26_right_eq box27919_2_gram27_checked box27919_2_gram106_checked

def box27919_2_gram0 : Tree 12 := .split 3 0x92b5b1525021 1 7 (-110324860391599) box27919_2_gram1 box27919_2_gram26
private theorem box27919_2_gram0_checked : box27919_2_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_start = true :=
  Tree.checkToFrom_split_eq box27919_2_gram0_run box27919_2_gram0_left_eq box27919_2_gram0_right_eq box27919_2_gram1_checked box27919_2_gram26_checked

def box27919_2 : CoherenceTree 12 := .box box27919_2_gram0

theorem box27919_2_checked : box27919_2.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27919_2_gram0)
    box27919_2_start_eq box27919_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
