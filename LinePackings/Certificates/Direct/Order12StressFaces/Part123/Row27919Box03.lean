module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.box27919_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.box27919_3_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.box27919_3_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.box27919_3_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.box27919_3_gram110

/-! # Gram checks for row 27919 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_3_gram26 : Tree 12 := .split 1 0x8271 3 7 (63937605559042) box27919_3_gram27 box27919_3_gram60
private theorem box27919_3_gram26_checked : box27919_3_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram26_run box27919_3_gram26_left_eq box27919_3_gram26_right_eq box27919_3_gram27_checked box27919_3_gram60_checked

def box27919_3_gram25 : Tree 12 := .split 0 0x0 1 7 (-63937605559043) box27919_3_gram26 box27919_3_gram99
private theorem box27919_3_gram25_checked : box27919_3_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram25_run box27919_3_gram25_left_eq box27919_3_gram25_right_eq box27919_3_gram26_checked box27919_3_gram99_checked

def box27919_3_gram24 : Tree 12 := .split 0 0x0 3 7 (111046945961443) box27919_3_gram25 box27919_3_gram110
private theorem box27919_3_gram24_checked : box27919_3_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram24_run box27919_3_gram24_left_eq box27919_3_gram24_right_eq box27919_3_gram25_checked box27919_3_gram110_checked

def box27919_3_gram0 : Tree 12 := .split 4 0x92b5b152b0525021 1 7 (-111046945961444) box27919_3_gram1 box27919_3_gram24
private theorem box27919_3_gram0_checked : box27919_3_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_start = true :=
  Tree.checkToFrom_split_eq box27919_3_gram0_run box27919_3_gram0_left_eq box27919_3_gram0_right_eq box27919_3_gram1_checked box27919_3_gram24_checked

def box27919_3 : CoherenceTree 12 := .box box27919_3_gram0

theorem box27919_3_checked : box27919_3.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27919_3_gram0)
    box27919_3_start_eq box27919_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
