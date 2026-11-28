module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.box27919_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.box27919_6_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.box27919_6_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.box27919_6_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.box27919_6_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.box27919_6_gram124

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_6_gram66 : Tree 12 := .split 0 0x0 1 7 (-89930292986378) box27919_6_gram67 box27919_6_gram82
private theorem box27919_6_gram66_checked : box27919_6_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram66_run box27919_6_gram66_left_eq box27919_6_gram66_right_eq box27919_6_gram67_checked box27919_6_gram82_checked

def box27919_6_gram26 : Tree 12 := .split 1 0x8271 3 7 (66641564686244) box27919_6_gram27 box27919_6_gram66
private theorem box27919_6_gram26_checked : box27919_6_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram26_run box27919_6_gram26_left_eq box27919_6_gram26_right_eq box27919_6_gram27_checked box27919_6_gram66_checked

def box27919_6_gram25 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27919_6_gram26 box27919_6_gram113
private theorem box27919_6_gram25_checked : box27919_6_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram25_run box27919_6_gram25_left_eq box27919_6_gram25_right_eq box27919_6_gram26_checked box27919_6_gram113_checked

def box27919_6_gram24 : Tree 12 := .split 0 0x0 3 7 (113219021286510) box27919_6_gram25 box27919_6_gram124
private theorem box27919_6_gram24_checked : box27919_6_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram24_run box27919_6_gram24_left_eq box27919_6_gram24_right_eq box27919_6_gram25_checked box27919_6_gram124_checked

def box27919_6_gram0 : Tree 12 := .split 3 0x92b5b152b052 1 7 (-113219021286511) box27919_6_gram1 box27919_6_gram24
private theorem box27919_6_gram0_checked : box27919_6_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_start = true :=
  Tree.checkToFrom_split_eq box27919_6_gram0_run box27919_6_gram0_left_eq box27919_6_gram0_right_eq box27919_6_gram1_checked box27919_6_gram24_checked

def box27919_6 : CoherenceTree 12 := .box box27919_6_gram0

theorem box27919_6_checked : box27919_6.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27919_6_gram0)
    box27919_6_start_eq box27919_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
