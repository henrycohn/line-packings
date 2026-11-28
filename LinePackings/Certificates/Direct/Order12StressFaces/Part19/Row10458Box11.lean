module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.box10458_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.box10458_11_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.box10458_11_gram40

/-! # Gram checks for row 10458 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10458_11_gram10 : Tree 12 := .split 0 0x0 3 4 (99131398219975) box10458_11_gram11 box10458_11_gram40
private theorem box10458_11_gram10_checked : box10458_11_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram10_run box10458_11_gram10_left_eq box10458_11_gram10_right_eq box10458_11_gram11_checked box10458_11_gram40_checked

def box10458_11_gram0 : Tree 12 := .split 9 0x213086bab4a8429742969276a79293726372 3 9 (-126654381989656) box10458_11_gram1 box10458_11_gram10
private theorem box10458_11_gram0_checked : box10458_11_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_start = true :=
  Tree.checkToFrom_split_eq box10458_11_gram0_run box10458_11_gram0_left_eq box10458_11_gram0_right_eq box10458_11_gram1_checked box10458_11_gram10_checked

def box10458_11 : CoherenceTree 12 := .box box10458_11_gram0

theorem box10458_11_checked : box10458_11.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10458_11_gram0)
    box10458_11_start_eq box10458_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
