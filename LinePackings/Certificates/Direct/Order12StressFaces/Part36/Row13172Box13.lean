module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.box13172_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.box13172_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.box13172_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.box13172_13_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.box13172_13_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.box13172_13_gram66

/-! # Gram checks for row 13172 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13172_13_gram30 : Tree 12 := .split 2 0xa0414031 3 10 (-106077981028177) box13172_13_gram31 box13172_13_gram48
private theorem box13172_13_gram30_checked : box13172_13_gram30.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram30_run box13172_13_gram30_left_eq box13172_13_gram30_right_eq box13172_13_gram31_checked box13172_13_gram48_checked

def box13172_13_gram20 : Tree 12 := .split 0 0x0 3 4 (68459021450090) box13172_13_gram21 box13172_13_gram30
private theorem box13172_13_gram20_checked : box13172_13_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram20_run box13172_13_gram20_left_eq box13172_13_gram20_right_eq box13172_13_gram21_checked box13172_13_gram30_checked

def box13172_13_gram19 : Tree 12 := .split 1 0x4031 3 10 (-85501580066698) box13172_13_gram20 box13172_13_gram61
private theorem box13172_13_gram19_checked : box13172_13_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram19_run box13172_13_gram19_left_eq box13172_13_gram19_right_eq box13172_13_gram20_checked box13172_13_gram61_checked

def box13172_13_gram18 : Tree 12 := .split 0 0x0 3 4 (109235750797852) box13172_13_gram19 box13172_13_gram66
private theorem box13172_13_gram18_checked : box13172_13_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram18_run box13172_13_gram18_left_eq box13172_13_gram18_right_eq box13172_13_gram19_checked box13172_13_gram66_checked

def box13172_13_gram0 : Tree 12 := .split 7 0x84b942a7a9b6b085b7a26372a072 3 10 (-126654381989656) box13172_13_gram1 box13172_13_gram18
private theorem box13172_13_gram0_checked : box13172_13_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_start = true :=
  Tree.checkToFrom_split_eq box13172_13_gram0_run box13172_13_gram0_left_eq box13172_13_gram0_right_eq box13172_13_gram1_checked box13172_13_gram18_checked

def box13172_13 : CoherenceTree 12 := .box box13172_13_gram0

theorem box13172_13_checked : box13172_13.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13172_13_gram0)
    box13172_13_start_eq box13172_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
