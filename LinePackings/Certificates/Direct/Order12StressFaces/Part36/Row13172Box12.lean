module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.box13172_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.box13172_12_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.box13172_12_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.box13172_12_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.box13172_12_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.box13172_12_gram54

/-! # Gram checks for row 13172 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13172_12_gram28 : Tree 12 := .split 2 0xa0414031 3 10 (-104426725544245) box13172_12_gram29 box13172_12_gram44
private theorem box13172_12_gram28_checked : box13172_12_gram28.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram28_run box13172_12_gram28_left_eq box13172_12_gram28_right_eq box13172_12_gram29_checked box13172_12_gram44_checked

def box13172_12_gram20 : Tree 12 := .split 1 0x63a7 3 4 (68136384053097) box13172_12_gram21 box13172_12_gram28
private theorem box13172_12_gram20_checked : box13172_12_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram20_run box13172_12_gram20_left_eq box13172_12_gram20_right_eq box13172_12_gram21_checked box13172_12_gram28_checked

def box13172_12_gram19 : Tree 12 := .split 0 0x0 3 10 (-83593960667366) box13172_12_gram20 box13172_12_gram53
private theorem box13172_12_gram19_checked : box13172_12_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram19_run box13172_12_gram19_left_eq box13172_12_gram19_right_eq box13172_12_gram20_checked box13172_12_gram53_checked

def box13172_12_gram18 : Tree 12 := .split 0 0x0 3 4 (109684606621736) box13172_12_gram19 box13172_12_gram54
private theorem box13172_12_gram18_checked : box13172_12_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram18_run box13172_12_gram18_left_eq box13172_12_gram18_right_eq box13172_12_gram19_checked box13172_12_gram54_checked

def box13172_12_gram0 : Tree 12 := .split 12 0x9286b086a27686b984b964b942a7a9b6b085a574b7a2a072 3 10 (-125259490421124) box13172_12_gram1 box13172_12_gram18
private theorem box13172_12_gram0_checked : box13172_12_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_start = true :=
  Tree.checkToFrom_split_eq box13172_12_gram0_run box13172_12_gram0_left_eq box13172_12_gram0_right_eq box13172_12_gram1_checked box13172_12_gram18_checked

def box13172_12 : CoherenceTree 12 := .box box13172_12_gram0

theorem box13172_12_checked : box13172_12.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13172_12_gram0)
    box13172_12_start_eq box13172_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
