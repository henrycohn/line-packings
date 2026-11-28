module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.box13231_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.box13231_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.box13231_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.box13231_13_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.box13231_13_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.box13231_13_gram76

/-! # Gram checks for row 13231 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_13_gram23 : Tree 12 := .split 2 0x54b35483 4 7 (-93337617770343) box13231_13_gram24 box13231_13_gram37
private theorem box13231_13_gram23_checked : box13231_13_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram23_run box13231_13_gram23_left_eq box13231_13_gram23_right_eq box13231_13_gram24_checked box13231_13_gram37_checked

def box13231_13_gram22 : Tree 12 := .split 1 0x7584 3 4 (70745119805688) box13231_13_gram23 box13231_13_gram52
private theorem box13231_13_gram22_checked : box13231_13_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram22_run box13231_13_gram22_left_eq box13231_13_gram22_right_eq box13231_13_gram23_checked box13231_13_gram52_checked

def box13231_13_gram21 : Tree 12 := .split 0 0x0 4 7 (-71452509214338) box13231_13_gram22 box13231_13_gram75
private theorem box13231_13_gram21_checked : box13231_13_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram21_run box13231_13_gram21_left_eq box13231_13_gram21_right_eq box13231_13_gram22_checked box13231_13_gram75_checked

def box13231_13_gram20 : Tree 12 := .split 0 0x0 3 4 (113807947509048) box13231_13_gram21 box13231_13_gram76
private theorem box13231_13_gram20_checked : box13231_13_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram20_run box13231_13_gram20_left_eq box13231_13_gram20_right_eq box13231_13_gram21_checked box13231_13_gram76_checked

def box13231_13_gram0 : Tree 12 := .split 6 0x32102130321021303210b697 4 7 (-115222726326348) box13231_13_gram1 box13231_13_gram20
private theorem box13231_13_gram0_checked : box13231_13_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_start = true :=
  Tree.checkToFrom_split_eq box13231_13_gram0_run box13231_13_gram0_left_eq box13231_13_gram0_right_eq box13231_13_gram1_checked box13231_13_gram20_checked

def box13231_13 : CoherenceTree 12 := .box box13231_13_gram0

theorem box13231_13_checked : box13231_13.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13231_13_gram0)
    box13231_13_start_eq box13231_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
