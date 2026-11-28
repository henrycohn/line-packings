module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.box13231_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.box13231_9_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.box13231_9_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.box13231_9_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.box13231_9_gram66

/-! # Gram checks for row 13231 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_9_gram24 : Tree 12 := .split 1 0x6497 3 4 (68367291040059) box13231_9_gram25 box13231_9_gram46
private theorem box13231_9_gram24_checked : box13231_9_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram24_run box13231_9_gram24_left_eq box13231_9_gram24_right_eq box13231_9_gram25_checked box13231_9_gram46_checked

def box13231_9_gram23 : Tree 12 := .split 0 0x0 4 7 (-69358615698396) box13231_9_gram24 box13231_9_gram61
private theorem box13231_9_gram23_checked : box13231_9_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram23_run box13231_9_gram23_left_eq box13231_9_gram23_right_eq box13231_9_gram24_checked box13231_9_gram61_checked

def box13231_9_gram22 : Tree 12 := .split 0 0x0 3 4 (113417175218204) box13231_9_gram23 box13231_9_gram66
private theorem box13231_9_gram22_checked : box13231_9_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram22_run box13231_9_gram22_left_eq box13231_9_gram22_right_eq box13231_9_gram23_checked box13231_9_gram66_checked

def box13231_9_gram0 : Tree 12 := .split 8 0x2130321021303210213032102130b697 4 7 (-115399824534878) box13231_9_gram1 box13231_9_gram22
private theorem box13231_9_gram0_checked : box13231_9_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_start = true :=
  Tree.checkToFrom_split_eq box13231_9_gram0_run box13231_9_gram0_left_eq box13231_9_gram0_right_eq box13231_9_gram1_checked box13231_9_gram22_checked

def box13231_9 : CoherenceTree 12 := .box box13231_9_gram0

theorem box13231_9_checked : box13231_9.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13231_9_gram0)
    box13231_9_start_eq box13231_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
