module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.box13231_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.box13231_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.box13231_11_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.box13231_11_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.box13231_11_gram70

/-! # Gram checks for row 13231 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_11_gram22 : Tree 12 := .split 1 0x6497 3 4 (69560036748830) box13231_11_gram23 box13231_11_gram48
private theorem box13231_11_gram22_checked : box13231_11_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram22_run box13231_11_gram22_left_eq box13231_11_gram22_right_eq box13231_11_gram23_checked box13231_11_gram48_checked

def box13231_11_gram21 : Tree 12 := .split 0 0x0 4 7 (-70761308236843) box13231_11_gram22 box13231_11_gram69
private theorem box13231_11_gram21_checked : box13231_11_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram21_run box13231_11_gram21_left_eq box13231_11_gram21_right_eq box13231_11_gram22_checked box13231_11_gram69_checked

def box13231_11_gram20 : Tree 12 := .split 0 0x0 3 4 (113624103092562) box13231_11_gram21 box13231_11_gram70
private theorem box13231_11_gram20_checked : box13231_11_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram20_run box13231_11_gram20_left_eq box13231_11_gram20_right_eq box13231_11_gram21_checked box13231_11_gram70_checked

def box13231_11_gram0 : Tree 12 := .split 7 0x21303210213032102130b697b853 4 7 (-116026646068587) box13231_11_gram1 box13231_11_gram20
private theorem box13231_11_gram0_checked : box13231_11_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_start = true :=
  Tree.checkToFrom_split_eq box13231_11_gram0_run box13231_11_gram0_left_eq box13231_11_gram0_right_eq box13231_11_gram1_checked box13231_11_gram20_checked

def box13231_11 : CoherenceTree 12 := .box box13231_11_gram0

theorem box13231_11_checked : box13231_11.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13231_11_gram0)
    box13231_11_start_eq box13231_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
