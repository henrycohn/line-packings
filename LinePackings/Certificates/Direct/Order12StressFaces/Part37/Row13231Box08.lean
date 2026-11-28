module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.box13231_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.box13231_8_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.box13231_8_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.box13231_8_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.box13231_8_gram62

/-! # Gram checks for row 13231 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_8_gram22 : Tree 12 := .split 0 0x0 3 4 (67768221606021) box13231_8_gram23 box13231_8_gram44
private theorem box13231_8_gram22_checked : box13231_8_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram22_run box13231_8_gram22_left_eq box13231_8_gram22_right_eq box13231_8_gram23_checked box13231_8_gram44_checked

def box13231_8_gram21 : Tree 12 := .split 0 0x0 4 7 (-68451477373796) box13231_8_gram22 box13231_8_gram59
private theorem box13231_8_gram21_checked : box13231_8_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram21_run box13231_8_gram21_left_eq box13231_8_gram21_right_eq box13231_8_gram22_checked box13231_8_gram59_checked

def box13231_8_gram20 : Tree 12 := .split 0 0x0 3 4 (113305408813951) box13231_8_gram21 box13231_8_gram62
private theorem box13231_8_gram20_checked : box13231_8_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram20_run box13231_8_gram20_left_eq box13231_8_gram20_right_eq box13231_8_gram21_checked box13231_8_gram62_checked

def box13231_8_gram0 : Tree 12 := .split 9 0x21303210213032102130321021303210b697 4 7 (-114671920349500) box13231_8_gram1 box13231_8_gram20
private theorem box13231_8_gram0_checked : box13231_8_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_start = true :=
  Tree.checkToFrom_split_eq box13231_8_gram0_run box13231_8_gram0_left_eq box13231_8_gram0_right_eq box13231_8_gram1_checked box13231_8_gram20_checked

def box13231_8 : CoherenceTree 12 := .box box13231_8_gram0

theorem box13231_8_checked : box13231_8.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13231_8_gram0)
    box13231_8_start_eq box13231_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
