module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.box13231_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.box13231_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.box13231_15_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.box13231_15_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.box13231_15_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.box13231_15_gram80

/-! # Gram checks for row 13231 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_15_gram23 : Tree 12 := .split 2 0x54b35483 4 7 (-93262376314769) box13231_15_gram24 box13231_15_gram39
private theorem box13231_15_gram23_checked : box13231_15_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram23_run box13231_15_gram23_left_eq box13231_15_gram23_right_eq box13231_15_gram24_checked box13231_15_gram39_checked

def box13231_15_gram22 : Tree 12 := .split 1 0x6497 3 4 (71921929329129) box13231_15_gram23 box13231_15_gram54
private theorem box13231_15_gram22_checked : box13231_15_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram22_run box13231_15_gram22_left_eq box13231_15_gram22_right_eq box13231_15_gram23_checked box13231_15_gram54_checked

def box13231_15_gram21 : Tree 12 := .split 0 0x0 4 7 (-72133708194380) box13231_15_gram22 box13231_15_gram79
private theorem box13231_15_gram21_checked : box13231_15_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram21_run box13231_15_gram21_left_eq box13231_15_gram21_right_eq box13231_15_gram22_checked box13231_15_gram79_checked

def box13231_15_gram20 : Tree 12 := .split 0 0x0 3 4 (113967486704656) box13231_15_gram21 box13231_15_gram80
private theorem box13231_15_gram20_checked : box13231_15_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram20_run box13231_15_gram20_left_eq box13231_15_gram20_right_eq box13231_15_gram21_checked box13231_15_gram80_checked

def box13231_15_gram0 : Tree 12 := .split 5 0x2130321021303210b697 4 7 (-114391044435157) box13231_15_gram1 box13231_15_gram20
private theorem box13231_15_gram0_checked : box13231_15_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_start = true :=
  Tree.checkToFrom_split_eq box13231_15_gram0_run box13231_15_gram0_left_eq box13231_15_gram0_right_eq box13231_15_gram1_checked box13231_15_gram20_checked

def box13231_15 : CoherenceTree 12 := .box box13231_15_gram0

theorem box13231_15_checked : box13231_15.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13231_15_gram0)
    box13231_15_start_eq box13231_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
