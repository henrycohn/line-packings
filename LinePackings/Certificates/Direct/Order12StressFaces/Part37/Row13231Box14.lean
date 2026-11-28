module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.box13231_14_gram80

/-! # Gram checks for row 13231 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_14_gram1 : Tree 12 := .split 5 0x54b76497758481744371 3 4 (80137023369823) box13231_14_gram2 box13231_14_gram19
private theorem box13231_14_gram1_checked : box13231_14_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram1_run box13231_14_gram1_left_eq box13231_14_gram1_right_eq box13231_14_gram2_checked box13231_14_gram19_checked

def box13231_14_gram23 : Tree 12 := .split 2 0x54b35483 4 7 (-93302386778635) box13231_14_gram24 box13231_14_gram39
private theorem box13231_14_gram23_checked : box13231_14_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram23_run box13231_14_gram23_left_eq box13231_14_gram23_right_eq box13231_14_gram24_checked box13231_14_gram39_checked

def box13231_14_gram54 : Tree 12 := .split 1 0x42b3 4 7 (-93302386778635) box13231_14_gram55 box13231_14_gram68
private theorem box13231_14_gram54_checked : box13231_14_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram54_run box13231_14_gram54_left_eq box13231_14_gram54_right_eq box13231_14_gram55_checked box13231_14_gram68_checked

def box13231_14_gram22 : Tree 12 := .split 2 0x64977584 3 4 (71334599095632) box13231_14_gram23 box13231_14_gram54
private theorem box13231_14_gram22_checked : box13231_14_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram22_run box13231_14_gram22_left_eq box13231_14_gram22_right_eq box13231_14_gram23_checked box13231_14_gram54_checked

def box13231_14_gram21 : Tree 12 := .split 0 0x0 4 7 (-71794378605327) box13231_14_gram22 box13231_14_gram79
private theorem box13231_14_gram21_checked : box13231_14_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram21_run box13231_14_gram21_left_eq box13231_14_gram21_right_eq box13231_14_gram22_checked box13231_14_gram79_checked

def box13231_14_gram20 : Tree 12 := .split 0 0x0 3 4 (113890835932555) box13231_14_gram21 box13231_14_gram80
private theorem box13231_14_gram20_checked : box13231_14_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram20_run box13231_14_gram20_left_eq box13231_14_gram20_right_eq box13231_14_gram21_checked box13231_14_gram80_checked

def box13231_14_gram0 : Tree 12 := .split 6 0x21303210213032102130b697 4 7 (-114810394951943) box13231_14_gram1 box13231_14_gram20
private theorem box13231_14_gram0_checked : box13231_14_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_start = true :=
  Tree.checkToFrom_split_eq box13231_14_gram0_run box13231_14_gram0_left_eq box13231_14_gram0_right_eq box13231_14_gram1_checked box13231_14_gram20_checked

def box13231_14 : CoherenceTree 12 := .box box13231_14_gram0

theorem box13231_14_checked : box13231_14.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13231_14_gram0)
    box13231_14_start_eq box13231_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
