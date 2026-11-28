module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.box5674_11_gram138

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_11_gram19 : Tree 12 := .split 0 0x0 1 9 (66840863519282) box5674_11_gram20 box5674_11_gram39
private theorem box5674_11_gram19_checked : box5674_11_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram19_run box5674_11_gram19_left_eq box5674_11_gram19_right_eq box5674_11_gram20_checked box5674_11_gram39_checked

def box5674_11_gram3 : Tree 12 := .split 0 0x0 7 9 (-162539828117555) box5674_11_gram4 box5674_11_gram19
private theorem box5674_11_gram3_checked : box5674_11_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram3_run box5674_11_gram3_left_eq box5674_11_gram3_right_eq box5674_11_gram4_checked box5674_11_gram19_checked

def box5674_11_gram2 : Tree 12 := .split 0 0x0 3 9 (-129237630461139) box5674_11_gram3 box5674_11_gram50
private theorem box5674_11_gram2_checked : box5674_11_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram2_run box5674_11_gram2_left_eq box5674_11_gram2_right_eq box5674_11_gram3_checked box5674_11_gram50_checked

def box5674_11_gram1 : Tree 12 := .split 24 0x723032109162213053203261213032105062603221303210326121303210326121303210326121303210326121303210 1 9 (108185756633466) box5674_11_gram2 box5674_11_gram61
private theorem box5674_11_gram1_checked : box5674_11_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram1_run box5674_11_gram1_left_eq box5674_11_gram1_right_eq box5674_11_gram2_checked box5674_11_gram61_checked

def box5674_11_gram67 : Tree 12 := .split 0 0x0 1 9 (66840863519282) box5674_11_gram68 box5674_11_gram89
private theorem box5674_11_gram67_checked : box5674_11_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram67_run box5674_11_gram67_left_eq box5674_11_gram67_right_eq box5674_11_gram68_checked box5674_11_gram89_checked

def box5674_11_gram66 : Tree 12 := .split 0 0x0 7 9 (-71177256309251) box5674_11_gram67 box5674_11_gram98
private theorem box5674_11_gram66_checked : box5674_11_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram66_run box5674_11_gram66_left_eq box5674_11_gram66_right_eq box5674_11_gram67_checked box5674_11_gram98_checked

def box5674_11_gram65 : Tree 12 := .split 0 0x0 3 9 (-129237630461139) box5674_11_gram66 box5674_11_gram109
private theorem box5674_11_gram65_checked : box5674_11_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram65_run box5674_11_gram65_left_eq box5674_11_gram65_right_eq box5674_11_gram66_checked box5674_11_gram109_checked

def box5674_11_gram64 : Tree 12 := .split 16 0x3210213060323261723021303210b26321303210326121303210326121303210 1 9 (108185756633466) box5674_11_gram65 box5674_11_gram138
private theorem box5674_11_gram64_checked : box5674_11_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram64_run box5674_11_gram64_left_eq box5674_11_gram64_right_eq box5674_11_gram65_checked box5674_11_gram138_checked

def box5674_11_gram0 : Tree 12 := .split 8 0x213032612130321032612130b1636592 7 9 (-116858542213403) box5674_11_gram1 box5674_11_gram64
private theorem box5674_11_gram0_checked : box5674_11_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_start = true :=
  Tree.checkToFrom_split_eq box5674_11_gram0_run box5674_11_gram0_left_eq box5674_11_gram0_right_eq box5674_11_gram1_checked box5674_11_gram64_checked

def box5674_11 : CoherenceTree 12 := .box box5674_11_gram0

theorem box5674_11_checked : box5674_11.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5674_11_gram0)
    box5674_11_start_eq box5674_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
