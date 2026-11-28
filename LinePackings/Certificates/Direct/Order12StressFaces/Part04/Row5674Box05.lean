module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.box5674_5_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.box5674_5_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.box5674_5_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.box5674_5_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.box5674_5_gram112

/-! # Gram checks for row 5674 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_5_gram2 : Tree 12 := .split 0 0x0 3 9 (-128408576941585) box5674_5_gram3 box5674_5_gram50
private theorem box5674_5_gram2_checked : box5674_5_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram2_run box5674_5_gram2_left_eq box5674_5_gram2_right_eq box5674_5_gram3_checked box5674_5_gram50_checked

def box5674_5_gram1 : Tree 12 := .split 20 0x60327230321021305320506260323261321021303210326121303210326121303210326121303210 1 9 (106011237598633) box5674_5_gram2 box5674_5_gram59
private theorem box5674_5_gram1_checked : box5674_5_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram1_run box5674_5_gram1_left_eq box5674_5_gram1_right_eq box5674_5_gram2_checked box5674_5_gram59_checked

def box5674_5_gram66 : Tree 12 := .split 18 0x723032102130603232612130321021303210b26332612130326121303210326121303210 1 9 (106011237598633) box5674_5_gram67 box5674_5_gram112
private theorem box5674_5_gram66_checked : box5674_5_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram66_run box5674_5_gram66_left_eq box5674_5_gram66_right_eq box5674_5_gram67_checked box5674_5_gram112_checked

def box5674_5_gram0 : Tree 12 := .split 14 0x32612130321032612130321032612130321072a5a295b16332612130 7 9 (-112494026408898) box5674_5_gram1 box5674_5_gram66
private theorem box5674_5_gram0_checked : box5674_5_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_start = true :=
  Tree.checkToFrom_split_eq box5674_5_gram0_run box5674_5_gram0_left_eq box5674_5_gram0_right_eq box5674_5_gram1_checked box5674_5_gram66_checked

def box5674_5 : CoherenceTree 12 := .box box5674_5_gram0

theorem box5674_5_checked : box5674_5.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5674_5_gram0)
    box5674_5_start_eq box5674_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
