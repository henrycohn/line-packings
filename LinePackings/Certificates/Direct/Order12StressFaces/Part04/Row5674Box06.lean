module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.box5674_6_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.box5674_6_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.box5674_6_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.box5674_6_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.box5674_6_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.box5674_6_gram114

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_6_gram3 : Tree 12 := .split 0 0x0 7 9 (-159796477886777) box5674_6_gram4 box5674_6_gram17
private theorem box5674_6_gram3_checked : box5674_6_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram3_run box5674_6_gram3_left_eq box5674_6_gram3_right_eq box5674_6_gram4_checked box5674_6_gram17_checked

def box5674_6_gram2 : Tree 12 := .split 0 0x0 3 9 (-127742550074850) box5674_6_gram3 box5674_6_gram50
private theorem box5674_6_gram2_checked : box5674_6_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram2_run box5674_6_gram2_left_eq box5674_6_gram2_right_eq box5674_6_gram3_checked box5674_6_gram50_checked

def box5674_6_gram1 : Tree 12 := .split 19 0x5320321050626032723021303210326121303210326121303210326121303210326121303210 1 9 (106375399239183) box5674_6_gram2 box5674_6_gram59
private theorem box5674_6_gram1_checked : box5674_6_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram1_run box5674_6_gram1_left_eq box5674_6_gram1_right_eq box5674_6_gram2_checked box5674_6_gram59_checked

def box5674_6_gram66 : Tree 12 := .split 7 0x3210506260323261723021303210 1 9 (106375399239183) box5674_6_gram67 box5674_6_gram114
private theorem box5674_6_gram66_checked : box5674_6_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram66_run box5674_6_gram66_left_eq box5674_6_gram66_right_eq box5674_6_gram67_checked box5674_6_gram114_checked

def box5674_6_gram0 : Tree 12 := .split 17 0x2130321032612130321032612130321032612130321072a5a295b163326121303210 7 9 (-113219021286511) box5674_6_gram1 box5674_6_gram66
private theorem box5674_6_gram0_checked : box5674_6_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_start = true :=
  Tree.checkToFrom_split_eq box5674_6_gram0_run box5674_6_gram0_left_eq box5674_6_gram0_right_eq box5674_6_gram1_checked box5674_6_gram66_checked

def box5674_6 : CoherenceTree 12 := .box box5674_6_gram0

theorem box5674_6_checked : box5674_6.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5674_6_gram0)
    box5674_6_start_eq box5674_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
