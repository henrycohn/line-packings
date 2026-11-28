module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.box5620_6_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.box5620_6_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.box5620_6_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.box5620_6_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.box5620_6_gram50

/-! # Gram checks for row 5620 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_6_gram3 : Tree 12 := .split 1 0x9843 7 9 (-159796477886777) box5620_6_gram4 box5620_6_gram25
private theorem box5620_6_gram3_checked : box5620_6_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram3_run box5620_6_gram3_left_eq box5620_6_gram3_right_eq box5620_6_gram4_checked box5620_6_gram25_checked

def box5620_6_gram2 : Tree 12 := .split 0 0x0 3 9 (-127742550074850) box5620_6_gram3 box5620_6_gram48
private theorem box5620_6_gram2_checked : box5620_6_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram2_run box5620_6_gram2_left_eq box5620_6_gram2_right_eq box5620_6_gram3_checked box5620_6_gram48_checked

def box5620_6_gram1 : Tree 12 := .split 17 0x60322130321082639162326121303210326121303210326121303210326121303210 1 9 (106375399239183) box5620_6_gram2 box5620_6_gram49
private theorem box5620_6_gram1_checked : box5620_6_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram1_run box5620_6_gram1_left_eq box5620_6_gram1_right_eq box5620_6_gram2_checked box5620_6_gram49_checked

def box5620_6_gram0 : Tree 12 := .split 8 0x32612130321032612130321072a5a295 7 9 (-113219021286511) box5620_6_gram1 box5620_6_gram50
private theorem box5620_6_gram0_checked : box5620_6_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_start = true :=
  Tree.checkToFrom_split_eq box5620_6_gram0_run box5620_6_gram0_left_eq box5620_6_gram0_right_eq box5620_6_gram1_checked box5620_6_gram50_checked

def box5620_6 : CoherenceTree 12 := .box box5620_6_gram0

theorem box5620_6_checked : box5620_6.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5620_6_gram0)
    box5620_6_start_eq box5620_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
