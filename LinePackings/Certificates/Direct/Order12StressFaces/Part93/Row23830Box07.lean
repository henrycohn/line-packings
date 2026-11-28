module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.box23830_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.box23830_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.box23830_7_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.box23830_7_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.box23830_7_gram38

/-! # Gram checks for row 23830 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_7_gram5 : Tree 12 := .split 0 0x0 1 11 (90177863805016) box23830_7_gram6 box23830_7_gram21
private theorem box23830_7_gram5_checked : box23830_7_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram5_run box23830_7_gram5_left_eq box23830_7_gram5_right_eq box23830_7_gram6_checked box23830_7_gram21_checked

def box23830_7_gram3 : Tree 12 := .split 0 0x0 0 5 (163724394007018) box23830_7_gram4 box23830_7_gram5
private theorem box23830_7_gram3_checked : box23830_7_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram3_run box23830_7_gram3_left_eq box23830_7_gram3_right_eq box23830_7_gram4_checked box23830_7_gram5_checked

def box23830_7_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (67167443027604) box23830_7_gram2 box23830_7_gram3
private theorem box23830_7_gram1_checked : box23830_7_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram1_run box23830_7_gram1_left_eq box23830_7_gram1_right_eq box23830_7_gram2_checked box23830_7_gram3_checked

def box23830_7_gram0 : Tree 12 := .split 5 0x21303210619421534391 1 11 (113188284582429) box23830_7_gram1 box23830_7_gram38
private theorem box23830_7_gram0_checked : box23830_7_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_start = true :=
  Tree.checkToFrom_split_eq box23830_7_gram0_run box23830_7_gram0_left_eq box23830_7_gram0_right_eq box23830_7_gram1_checked box23830_7_gram38_checked

def box23830_7 : CoherenceTree 12 := .box box23830_7_gram0

theorem box23830_7_checked : box23830_7.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23830_7_gram0)
    box23830_7_start_eq box23830_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
