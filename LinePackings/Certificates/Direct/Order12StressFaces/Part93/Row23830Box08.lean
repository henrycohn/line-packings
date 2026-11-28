module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.box23830_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.box23830_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.box23830_8_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.box23830_8_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.box23830_8_gram44

/-! # Gram checks for row 23830 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_8_gram5 : Tree 12 := .split 0 0x0 1 11 (90536815209986) box23830_8_gram6 box23830_8_gram23
private theorem box23830_8_gram5_checked : box23830_8_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram5_run box23830_8_gram5_left_eq box23830_8_gram5_right_eq box23830_8_gram6_checked box23830_8_gram23_checked

def box23830_8_gram3 : Tree 12 := .split 0 0x0 0 5 (164112083742768) box23830_8_gram4 box23830_8_gram5
private theorem box23830_8_gram3_checked : box23830_8_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram3_run box23830_8_gram3_left_eq box23830_8_gram3_right_eq box23830_8_gram4_checked box23830_8_gram5_checked

def box23830_8_gram1 : Tree 12 := .split 9 0x502121303210215332102153213032102153 1 11 (67768221606021) box23830_8_gram2 box23830_8_gram3
private theorem box23830_8_gram1_checked : box23830_8_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram1_run box23830_8_gram1_left_eq box23830_8_gram1_right_eq box23830_8_gram2_checked box23830_8_gram3_checked

def box23830_8_gram0 : Tree 12 := .split 9 0x805150212130321061942153439121303210 1 11 (113305408813951) box23830_8_gram1 box23830_8_gram44
private theorem box23830_8_gram0_checked : box23830_8_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_start = true :=
  Tree.checkToFrom_split_eq box23830_8_gram0_run box23830_8_gram0_left_eq box23830_8_gram0_right_eq box23830_8_gram1_checked box23830_8_gram44_checked

def box23830_8 : CoherenceTree 12 := .box box23830_8_gram0

theorem box23830_8_checked : box23830_8.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23830_8_gram0)
    box23830_8_start_eq box23830_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
