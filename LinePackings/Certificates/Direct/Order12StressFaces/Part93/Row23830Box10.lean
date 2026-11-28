module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.box23830_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.box23830_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.box23830_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.box23830_10_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.box23830_10_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.box23830_10_gram60

/-! # Gram checks for row 23830 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_10_gram6 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box23830_10_gram7 box23830_10_gram18
private theorem box23830_10_gram6_checked : box23830_10_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram6_run box23830_10_gram6_left_eq box23830_10_gram6_right_eq box23830_10_gram7_checked box23830_10_gram18_checked

def box23830_10_gram5 : Tree 12 := .split 0 0x0 1 11 (91244018958479) box23830_10_gram6 box23830_10_gram31
private theorem box23830_10_gram5_checked : box23830_10_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram5_run box23830_10_gram5_left_eq box23830_10_gram5_right_eq box23830_10_gram6_checked box23830_10_gram31_checked

def box23830_10_gram3 : Tree 12 := .split 0 0x0 0 5 (164877039078830) box23830_10_gram4 box23830_10_gram5
private theorem box23830_10_gram3_checked : box23830_10_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram3_run box23830_10_gram3_left_eq box23830_10_gram3_right_eq box23830_10_gram4_checked box23830_10_gram5_checked

def box23830_10_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215332102153 1 11 (68964585593736) box23830_10_gram2 box23830_10_gram3
private theorem box23830_10_gram1_checked : box23830_10_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram1_run box23830_10_gram1_left_eq box23830_10_gram1_right_eq box23830_10_gram2_checked box23830_10_gram3_checked

def box23830_10_gram0 : Tree 12 := .split 9 0x805150212130321021534390614021303210 1 11 (113523452323222) box23830_10_gram1 box23830_10_gram60
private theorem box23830_10_gram0_checked : box23830_10_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_start = true :=
  Tree.checkToFrom_split_eq box23830_10_gram0_run box23830_10_gram0_left_eq box23830_10_gram0_right_eq box23830_10_gram1_checked box23830_10_gram60_checked

def box23830_10 : CoherenceTree 12 := .box box23830_10_gram0

theorem box23830_10_checked : box23830_10.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23830_10_gram0)
    box23830_10_start_eq box23830_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
