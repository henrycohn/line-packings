module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.box23830_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.box23830_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.box23830_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.box23830_11_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.box23830_11_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.box23830_11_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.box23830_11_gram64

/-! # Gram checks for row 23830 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_11_gram6 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box23830_11_gram7 box23830_11_gram20
private theorem box23830_11_gram6_checked : box23830_11_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram6_run box23830_11_gram6_left_eq box23830_11_gram6_right_eq box23830_11_gram7_checked box23830_11_gram20_checked

def box23830_11_gram35 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box23830_11_gram36 box23830_11_gram49
private theorem box23830_11_gram35_checked : box23830_11_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram35_run box23830_11_gram35_left_eq box23830_11_gram35_right_eq box23830_11_gram36_checked box23830_11_gram49_checked

def box23830_11_gram5 : Tree 12 := .split 0 0x0 1 11 (91592069920696) box23830_11_gram6 box23830_11_gram35
private theorem box23830_11_gram5_checked : box23830_11_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram5_run box23830_11_gram5_left_eq box23830_11_gram5_right_eq box23830_11_gram6_checked box23830_11_gram35_checked

def box23830_11_gram3 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box23830_11_gram4 box23830_11_gram5
private theorem box23830_11_gram3_checked : box23830_11_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram3_run box23830_11_gram3_left_eq box23830_11_gram3_right_eq box23830_11_gram4_checked box23830_11_gram5_checked

def box23830_11_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 1 11 (69560036748830) box23830_11_gram2 box23830_11_gram3
private theorem box23830_11_gram1_checked : box23830_11_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram1_run box23830_11_gram1_left_eq box23830_11_gram1_right_eq box23830_11_gram2_checked box23830_11_gram3_checked

def box23830_11_gram0 : Tree 12 := .split 10 0x8051502121303210215343913251614021303210 1 11 (113624103092562) box23830_11_gram1 box23830_11_gram64
private theorem box23830_11_gram0_checked : box23830_11_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_start = true :=
  Tree.checkToFrom_split_eq box23830_11_gram0_run box23830_11_gram0_left_eq box23830_11_gram0_right_eq box23830_11_gram1_checked box23830_11_gram64_checked

def box23830_11 : CoherenceTree 12 := .box box23830_11_gram0

theorem box23830_11_checked : box23830_11.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23830_11_gram0)
    box23830_11_start_eq box23830_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
