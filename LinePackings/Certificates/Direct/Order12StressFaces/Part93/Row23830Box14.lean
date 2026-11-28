module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.box23830_14_gram156

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_14_gram6 : Tree 12 := .split 0 0x0 1 11 (92612717514093) box23830_14_gram7 box23830_14_gram28
private theorem box23830_14_gram6_checked : box23830_14_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram6_run box23830_14_gram6_left_eq box23830_14_gram6_right_eq box23830_14_gram7_checked box23830_14_gram28_checked

def box23830_14_gram62 : Tree 12 := .split 0 0x0 1 11 (81973658304862) box23830_14_gram63 box23830_14_gram70
private theorem box23830_14_gram62_checked : box23830_14_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram62_run box23830_14_gram62_left_eq box23830_14_gram62_right_eq box23830_14_gram63_checked box23830_14_gram70_checked

def box23830_14_gram50 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box23830_14_gram51 box23830_14_gram62
private theorem box23830_14_gram50_checked : box23830_14_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram50_run box23830_14_gram50_left_eq box23830_14_gram50_right_eq box23830_14_gram51_checked box23830_14_gram62_checked

def box23830_14_gram77 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box23830_14_gram78 box23830_14_gram93
private theorem box23830_14_gram77_checked : box23830_14_gram77.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram77_run box23830_14_gram77_left_eq box23830_14_gram77_right_eq box23830_14_gram78_checked box23830_14_gram93_checked

def box23830_14_gram49 : Tree 12 := .split 0 0x0 1 11 (92612717514093) box23830_14_gram50 box23830_14_gram77
private theorem box23830_14_gram49_checked : box23830_14_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram49_run box23830_14_gram49_left_eq box23830_14_gram49_right_eq box23830_14_gram50_checked box23830_14_gram77_checked

def box23830_14_gram5 : Tree 12 := .split 0 0x0 0 5 (187845852848703) box23830_14_gram6 box23830_14_gram49
private theorem box23830_14_gram5_checked : box23830_14_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram5_run box23830_14_gram5_left_eq box23830_14_gram5_right_eq box23830_14_gram6_checked box23830_14_gram49_checked

def box23830_14_gram3 : Tree 12 := .split 0 0x0 1 11 (71334599095632) box23830_14_gram4 box23830_14_gram5
private theorem box23830_14_gram3_checked : box23830_14_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram3_run box23830_14_gram3_left_eq box23830_14_gram3_right_eq box23830_14_gram4_checked box23830_14_gram5_checked

def box23830_14_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 0 5 (166362283954900) box23830_14_gram2 box23830_14_gram3
private theorem box23830_14_gram1_checked : box23830_14_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram1_run box23830_14_gram1_left_eq box23830_14_gram1_right_eq box23830_14_gram2_checked box23830_14_gram3_checked

def box23830_14_gram111 : Tree 12 := .split 0 0x0 0 5 (187845852848703) box23830_14_gram112 box23830_14_gram129
private theorem box23830_14_gram111_checked : box23830_14_gram111.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram110_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram111_run box23830_14_gram111_left_eq box23830_14_gram111_right_eq box23830_14_gram112_checked box23830_14_gram129_checked

def box23830_14_gram110 : Tree 12 := .split 0 0x0 1 11 (156447072769477) box23830_14_gram111 box23830_14_gram156
private theorem box23830_14_gram110_checked : box23830_14_gram110.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram110_run box23830_14_gram110_left_eq box23830_14_gram110_right_eq box23830_14_gram111_checked box23830_14_gram156_checked

def box23830_14_gram108 : Tree 12 := .split 9 0x502121303210215321303210215321303210 0 5 (166362283954900) box23830_14_gram109 box23830_14_gram110
private theorem box23830_14_gram108_checked : box23830_14_gram108.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram108_run box23830_14_gram108_left_eq box23830_14_gram108_right_eq box23830_14_gram109_checked box23830_14_gram110_checked

def box23830_14_gram0 : Tree 12 := .split 8 0x80515021213032102185619443902130 1 11 (113890835932555) box23830_14_gram1 box23830_14_gram108
private theorem box23830_14_gram0_checked : box23830_14_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_start = true :=
  Tree.checkToFrom_split_eq box23830_14_gram0_run box23830_14_gram0_left_eq box23830_14_gram0_right_eq box23830_14_gram1_checked box23830_14_gram108_checked

def box23830_14 : CoherenceTree 12 := .box box23830_14_gram0

theorem box23830_14_checked : box23830_14.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23830_14_gram0)
    box23830_14_start_eq box23830_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
