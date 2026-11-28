module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.box23830_12_gram122

/-! # Gram checks for row 23830 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_12_gram20 : Tree 12 := .split 2 0x73855310 1 11 (81044925914454) box23830_12_gram21 box23830_12_gram30
private theorem box23830_12_gram20_checked : box23830_12_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram20_run box23830_12_gram20_left_eq box23830_12_gram20_right_eq box23830_12_gram21_checked box23830_12_gram30_checked

def box23830_12_gram6 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box23830_12_gram7 box23830_12_gram20
private theorem box23830_12_gram6_checked : box23830_12_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram6_run box23830_12_gram6_left_eq box23830_12_gram6_right_eq box23830_12_gram7_checked box23830_12_gram20_checked

def box23830_12_gram41 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box23830_12_gram42 box23830_12_gram61
private theorem box23830_12_gram41_checked : box23830_12_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram41_run box23830_12_gram41_left_eq box23830_12_gram41_right_eq box23830_12_gram42_checked box23830_12_gram61_checked

def box23830_12_gram5 : Tree 12 := .split 0 0x0 1 11 (91936278800453) box23830_12_gram6 box23830_12_gram41
private theorem box23830_12_gram5_checked : box23830_12_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram5_run box23830_12_gram5_left_eq box23830_12_gram5_right_eq box23830_12_gram6_checked box23830_12_gram41_checked

def box23830_12_gram3 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box23830_12_gram4 box23830_12_gram5
private theorem box23830_12_gram3_checked : box23830_12_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram3_run box23830_12_gram3_left_eq box23830_12_gram3_right_eq box23830_12_gram4_checked box23830_12_gram5_checked

def box23830_12_gram1 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (70153573028455) box23830_12_gram2 box23830_12_gram3
private theorem box23830_12_gram1_checked : box23830_12_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram1_run box23830_12_gram1_left_eq box23830_12_gram1_right_eq box23830_12_gram2_checked box23830_12_gram3_checked

def box23830_12_gram83 : Tree 12 := .split 0 0x0 1 11 (135501690344450) box23830_12_gram84 box23830_12_gram109
private theorem box23830_12_gram83_checked : box23830_12_gram83.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram83_run box23830_12_gram83_left_eq box23830_12_gram83_right_eq box23830_12_gram84_checked box23830_12_gram109_checked

def box23830_12_gram81 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box23830_12_gram82 box23830_12_gram83
private theorem box23830_12_gram81_checked : box23830_12_gram81.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram81_run box23830_12_gram81_left_eq box23830_12_gram81_right_eq box23830_12_gram82_checked box23830_12_gram83_checked

def box23830_12_gram80 : Tree 12 := .split 11 0x502121303210215321303210215321303210215398b1 1 11 (157284396116449) box23830_12_gram81 box23830_12_gram122
private theorem box23830_12_gram80_checked : box23830_12_gram80.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram80_run box23830_12_gram80_left_eq box23830_12_gram80_right_eq box23830_12_gram81_checked box23830_12_gram122_checked

def box23830_12_gram0 : Tree 12 := .split 10 0x8051502121303210215343912130321061942153 1 11 (113718984572452) box23830_12_gram1 box23830_12_gram80
private theorem box23830_12_gram0_checked : box23830_12_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_start = true :=
  Tree.checkToFrom_split_eq box23830_12_gram0_run box23830_12_gram0_left_eq box23830_12_gram0_right_eq box23830_12_gram1_checked box23830_12_gram80_checked

def box23830_12 : CoherenceTree 12 := .box box23830_12_gram0

theorem box23830_12_checked : box23830_12.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23830_12_gram0)
    box23830_12_start_eq box23830_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
