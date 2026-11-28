module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.box27658_4_gram128

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_4_gram3 : Tree 12 := .split 13 0x3210507353215021213073203210213032102130321032707130 1 7 (-139278035364633) box27658_4_gram4 box27658_4_gram7
private theorem box27658_4_gram3_checked : box27658_4_gram3.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram3_run box27658_4_gram3_left_eq box27658_4_gram3_right_eq box27658_4_gram4_checked box27658_4_gram7_checked

def box27658_4_gram30 : Tree 12 := .split 0 0x0 0 7 (88303735957384) box27658_4_gram31 box27658_4_gram50
private theorem box27658_4_gram30_checked : box27658_4_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram30_run box27658_4_gram30_left_eq box27658_4_gram30_right_eq box27658_4_gram31_checked box27658_4_gram50_checked

def box27658_4_gram24 : Tree 12 := .split 3 0x435054717130 1 7 (-127288159026692) box27658_4_gram25 box27658_4_gram30
private theorem box27658_4_gram24_checked : box27658_4_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram24_run box27658_4_gram24_left_eq box27658_4_gram24_right_eq box27658_4_gram25_checked box27658_4_gram30_checked

def box27658_4_gram2 : Tree 12 := .split 1 0x8271 0 7 (64837470614226) box27658_4_gram3 box27658_4_gram24
private theorem box27658_4_gram2_checked : box27658_4_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram2_run box27658_4_gram2_left_eq box27658_4_gram2_right_eq box27658_4_gram3_checked box27658_4_gram24_checked

def box27658_4_gram70 : Tree 12 := .split 0 0x0 1 7 (-82245317542915) box27658_4_gram71 box27658_4_gram96
private theorem box27658_4_gram70_checked : box27658_4_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram70_run box27658_4_gram70_left_eq box27658_4_gram70_right_eq box27658_4_gram71_checked box27658_4_gram96_checked

def box27658_4_gram60 : Tree 12 := .split 1 0x5471 0 7 (88303735957384) box27658_4_gram61 box27658_4_gram70
private theorem box27658_4_gram60_checked : box27658_4_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram60_run box27658_4_gram60_left_eq box27658_4_gram60_right_eq box27658_4_gram61_checked box27658_4_gram70_checked

def box27658_4_gram59 : Tree 12 := .split 0 0x0 1 7 (-60798525004580) box27658_4_gram60 box27658_4_gram105
private theorem box27658_4_gram59_checked : box27658_4_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram59_run box27658_4_gram59_left_eq box27658_4_gram59_right_eq box27658_4_gram60_checked box27658_4_gram105_checked

def box27658_4_gram57 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27658_4_gram58 box27658_4_gram59
private theorem box27658_4_gram57_checked : box27658_4_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram57_run box27658_4_gram57_left_eq box27658_4_gram57_right_eq box27658_4_gram58_checked box27658_4_gram59_checked

def box27658_4_gram1 : Tree 12 := .split 0 0x0 1 7 (-103692110081250) box27658_4_gram2 box27658_4_gram57
private theorem box27658_4_gram1_checked : box27658_4_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram1_run box27658_4_gram1_left_eq box27658_4_gram1_right_eq box27658_4_gram2_checked box27658_4_gram57_checked

def box27658_4_gram106 : Tree 12 := .split 0 0x0 1 7 (-77036139078541) box27658_4_gram107 box27658_4_gram128
private theorem box27658_4_gram106_checked : box27658_4_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram106_run box27658_4_gram106_left_eq box27658_4_gram106_right_eq box27658_4_gram107_checked box27658_4_gram128_checked

def box27658_4_gram0 : Tree 12 := .split 7 0x50212150b18495637653a1526152 0 7 (111770001300543) box27658_4_gram1 box27658_4_gram106
private theorem box27658_4_gram0_checked : box27658_4_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_start = true :=
  Tree.checkToFrom_split_eq box27658_4_gram0_run box27658_4_gram0_left_eq box27658_4_gram0_right_eq box27658_4_gram1_checked box27658_4_gram106_checked

def box27658_4 : CoherenceTree 12 := .box box27658_4_gram0

theorem box27658_4_checked : box27658_4.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27658_4_gram0)
    box27658_4_start_eq box27658_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
