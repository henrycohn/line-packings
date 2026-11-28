module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.box27658_5_gram128

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_5_gram3 : Tree 12 := .split 7 0x7653321021303210213032707130 1 7 (-138512305581273) box27658_5_gram4 box27658_5_gram7
private theorem box27658_5_gram3_checked : box27658_5_gram3.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram3_run box27658_5_gram3_left_eq box27658_5_gram3_right_eq box27658_5_gram4_checked box27658_5_gram7_checked

def box27658_5_gram25 : Tree 12 := .split 1 0x7130 1 7 (-122859257110136) box27658_5_gram26 box27658_5_gram33
private theorem box27658_5_gram25_checked : box27658_5_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram25_run box27658_5_gram25_left_eq box27658_5_gram25_right_eq box27658_5_gram26_checked box27658_5_gram33_checked

def box27658_5_gram24 : Tree 12 := .split 1 0x8071 0 7 (89116408366095) box27658_5_gram25 box27658_5_gram50
private theorem box27658_5_gram24_checked : box27658_5_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram24_run box27658_5_gram24_left_eq box27658_5_gram24_right_eq box27658_5_gram25_checked box27658_5_gram50_checked

def box27658_5_gram2 : Tree 12 := .split 1 0x8271 0 7 (65738790323292) box27658_5_gram3 box27658_5_gram24
private theorem box27658_5_gram2_checked : box27658_5_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram2_run box27658_5_gram2_left_eq box27658_5_gram2_right_eq box27658_5_gram3_checked box27658_5_gram24_checked

def box27658_5_gram70 : Tree 12 := .split 0 0x0 1 7 (-82398451529462) box27658_5_gram71 box27658_5_gram96
private theorem box27658_5_gram70_checked : box27658_5_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram70_run box27658_5_gram70_left_eq box27658_5_gram70_right_eq box27658_5_gram71_checked box27658_5_gram96_checked

def box27658_5_gram60 : Tree 12 := .split 2 0x95405471 0 7 (89116408366095) box27658_5_gram61 box27658_5_gram70
private theorem box27658_5_gram60_checked : box27658_5_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram60_run box27658_5_gram60_left_eq box27658_5_gram60_right_eq box27658_5_gram61_checked box27658_5_gram70_checked

def box27658_5_gram59 : Tree 12 := .split 0 0x0 1 7 (-61260152432203) box27658_5_gram60 box27658_5_gram105
private theorem box27658_5_gram59_checked : box27658_5_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram59_run box27658_5_gram59_left_eq box27658_5_gram59_right_eq box27658_5_gram60_checked box27658_5_gram105_checked

def box27658_5_gram57 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box27658_5_gram58 box27658_5_gram59
private theorem box27658_5_gram57_checked : box27658_5_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram57_run box27658_5_gram57_left_eq box27658_5_gram57_right_eq box27658_5_gram58_checked box27658_5_gram59_checked

def box27658_5_gram1 : Tree 12 := .split 0 0x0 1 7 (-103536750626720) box27658_5_gram2 box27658_5_gram57
private theorem box27658_5_gram1_checked : box27658_5_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram1_run box27658_5_gram1_left_eq box27658_5_gram1_right_eq box27658_5_gram2_checked box27658_5_gram57_checked

def box27658_5_gram106 : Tree 12 := .split 0 0x0 1 7 (-76875330906065) box27658_5_gram107 box27658_5_gram128
private theorem box27658_5_gram106_checked : box27658_5_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram106_run box27658_5_gram106_left_eq box27658_5_gram106_right_eq box27658_5_gram107_checked box27658_5_gram128_checked

def box27658_5_gram0 : Tree 12 := .split 8 0x3210b1849563a1526152502143902150 0 7 (112494026408898) box27658_5_gram1 box27658_5_gram106
private theorem box27658_5_gram0_checked : box27658_5_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_start = true :=
  Tree.checkToFrom_split_eq box27658_5_gram0_run box27658_5_gram0_left_eq box27658_5_gram0_right_eq box27658_5_gram1_checked box27658_5_gram106_checked

def box27658_5 : CoherenceTree 12 := .box box27658_5_gram0

theorem box27658_5_checked : box27658_5.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27658_5_gram0)
    box27658_5_start_eq box27658_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
