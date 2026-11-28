module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram4
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram37
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram63
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram83
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram108
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram129
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram150
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram181
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram194
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram209
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram231
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram260
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram284
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram323
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.box36647_1_gram336

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_1_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (39569293513950) box36647_1_gram4 box36647_1_gram37
private theorem box36647_1_gram3_checked : box36647_1_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram3_run box36647_1_gram3_left_eq box36647_1_gram3_right_eq box36647_1_gram4_checked box36647_1_gram37_checked

def box36647_1_gram82 : Tree 11 := .split 4 0x5062927676526052 4 5 (13651265089218) box36647_1_gram83 box36647_1_gram108
private theorem box36647_1_gram82_checked : box36647_1_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram82_run box36647_1_gram82_left_eq box36647_1_gram82_right_eq box36647_1_gram83_checked box36647_1_gram108_checked

def box36647_1_gram62 : Tree 11 := .split 2 0xa4968694 5 6 (143241407212878) box36647_1_gram63 box36647_1_gram82
private theorem box36647_1_gram62_checked : box36647_1_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram61_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram62_run box36647_1_gram62_left_eq box36647_1_gram62_right_eq box36647_1_gram63_checked box36647_1_gram82_checked

def box36647_1_gram61 : Tree 11 := .split 3 0x9154a4514251 4 6 (-143241407212878) box36647_1_gram62 box36647_1_gram129
private theorem box36647_1_gram61_checked : box36647_1_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram60_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram61_run box36647_1_gram61_left_eq box36647_1_gram61_right_eq box36647_1_gram62_checked box36647_1_gram129_checked

def box36647_1_gram149 : Tree 11 := .split 1 0xa496 5 6 (143241407212878) box36647_1_gram150 box36647_1_gram181
private theorem box36647_1_gram149_checked : box36647_1_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram148_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram149_run box36647_1_gram149_left_eq box36647_1_gram149_right_eq box36647_1_gram150_checked box36647_1_gram181_checked

def box36647_1_gram148 : Tree 11 := .split 0 0x0 4 6 (-143241407212878) box36647_1_gram149 box36647_1_gram194
private theorem box36647_1_gram148_checked : box36647_1_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram60_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram148_run box36647_1_gram148_left_eq box36647_1_gram148_right_eq box36647_1_gram149_checked box36647_1_gram194_checked

def box36647_1_gram60 : Tree 11 := .split 0 0x0 4 5 (39569293513950) box36647_1_gram61 box36647_1_gram148
private theorem box36647_1_gram60_checked : box36647_1_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram60_run box36647_1_gram60_left_eq box36647_1_gram60_right_eq box36647_1_gram61_checked box36647_1_gram148_checked

def box36647_1_gram2 : Tree 11 := .split 0 0x0 5 6 (91405350363414) box36647_1_gram3 box36647_1_gram60
private theorem box36647_1_gram2_checked : box36647_1_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram2_run box36647_1_gram2_left_eq box36647_1_gram2_right_eq box36647_1_gram3_checked box36647_1_gram60_checked

def box36647_1_gram1 : Tree 11 := .split 0 0x0 4 6 (-91405350363414) box36647_1_gram2 box36647_1_gram209
private theorem box36647_1_gram1_checked : box36647_1_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram1_run box36647_1_gram1_left_eq box36647_1_gram1_right_eq box36647_1_gram2_checked box36647_1_gram209_checked

def box36647_1_gram230 : Tree 11 := .split 1 0xa265 4 5 (143241407212878) box36647_1_gram231 box36647_1_gram260
private theorem box36647_1_gram230_checked : box36647_1_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram229_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram230_run box36647_1_gram230_left_eq box36647_1_gram230_right_eq box36647_1_gram231_checked box36647_1_gram260_checked

def box36647_1_gram283 : Tree 11 := .split 0 0x0 4 5 (143241407212878) box36647_1_gram284 box36647_1_gram323
private theorem box36647_1_gram283_checked : box36647_1_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram229_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram283_run box36647_1_gram283_left_eq box36647_1_gram283_right_eq box36647_1_gram284_checked box36647_1_gram323_checked

def box36647_1_gram229 : Tree 11 := .split 0 0x0 5 6 (91405350363414) box36647_1_gram230 box36647_1_gram283
private theorem box36647_1_gram229_checked : box36647_1_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram228_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram229_run box36647_1_gram229_left_eq box36647_1_gram229_right_eq box36647_1_gram230_checked box36647_1_gram283_checked

def box36647_1_gram228 : Tree 11 := .split 1 0xa451 4 6 (-91405350363414) box36647_1_gram229 box36647_1_gram336
private theorem box36647_1_gram228_checked : box36647_1_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram228_run box36647_1_gram228_left_eq box36647_1_gram228_right_eq box36647_1_gram229_checked box36647_1_gram336_checked

def box36647_1_gram0 : Tree 11 := .split 0 0x0 4 5 (91405350363414) box36647_1_gram1 box36647_1_gram228
private theorem box36647_1_gram0_checked : box36647_1_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_start = true :=
  Tree.checkToFrom_split_eq box36647_1_gram0_run box36647_1_gram0_left_eq box36647_1_gram0_right_eq box36647_1_gram1_checked box36647_1_gram228_checked

def box36647_1 : CoherenceTree 11 := .box box36647_1_gram0

theorem box36647_1_checked : box36647_1.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box36647_1_gram0)
    box36647_1_start_eq box36647_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
