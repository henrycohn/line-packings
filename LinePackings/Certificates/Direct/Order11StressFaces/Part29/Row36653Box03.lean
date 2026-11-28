module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram39
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram111
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram138
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram187
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram235
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram281
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.box36653_3_gram310

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_3_gram1 : Tree 11 := .split 1 0x5320 0 8 (93026894887998) box36653_3_gram2 box36653_3_gram39
private theorem box36653_3_gram1_checked : box36653_3_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram1_run box36653_3_gram1_left_eq box36653_3_gram1_right_eq box36653_3_gram2_checked box36653_3_gram39_checked

def box36653_3_gram110 : Tree 11 := .split 0 0x0 0 5 (144482044541165) box36653_3_gram111 box36653_3_gram138
private theorem box36653_3_gram110_checked : box36653_3_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram109_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram110_run box36653_3_gram110_left_eq box36653_3_gram110_right_eq box36653_3_gram111_checked box36653_3_gram138_checked

def box36653_3_gram109 : Tree 11 := .split 0 0x0 5 8 (-93026894887999) box36653_3_gram110 box36653_3_gram187
private theorem box36653_3_gram109_checked : box36653_3_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram108_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram109_run box36653_3_gram109_left_eq box36653_3_gram109_right_eq box36653_3_gram110_checked box36653_3_gram187_checked

def box36653_3_gram280 : Tree 11 := .split 0 0x0 0 5 (144482044541165) box36653_3_gram281 box36653_3_gram310
private theorem box36653_3_gram280_checked : box36653_3_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram234_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram280_run box36653_3_gram280_left_eq box36653_3_gram280_right_eq box36653_3_gram281_checked box36653_3_gram310_checked

def box36653_3_gram234 : Tree 11 := .split 0 0x0 5 8 (-93026894887999) box36653_3_gram235 box36653_3_gram280
private theorem box36653_3_gram234_checked : box36653_3_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram108_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram234_run box36653_3_gram234_left_eq box36653_3_gram234_right_eq box36653_3_gram235_checked box36653_3_gram280_checked

def box36653_3_gram108 : Tree 11 := .split 1 0x4051 0 8 (93026894887998) box36653_3_gram109 box36653_3_gram234
private theorem box36653_3_gram108_checked : box36653_3_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram108_run box36653_3_gram108_left_eq box36653_3_gram108_right_eq box36653_3_gram109_checked box36653_3_gram234_checked

def box36653_3_gram0 : Tree 11 := .split 3 0x3260603254a1 0 5 (93026894887998) box36653_3_gram1 box36653_3_gram108
private theorem box36653_3_gram0_checked : box36653_3_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_start = true :=
  Tree.checkToFrom_split_eq box36653_3_gram0_run box36653_3_gram0_left_eq box36653_3_gram0_right_eq box36653_3_gram1_checked box36653_3_gram108_checked

def box36653_3 : CoherenceTree 11 := .box box36653_3_gram0

theorem box36653_3_checked : box36653_3.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (195507329128337, 195937194194333)) (t := box36653_3_gram0)
    box36653_3_start_eq box36653_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
