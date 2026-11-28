module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram4
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram37
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram66
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram99
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram141
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram166
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram199
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram210
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram231
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram257
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram294
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram319
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram346
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram355
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.box36647_2_gram370

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_2_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (40569534647557) box36647_2_gram4 box36647_2_gram37
private theorem box36647_2_gram3_checked : box36647_2_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram3_run box36647_2_gram3_left_eq box36647_2_gram3_right_eq box36647_2_gram4_checked box36647_2_gram37_checked

def box36647_2_gram65 : Tree 11 := .split 3 0x615221a5a265 4 5 (40569534647557) box36647_2_gram66 box36647_2_gram99
private theorem box36647_2_gram65_checked : box36647_2_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram65_run box36647_2_gram65_left_eq box36647_2_gram65_right_eq box36647_2_gram66_checked box36647_2_gram99_checked

def box36647_2_gram140 : Tree 11 := .split 1 0x8694 5 6 (169684363381540) box36647_2_gram141 box36647_2_gram166
private theorem box36647_2_gram140_checked : box36647_2_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram139_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram140_run box36647_2_gram140_left_eq box36647_2_gram140_right_eq box36647_2_gram141_checked box36647_2_gram166_checked

def box36647_2_gram139 : Tree 11 := .split 1 0xa451 4 6 (-143861397634744) box36647_2_gram140 box36647_2_gram199
private theorem box36647_2_gram139_checked : box36647_2_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram138_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram139_run box36647_2_gram139_left_eq box36647_2_gram139_right_eq box36647_2_gram140_checked box36647_2_gram199_checked

def box36647_2_gram138 : Tree 11 := .split 7 0x5062605295a69276506276526052 4 5 (40569534647557) box36647_2_gram139 box36647_2_gram210
private theorem box36647_2_gram138_checked : box36647_2_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram138_run box36647_2_gram138_left_eq box36647_2_gram138_right_eq box36647_2_gram139_checked box36647_2_gram210_checked

def box36647_2_gram64 : Tree 11 := .split 0 0x0 5 6 (143861397634743) box36647_2_gram65 box36647_2_gram138
private theorem box36647_2_gram64_checked : box36647_2_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram64_run box36647_2_gram64_left_eq box36647_2_gram64_right_eq box36647_2_gram65_checked box36647_2_gram138_checked

def box36647_2_gram2 : Tree 11 := .split 0 0x0 5 6 (92215466141150) box36647_2_gram3 box36647_2_gram64
private theorem box36647_2_gram2_checked : box36647_2_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram2_run box36647_2_gram2_left_eq box36647_2_gram2_right_eq box36647_2_gram3_checked box36647_2_gram64_checked

def box36647_2_gram1 : Tree 11 := .split 1 0x4251 4 6 (-92215466141151) box36647_2_gram2 box36647_2_gram231
private theorem box36647_2_gram1_checked : box36647_2_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram1_run box36647_2_gram1_left_eq box36647_2_gram1_right_eq box36647_2_gram2_checked box36647_2_gram231_checked

def box36647_2_gram256 : Tree 11 := .split 1 0xa265 4 5 (143861397634743) box36647_2_gram257 box36647_2_gram294
private theorem box36647_2_gram256_checked : box36647_2_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram255_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram256_run box36647_2_gram256_left_eq box36647_2_gram256_right_eq box36647_2_gram257_checked box36647_2_gram294_checked

def box36647_2_gram318 : Tree 11 := .split 0 0x0 5 6 (143861397634743) box36647_2_gram319 box36647_2_gram346
private theorem box36647_2_gram318_checked : box36647_2_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram317_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram318_run box36647_2_gram318_left_eq box36647_2_gram318_right_eq box36647_2_gram319_checked box36647_2_gram346_checked

def box36647_2_gram317 : Tree 11 := .split 0 0x0 4 5 (143861397634743) box36647_2_gram318 box36647_2_gram355
private theorem box36647_2_gram317_checked : box36647_2_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram255_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram317_run box36647_2_gram317_left_eq box36647_2_gram317_right_eq box36647_2_gram318_checked box36647_2_gram355_checked

def box36647_2_gram255 : Tree 11 := .split 0 0x0 5 6 (92215466141150) box36647_2_gram256 box36647_2_gram317
private theorem box36647_2_gram255_checked : box36647_2_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram254_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram255_run box36647_2_gram255_left_eq box36647_2_gram255_right_eq box36647_2_gram256_checked box36647_2_gram317_checked

def box36647_2_gram254 : Tree 11 := .split 1 0xa451 4 6 (-92215466141151) box36647_2_gram255 box36647_2_gram370
private theorem box36647_2_gram254_checked : box36647_2_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram254_run box36647_2_gram254_left_eq box36647_2_gram254_right_eq box36647_2_gram255_checked box36647_2_gram370_checked

def box36647_2_gram0 : Tree 11 := .split 1 0x3270 4 5 (92215466141150) box36647_2_gram1 box36647_2_gram254
private theorem box36647_2_gram0_checked : box36647_2_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_start = true :=
  Tree.checkToFrom_split_eq box36647_2_gram0_run box36647_2_gram0_left_eq box36647_2_gram0_right_eq box36647_2_gram1_checked box36647_2_gram254_checked

def box36647_2 : CoherenceTree 11 := .box box36647_2_gram0

theorem box36647_2_checked : box36647_2.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box36647_2_gram0)
    box36647_2_start_eq box36647_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
