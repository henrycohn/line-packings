module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram4
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram29
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram50
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram71
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram105
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram124
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram147
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram164
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram189
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram211
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram242
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram266
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram305
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.box36647_0_gram318

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_0_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (38571021834007) box36647_0_gram4 box36647_0_gram29
private theorem box36647_0_gram3_checked : box36647_0_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram3_run box36647_0_gram3_left_eq box36647_0_gram3_right_eq box36647_0_gram4_checked box36647_0_gram29_checked

def box36647_0_gram49 : Tree 11 := .split 3 0x615221a5a265 4 5 (38571021834007) box36647_0_gram50 box36647_0_gram71
private theorem box36647_0_gram49_checked : box36647_0_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram48_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram49_run box36647_0_gram49_left_eq box36647_0_gram49_right_eq box36647_0_gram50_checked box36647_0_gram71_checked

def box36647_0_gram104 : Tree 11 := .split 2 0xa4968694 5 6 (168634836135957) box36647_0_gram105 box36647_0_gram124
private theorem box36647_0_gram104_checked : box36647_0_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram103_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram104_run box36647_0_gram104_left_eq box36647_0_gram104_right_eq box36647_0_gram105_checked box36647_0_gram124_checked

def box36647_0_gram103 : Tree 11 := .split 1 0x4251 4 6 (-142622073275568) box36647_0_gram104 box36647_0_gram147
private theorem box36647_0_gram103_checked : box36647_0_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram103_run box36647_0_gram103_left_eq box36647_0_gram103_right_eq box36647_0_gram104_checked box36647_0_gram147_checked

def box36647_0_gram102 : Tree 11 := .split 12 0x21505062615260525062605295a6927621a5a26550627652 4 5 (38571021834007) box36647_0_gram103 box36647_0_gram164
private theorem box36647_0_gram102_checked : box36647_0_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram102_run box36647_0_gram102_left_eq box36647_0_gram102_right_eq box36647_0_gram103_checked box36647_0_gram164_checked

def box36647_0_gram48 : Tree 11 := .split 0 0x0 5 6 (142622073275567) box36647_0_gram49 box36647_0_gram102
private theorem box36647_0_gram48_checked : box36647_0_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram48_run box36647_0_gram48_left_eq box36647_0_gram48_right_eq box36647_0_gram49_checked box36647_0_gram102_checked

def box36647_0_gram2 : Tree 11 := .split 0 0x0 5 6 (90596547554787) box36647_0_gram3 box36647_0_gram48
private theorem box36647_0_gram2_checked : box36647_0_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram2_run box36647_0_gram2_left_eq box36647_0_gram2_right_eq box36647_0_gram3_checked box36647_0_gram48_checked

def box36647_0_gram1 : Tree 11 := .split 1 0x4251 4 6 (-90596547554788) box36647_0_gram2 box36647_0_gram189
private theorem box36647_0_gram1_checked : box36647_0_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram1_run box36647_0_gram1_left_eq box36647_0_gram1_right_eq box36647_0_gram2_checked box36647_0_gram189_checked

def box36647_0_gram210 : Tree 11 := .split 2 0x61a5a265 4 5 (142622073275567) box36647_0_gram211 box36647_0_gram242
private theorem box36647_0_gram210_checked : box36647_0_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram209_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram210_run box36647_0_gram210_left_eq box36647_0_gram210_right_eq box36647_0_gram211_checked box36647_0_gram242_checked

def box36647_0_gram265 : Tree 11 := .split 0 0x0 4 5 (142622073275567) box36647_0_gram266 box36647_0_gram305
private theorem box36647_0_gram265_checked : box36647_0_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram209_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram265_run box36647_0_gram265_left_eq box36647_0_gram265_right_eq box36647_0_gram266_checked box36647_0_gram305_checked

def box36647_0_gram209 : Tree 11 := .split 0 0x0 5 6 (90596547554787) box36647_0_gram210 box36647_0_gram265
private theorem box36647_0_gram209_checked : box36647_0_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram208_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram209_run box36647_0_gram209_left_eq box36647_0_gram209_right_eq box36647_0_gram210_checked box36647_0_gram265_checked

def box36647_0_gram208 : Tree 11 := .split 1 0xa451 4 6 (-90596547554788) box36647_0_gram209 box36647_0_gram318
private theorem box36647_0_gram208_checked : box36647_0_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram208_run box36647_0_gram208_left_eq box36647_0_gram208_right_eq box36647_0_gram209_checked box36647_0_gram318_checked

def box36647_0_gram0 : Tree 11 := .split 1 0x3270 4 5 (90596547554787) box36647_0_gram1 box36647_0_gram208
private theorem box36647_0_gram0_checked : box36647_0_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_start = true :=
  Tree.checkToFrom_split_eq box36647_0_gram0_run box36647_0_gram0_left_eq box36647_0_gram0_right_eq box36647_0_gram1_checked box36647_0_gram208_checked

def box36647_0 : CoherenceTree 11 := .box box36647_0_gram0

theorem box36647_0_checked : box36647_0.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box36647_0_gram0)
    box36647_0_start_eq box36647_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
