module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram43
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram127
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram161
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram180
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram224
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram243
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram293
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram355
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram399
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.box36653_6_gram448

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_6_gram1 : Tree 11 := .split 2 0x21505320 0 8 (95469058943211) box36653_6_gram2 box36653_6_gram43
private theorem box36653_6_gram1_checked : box36653_6_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram1_run box36653_6_gram1_left_eq box36653_6_gram1_right_eq box36653_6_gram2_checked box36653_6_gram43_checked

def box36653_6_gram160 : Tree 11 := .split 0 0x0 0 8 (44590193718657) box36653_6_gram161 box36653_6_gram180
private theorem box36653_6_gram160_checked : box36653_6_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram126_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram160_run box36653_6_gram160_left_eq box36653_6_gram160_right_eq box36653_6_gram161_checked box36653_6_gram180_checked

def box36653_6_gram126 : Tree 11 := .split 0 0x0 0 5 (146347924167765) box36653_6_gram127 box36653_6_gram160
private theorem box36653_6_gram126_checked : box36653_6_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram125_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram126_run box36653_6_gram126_left_eq box36653_6_gram126_right_eq box36653_6_gram127_checked box36653_6_gram160_checked

def box36653_6_gram223 : Tree 11 := .split 0 0x0 0 5 (146347924167765) box36653_6_gram224 box36653_6_gram243
private theorem box36653_6_gram223_checked : box36653_6_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram125_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram223_run box36653_6_gram223_left_eq box36653_6_gram223_right_eq box36653_6_gram224_checked box36653_6_gram243_checked

def box36653_6_gram125 : Tree 11 := .split 0 0x0 5 8 (-95469058943212) box36653_6_gram126 box36653_6_gram223
private theorem box36653_6_gram125_checked : box36653_6_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram124_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram125_run box36653_6_gram125_left_eq box36653_6_gram125_right_eq box36653_6_gram126_checked box36653_6_gram223_checked

def box36653_6_gram398 : Tree 11 := .split 0 0x0 0 8 (146347924167765) box36653_6_gram399 box36653_6_gram448
private theorem box36653_6_gram398_checked : box36653_6_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram354_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram398_run box36653_6_gram398_left_eq box36653_6_gram398_right_eq box36653_6_gram399_checked box36653_6_gram448_checked

def box36653_6_gram354 : Tree 11 := .split 0 0x0 0 5 (146347924167765) box36653_6_gram355 box36653_6_gram398
private theorem box36653_6_gram354_checked : box36653_6_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram292_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram354_run box36653_6_gram354_left_eq box36653_6_gram354_right_eq box36653_6_gram355_checked box36653_6_gram398_checked

def box36653_6_gram292 : Tree 11 := .split 0 0x0 5 8 (-95469058943212) box36653_6_gram293 box36653_6_gram354
private theorem box36653_6_gram292_checked : box36653_6_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram124_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram292_run box36653_6_gram292_left_eq box36653_6_gram292_right_eq box36653_6_gram293_checked box36653_6_gram354_checked

def box36653_6_gram124 : Tree 11 := .split 1 0x4051 0 8 (95469058943211) box36653_6_gram125 box36653_6_gram292
private theorem box36653_6_gram124_checked : box36653_6_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram124_run box36653_6_gram124_left_eq box36653_6_gram124_right_eq box36653_6_gram125_checked box36653_6_gram292_checked

def box36653_6_gram0 : Tree 11 := .split 3 0x603254a13260 0 5 (95469058943211) box36653_6_gram1 box36653_6_gram124
private theorem box36653_6_gram0_checked : box36653_6_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_start = true :=
  Tree.checkToFrom_split_eq box36653_6_gram0_run box36653_6_gram0_left_eq box36653_6_gram0_right_eq box36653_6_gram1_checked box36653_6_gram124_checked

def box36653_6 : CoherenceTree 11 := .box box36653_6_gram0

theorem box36653_6_checked : box36653_6.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box36653_6_gram0)
    box36653_6_start_eq box36653_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
