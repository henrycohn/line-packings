module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.box30300_12_gram134

/-! # Gram checks for row 30300 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_12_gram5 : Tree 12 := .split 1 0x5362 4 5 (91703799483355) box30300_12_gram6 box30300_12_gram17
private theorem box30300_12_gram5_checked : box30300_12_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram5_run box30300_12_gram5_left_eq box30300_12_gram5_right_eq box30300_12_gram6_checked box30300_12_gram17_checked

def box30300_12_gram58 : Tree 12 := .split 1 0xa254 5 6 (86712710491987) box30300_12_gram59 box30300_12_gram74
private theorem box30300_12_gram58_checked : box30300_12_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram58_run box30300_12_gram58_left_eq box30300_12_gram58_right_eq box30300_12_gram59_checked box30300_12_gram74_checked

def box30300_12_gram28 : Tree 12 := .split 0 0x0 4 5 (91703799483355) box30300_12_gram29 box30300_12_gram58
private theorem box30300_12_gram28_checked : box30300_12_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram28_run box30300_12_gram28_left_eq box30300_12_gram28_right_eq box30300_12_gram29_checked box30300_12_gram58_checked

def box30300_12_gram4 : Tree 12 := .split 3 0xb194b4659154 5 6 (66671194156144) box30300_12_gram5 box30300_12_gram28
private theorem box30300_12_gram4_checked : box30300_12_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram4_run box30300_12_gram4_left_eq box30300_12_gram4_right_eq box30300_12_gram5_checked box30300_12_gram28_checked

def box30300_12_gram2 : Tree 12 := .split 0 0x0 4 5 (69998586817056) box30300_12_gram3 box30300_12_gram4
private theorem box30300_12_gram2_checked : box30300_12_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram2_run box30300_12_gram2_left_eq box30300_12_gram2_right_eq box30300_12_gram3_checked box30300_12_gram4_checked

def box30300_12_gram1 : Tree 12 := .split 0 0x0 5 6 (106754226827830) box30300_12_gram2 box30300_12_gram89
private theorem box30300_12_gram1_checked : box30300_12_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram1_run box30300_12_gram1_left_eq box30300_12_gram1_right_eq box30300_12_gram2_checked box30300_12_gram89_checked

def box30300_12_gram110 : Tree 12 := .split 15 0x6032326531655062603253613165b5943260531054863165536250626052 4 5 (135540179104667) box30300_12_gram111 box30300_12_gram120
private theorem box30300_12_gram110_checked : box30300_12_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram110_run box30300_12_gram110_left_eq box30300_12_gram110_right_eq box30300_12_gram111_checked box30300_12_gram120_checked

def box30300_12_gram109 : Tree 12 := .split 0 0x0 5 6 (53348577415294) box30300_12_gram110 box30300_12_gram123
private theorem box30300_12_gram109_checked : box30300_12_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram109_run box30300_12_gram109_left_eq box30300_12_gram109_right_eq box30300_12_gram110_checked box30300_12_gram123_checked

def box30300_12_gram108 : Tree 12 := .split 9 0x3140405153205486b465a254504265415041 5 6 (80108993346130) box30300_12_gram109 box30300_12_gram134
private theorem box30300_12_gram108_checked : box30300_12_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram108_run box30300_12_gram108_left_eq box30300_12_gram108_right_eq box30300_12_gram109_checked box30300_12_gram134_checked

def box30300_12_gram0 : Tree 12 := .split 5 0x53206032326096b87263 4 5 (113409012149654) box30300_12_gram1 box30300_12_gram108
private theorem box30300_12_gram0_checked : box30300_12_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_start = true :=
  Tree.checkToFrom_split_eq box30300_12_gram0_run box30300_12_gram0_left_eq box30300_12_gram0_right_eq box30300_12_gram1_checked box30300_12_gram108_checked

def box30300_12 : CoherenceTree 12 := .box box30300_12_gram0

theorem box30300_12_checked : box30300_12.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30300_12_gram0)
    box30300_12_start_eq box30300_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
