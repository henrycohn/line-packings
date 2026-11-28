module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.box30300_9_gram122

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_9_gram46 : Tree 12 := .split 2 0xb465a654 5 6 (85553168844910) box30300_9_gram47 box30300_9_gram58
private theorem box30300_9_gram46_checked : box30300_9_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram46_run box30300_9_gram46_left_eq box30300_9_gram46_right_eq box30300_9_gram47_checked box30300_9_gram58_checked

def box30300_9_gram24 : Tree 12 := .split 0 0x0 4 5 (91745244138072) box30300_9_gram25 box30300_9_gram46
private theorem box30300_9_gram24_checked : box30300_9_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram24_run box30300_9_gram24_left_eq box30300_9_gram24_right_eq box30300_9_gram25_checked box30300_9_gram46_checked

def box30300_9_gram4 : Tree 12 := .split 3 0xb194b4659154 5 6 (64807914850578) box30300_9_gram5 box30300_9_gram24
private theorem box30300_9_gram4_checked : box30300_9_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram4_run box30300_9_gram4_left_eq box30300_9_gram4_right_eq box30300_9_gram5_checked box30300_9_gram24_checked

def box30300_9_gram2 : Tree 12 := .split 0 0x0 4 5 (68935965046019) box30300_9_gram3 box30300_9_gram4
private theorem box30300_9_gram2_checked : box30300_9_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram2_run box30300_9_gram2_left_eq box30300_9_gram2_right_eq box30300_9_gram3_checked box30300_9_gram4_checked

def box30300_9_gram1 : Tree 12 := .split 0 0x0 5 6 (106298422839242) box30300_9_gram2 box30300_9_gram75
private theorem box30300_9_gram1_checked : box30300_9_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram1_run box30300_9_gram1_left_eq box30300_9_gram1_right_eq box30300_9_gram2_checked box30300_9_gram75_checked

def box30300_9_gram96 : Tree 12 := .split 0 0x0 5 6 (50906503899147) box30300_9_gram97 box30300_9_gram106
private theorem box30300_9_gram96_checked : box30300_9_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram95_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram96_run box30300_9_gram96_left_eq box30300_9_gram96_right_eq box30300_9_gram97_checked box30300_9_gram106_checked

def box30300_9_gram95 : Tree 12 := .split 1 0x5486 4 5 (142674250341682) box30300_9_gram96 box30300_9_gram119
private theorem box30300_9_gram95_checked : box30300_9_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram94_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram95_run box30300_9_gram95_left_eq box30300_9_gram95_right_eq box30300_9_gram96_checked box30300_9_gram119_checked

def box30300_9_gram94 : Tree 12 := .split 8 0x3140405153205486a254504265415041 5 6 (78495600936381) box30300_9_gram95 box30300_9_gram122
private theorem box30300_9_gram94_checked : box30300_9_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram94_run box30300_9_gram94_left_eq box30300_9_gram94_right_eq box30300_9_gram95_checked box30300_9_gram122_checked

def box30300_9_gram0 : Tree 12 := .split 4 0x6032326096b87263 4 5 (114554523230125) box30300_9_gram1 box30300_9_gram94
private theorem box30300_9_gram0_checked : box30300_9_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_start = true :=
  Tree.checkToFrom_split_eq box30300_9_gram0_run box30300_9_gram0_left_eq box30300_9_gram0_right_eq box30300_9_gram1_checked box30300_9_gram94_checked

def box30300_9 : CoherenceTree 12 := .box box30300_9_gram0

theorem box30300_9_checked : box30300_9.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30300_9_gram0)
    box30300_9_start_eq box30300_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
