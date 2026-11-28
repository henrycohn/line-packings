module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.box30300_8_gram122

/-! # Gram checks for row 30300 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_8_gram46 : Tree 12 := .split 0 0x0 5 6 (85159430561877) box30300_8_gram47 box30300_8_gram56
private theorem box30300_8_gram46_checked : box30300_8_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram46_run box30300_8_gram46_left_eq box30300_8_gram46_right_eq box30300_8_gram47_checked box30300_8_gram56_checked

def box30300_8_gram28 : Tree 12 := .split 0 0x0 4 5 (91561698861648) box30300_8_gram29 box30300_8_gram46
private theorem box30300_8_gram28_checked : box30300_8_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram28_run box30300_8_gram28_left_eq box30300_8_gram28_right_eq box30300_8_gram29_checked box30300_8_gram46_checked

def box30300_8_gram8 : Tree 12 := .split 3 0xb194b4659154 5 6 (64183298507282) box30300_8_gram9 box30300_8_gram28
private theorem box30300_8_gram8_checked : box30300_8_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram8_run box30300_8_gram8_left_eq box30300_8_gram8_right_eq box30300_8_gram9_checked box30300_8_gram28_checked

def box30300_8_gram2 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box30300_8_gram3 box30300_8_gram8
private theorem box30300_8_gram2_checked : box30300_8_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram2_run box30300_8_gram2_left_eq box30300_8_gram2_right_eq box30300_8_gram3_checked box30300_8_gram8_checked

def box30300_8_gram1 : Tree 12 := .split 0 0x0 5 6 (106135562616473) box30300_8_gram2 box30300_8_gram71
private theorem box30300_8_gram1_checked : box30300_8_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram1_run box30300_8_gram1_left_eq box30300_8_gram1_right_eq box30300_8_gram2_checked box30300_8_gram71_checked

def box30300_8_gram96 : Tree 12 := .split 0 0x0 5 6 (50153109440626) box30300_8_gram97 box30300_8_gram106
private theorem box30300_8_gram96_checked : box30300_8_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram95_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram96_run box30300_8_gram96_left_eq box30300_8_gram96_right_eq box30300_8_gram97_checked box30300_8_gram106_checked

def box30300_8_gram95 : Tree 12 := .split 3 0x314040515486 4 5 (143508736783988) box30300_8_gram96 box30300_8_gram119
private theorem box30300_8_gram95_checked : box30300_8_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram94_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram95_run box30300_8_gram95_left_eq box30300_8_gram95_right_eq box30300_8_gram96_checked box30300_8_gram119_checked

def box30300_8_gram94 : Tree 12 := .split 3 0xa25450425041 5 6 (78075184483161) box30300_8_gram95 box30300_8_gram122
private theorem box30300_8_gram94_checked : box30300_8_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram94_run box30300_8_gram94_left_eq box30300_8_gram94_right_eq box30300_8_gram95_checked box30300_8_gram122_checked

def box30300_8_gram0 : Tree 12 := .split 6 0x532032606032659296b87263 4 5 (114671920349500) box30300_8_gram1 box30300_8_gram94
private theorem box30300_8_gram0_checked : box30300_8_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_start = true :=
  Tree.checkToFrom_split_eq box30300_8_gram0_run box30300_8_gram0_left_eq box30300_8_gram0_right_eq box30300_8_gram1_checked box30300_8_gram94_checked

def box30300_8 : CoherenceTree 12 := .box box30300_8_gram0

theorem box30300_8_checked : box30300_8.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30300_8_gram0)
    box30300_8_start_eq box30300_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
