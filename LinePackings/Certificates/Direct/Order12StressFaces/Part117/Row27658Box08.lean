module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.box27658_8_gram170

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_8_gram14 : Tree 12 := .split 4 0xb384a45143505471 0 7 (66538557062295) box27658_8_gram15 box27658_8_gram28
private theorem box27658_8_gram14_checked : box27658_8_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram14_run box27658_8_gram14_left_eq box27658_8_gram14_right_eq box27658_8_gram15_checked box27658_8_gram28_checked

def box27658_8_gram8 : Tree 12 := .split 1 0x8071 1 7 (-131956563854981) box27658_8_gram9 box27658_8_gram14
private theorem box27658_8_gram8_checked : box27658_8_gram8.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram8_run box27658_8_gram8_left_eq box27658_8_gram8_right_eq box27658_8_gram9_checked box27658_8_gram14_checked

def box27658_8_gram2 : Tree 12 := .split 1 0x3210 0 7 (51769382840894) box27658_8_gram3 box27658_8_gram8
private theorem box27658_8_gram2_checked : box27658_8_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram2_run box27658_8_gram2_left_eq box27658_8_gram2_right_eq box27658_8_gram3_checked box27658_8_gram8_checked

def box27658_8_gram1 : Tree 12 := .split 3 0xa17591748271 0 7 (81307731283696) box27658_8_gram2 box27658_8_gram39
private theorem box27658_8_gram1_checked : box27658_8_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram1_run box27658_8_gram1_left_eq box27658_8_gram1_right_eq box27658_8_gram2_checked box27658_8_gram39_checked

def box27658_8_gram56 : Tree 12 := .split 0 0x0 1 7 (-103116809605574) box27658_8_gram57 box27658_8_gram70
private theorem box27658_8_gram56_checked : box27658_8_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram56_run box27658_8_gram56_left_eq box27658_8_gram56_right_eq box27658_8_gram57_checked box27658_8_gram70_checked

def box27658_8_gram55 : Tree 12 := .split 1 0x8071 0 7 (90536815209986) box27658_8_gram56 box27658_8_gram75
private theorem box27658_8_gram55_checked : box27658_8_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram55_run box27658_8_gram55_left_eq box27658_8_gram55_right_eq box27658_8_gram56_checked box27658_8_gram75_checked

def box27658_8_gram104 : Tree 12 := .split 0 0x0 1 7 (-80006588117722) box27658_8_gram105 box27658_8_gram120
private theorem box27658_8_gram104_checked : box27658_8_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram104_run box27658_8_gram104_left_eq box27658_8_gram104_right_eq box27658_8_gram105_checked box27658_8_gram120_checked

def box27658_8_gram94 : Tree 12 := .split 3 0x854195745471 0 7 (90536815209986) box27658_8_gram95 box27658_8_gram104
private theorem box27658_8_gram94_checked : box27658_8_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram54_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram94_run box27658_8_gram94_left_eq box27658_8_gram94_right_eq box27658_8_gram95_checked box27658_8_gram104_checked

def box27658_8_gram54 : Tree 12 := .split 0 0x0 1 7 (-91561698861648) box27658_8_gram55 box27658_8_gram94
private theorem box27658_8_gram54_checked : box27658_8_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram54_run box27658_8_gram54_left_eq box27658_8_gram54_right_eq box27658_8_gram55_checked box27658_8_gram94_checked

def box27658_8_gram44 : Tree 12 := .split 0 0x0 0 7 (67768221606021) box27658_8_gram45 box27658_8_gram54
private theorem box27658_8_gram44_checked : box27658_8_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram44_run box27658_8_gram44_left_eq box27658_8_gram44_right_eq box27658_8_gram45_checked box27658_8_gram54_checked

def box27658_8_gram43 : Tree 12 := .split 0 0x0 1 7 (-68451477373796) box27658_8_gram44 box27658_8_gram129
private theorem box27658_8_gram43_checked : box27658_8_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram43_run box27658_8_gram43_left_eq box27658_8_gram43_right_eq box27658_8_gram44_checked box27658_8_gram129_checked

def box27658_8_gram136 : Tree 12 := .split 0 0x0 1 7 (-68451477373796) box27658_8_gram137 box27658_8_gram170
private theorem box27658_8_gram136_checked : box27658_8_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram136_run box27658_8_gram136_left_eq box27658_8_gram136_right_eq box27658_8_gram137_checked box27658_8_gram170_checked

def box27658_8_gram42 : Tree 12 := .split 0 0x0 0 7 (113305408813951) box27658_8_gram43 box27658_8_gram136
private theorem box27658_8_gram42_checked : box27658_8_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram42_run box27658_8_gram42_left_eq box27658_8_gram42_right_eq box27658_8_gram43_checked box27658_8_gram136_checked

def box27658_8_gram0 : Tree 12 := .split 7 0x50212150b1847653a15261529140 1 7 (-114671920349500) box27658_8_gram1 box27658_8_gram42
private theorem box27658_8_gram0_checked : box27658_8_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_start = true :=
  Tree.checkToFrom_split_eq box27658_8_gram0_run box27658_8_gram0_left_eq box27658_8_gram0_right_eq box27658_8_gram1_checked box27658_8_gram42_checked

def box27658_8 : CoherenceTree 12 := .box box27658_8_gram0

theorem box27658_8_checked : box27658_8.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27658_8_gram0)
    box27658_8_start_eq box27658_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
