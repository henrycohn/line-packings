module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.box27758_14_gram138

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_14_gram1 : Tree 12 := .split 0 0x0 1 9 (133202044065256) box27758_14_gram2 box27758_14_gram11
private theorem box27758_14_gram1_checked : box27758_14_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram1_run box27758_14_gram1_left_eq box27758_14_gram1_right_eq box27758_14_gram2_checked box27758_14_gram11_checked

def box27758_14_gram65 : Tree 12 := .split 0 0x0 1 9 (95138355226631) box27758_14_gram66 box27758_14_gram79
private theorem box27758_14_gram65_checked : box27758_14_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram65_run box27758_14_gram65_left_eq box27758_14_gram65_right_eq box27758_14_gram66_checked box27758_14_gram79_checked

def box27758_14_gram41 : Tree 12 := .split 0 0x0 4 6 (-76870494558632) box27758_14_gram42 box27758_14_gram65
private theorem box27758_14_gram41_checked : box27758_14_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram41_run box27758_14_gram41_left_eq box27758_14_gram41_right_eq box27758_14_gram42_checked box27758_14_gram65_checked

def box27758_14_gram103 : Tree 12 := .split 0 0x0 1 9 (171265732903881) box27758_14_gram104 box27758_14_gram127
private theorem box27758_14_gram103_checked : box27758_14_gram103.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram103_run box27758_14_gram103_left_eq box27758_14_gram103_right_eq box27758_14_gram104_checked box27758_14_gram127_checked

def box27758_14_gram102 : Tree 12 := .split 0 0x0 4 6 (-76870494558632) box27758_14_gram103 box27758_14_gram138
private theorem box27758_14_gram102_checked : box27758_14_gram102.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram102_run box27758_14_gram102_left_eq box27758_14_gram102_right_eq box27758_14_gram103_checked box27758_14_gram138_checked

def box27758_14_gram40 : Tree 12 := .split 0 0x0 1 9 (133202044065256) box27758_14_gram41 box27758_14_gram102
private theorem box27758_14_gram40_checked : box27758_14_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram40_run box27758_14_gram40_left_eq box27758_14_gram40_right_eq box27758_14_gram41_checked box27758_14_gram102_checked

def box27758_14_gram0 : Tree 12 := .split 4 0xb398978485319140 4 6 (-121023470286590) box27758_14_gram1 box27758_14_gram40
private theorem box27758_14_gram0_checked : box27758_14_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_start = true :=
  Tree.checkToFrom_split_eq box27758_14_gram0_run box27758_14_gram0_left_eq box27758_14_gram0_right_eq box27758_14_gram1_checked box27758_14_gram40_checked

def box27758_14 : CoherenceTree 12 := .box box27758_14_gram0

theorem box27758_14_checked : box27758_14.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27758_14_gram0)
    box27758_14_start_eq box27758_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
