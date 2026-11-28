module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.box27758_15_gram150

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_15_gram13 : Tree 12 := .split 0 0x0 1 9 (171771638454617) box27758_15_gram14 box27758_15_gram27
private theorem box27758_15_gram13_checked : box27758_15_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram13_run box27758_15_gram13_left_eq box27758_15_gram13_right_eq box27758_15_gram14_checked box27758_15_gram27_checked

def box27758_15_gram11 : Tree 12 := .split 0 0x0 4 6 (-165712614131303) box27758_15_gram12 box27758_15_gram13
private theorem box27758_15_gram11_checked : box27758_15_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram11_run box27758_15_gram11_left_eq box27758_15_gram11_right_eq box27758_15_gram12_checked box27758_15_gram13_checked

def box27758_15_gram1 : Tree 12 := .split 0 0x0 1 9 (133844419259796) box27758_15_gram2 box27758_15_gram11
private theorem box27758_15_gram1_checked : box27758_15_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram1_run box27758_15_gram1_left_eq box27758_15_gram1_right_eq box27758_15_gram2_checked box27758_15_gram11_checked

def box27758_15_gram43 : Tree 12 := .split 0 0x0 4 6 (-77740127095029) box27758_15_gram44 box27758_15_gram67
private theorem box27758_15_gram43_checked : box27758_15_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram43_run box27758_15_gram43_left_eq box27758_15_gram43_right_eq box27758_15_gram44_checked box27758_15_gram67_checked

def box27758_15_gram105 : Tree 12 := .split 0 0x0 1 9 (171771638454617) box27758_15_gram106 box27758_15_gram137
private theorem box27758_15_gram105_checked : box27758_15_gram105.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram105_run box27758_15_gram105_left_eq box27758_15_gram105_right_eq box27758_15_gram106_checked box27758_15_gram137_checked

def box27758_15_gram104 : Tree 12 := .split 0 0x0 4 6 (-77740127095029) box27758_15_gram105 box27758_15_gram150
private theorem box27758_15_gram104_checked : box27758_15_gram104.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram104_run box27758_15_gram104_left_eq box27758_15_gram104_right_eq box27758_15_gram105_checked box27758_15_gram150_checked

def box27758_15_gram42 : Tree 12 := .split 0 0x0 1 9 (133844419259796) box27758_15_gram43 box27758_15_gram104
private theorem box27758_15_gram42_checked : box27758_15_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram42_run box27758_15_gram42_left_eq box27758_15_gram42_right_eq box27758_15_gram43_checked box27758_15_gram104_checked

def box27758_15_gram0 : Tree 12 := .split 4 0xb398978491538531 4 6 (-121726370613166) box27758_15_gram1 box27758_15_gram42
private theorem box27758_15_gram0_checked : box27758_15_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_start = true :=
  Tree.checkToFrom_split_eq box27758_15_gram0_run box27758_15_gram0_left_eq box27758_15_gram0_right_eq box27758_15_gram1_checked box27758_15_gram42_checked

def box27758_15 : CoherenceTree 12 := .box box27758_15_gram0

theorem box27758_15_checked : box27758_15.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27758_15_gram0)
    box27758_15_start_eq box27758_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
