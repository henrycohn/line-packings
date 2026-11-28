module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.box27785_14_gram76

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_14_gram56 : Tree 12 := .split 6 0xa19797b4b38454a3b4839143 4 8 (-79169832016453) box27785_14_gram57 box27785_14_gram66
private theorem box27785_14_gram56_checked : box27785_14_gram56.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram56_run box27785_14_gram56_left_eq box27785_14_gram56_right_eq box27785_14_gram57_checked box27785_14_gram66_checked

def box27785_14_gram44 : Tree 12 := .split 1 0xa784 3 4 (106746258602763) box27785_14_gram45 box27785_14_gram56
private theorem box27785_14_gram44_checked : box27785_14_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram44_run box27785_14_gram44_left_eq box27785_14_gram44_right_eq box27785_14_gram45_checked box27785_14_gram56_checked

def box27785_14_gram26 : Tree 12 := .split 1 0x4031 4 8 (-89248125968001) box27785_14_gram27 box27785_14_gram44
private theorem box27785_14_gram26_checked : box27785_14_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram26_run box27785_14_gram26_left_eq box27785_14_gram26_right_eq box27785_14_gram27_checked box27785_14_gram44_checked

def box27785_14_gram12 : Tree 12 := .split 0 0x0 3 4 (88294848402036) box27785_14_gram13 box27785_14_gram26
private theorem box27785_14_gram12_checked : box27785_14_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram12_run box27785_14_gram12_left_eq box27785_14_gram12_right_eq box27785_14_gram13_checked box27785_14_gram26_checked

def box27785_14_gram11 : Tree 12 := .split 0 0x0 4 8 (-69091538064904) box27785_14_gram12 box27785_14_gram75
private theorem box27785_14_gram11_checked : box27785_14_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram11_run box27785_14_gram11_left_eq box27785_14_gram11_right_eq box27785_14_gram12_checked box27785_14_gram75_checked

def box27785_14_gram10 : Tree 12 := .split 0 0x0 3 4 (125197668803491) box27785_14_gram11 box27785_14_gram76
private theorem box27785_14_gram10_checked : box27785_14_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram10_run box27785_14_gram10_left_eq box27785_14_gram10_right_eq box27785_14_gram11_checked box27785_14_gram76_checked

def box27785_14_gram0 : Tree 12 := .split 11 0x321076b221303210b27676b284302130637182714390 4 8 (-109404713871097) box27785_14_gram1 box27785_14_gram10
private theorem box27785_14_gram0_checked : box27785_14_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_start = true :=
  Tree.checkToFrom_split_eq box27785_14_gram0_run box27785_14_gram0_left_eq box27785_14_gram0_right_eq box27785_14_gram1_checked box27785_14_gram10_checked

def box27785_14 : CoherenceTree 12 := .box box27785_14_gram0

theorem box27785_14_checked : box27785_14.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27785_14_gram0)
    box27785_14_start_eq box27785_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
