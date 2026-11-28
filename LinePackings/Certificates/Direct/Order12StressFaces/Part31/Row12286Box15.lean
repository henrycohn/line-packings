module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.box12286_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.box12286_15_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.box12286_15_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.box12286_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.box12286_15_gram44

/-! # Gram checks for row 12286 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12286_15_gram14 : Tree 12 := .split 0 0x0 5 6 (93695463457501) box12286_15_gram15 box12286_15_gram30
private theorem box12286_15_gram14_checked : box12286_15_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram14_run box12286_15_gram14_left_eq box12286_15_gram14_right_eq box12286_15_gram15_checked box12286_15_gram30_checked

def box12286_15_gram13 : Tree 12 := .split 0 0x0 6 11 (-70772519806677) box12286_15_gram14 box12286_15_gram43
private theorem box12286_15_gram13_checked : box12286_15_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram13_run box12286_15_gram13_left_eq box12286_15_gram13_right_eq box12286_15_gram14_checked box12286_15_gram43_checked

def box12286_15_gram12 : Tree 12 := .split 0 0x0 5 6 (129400946044848) box12286_15_gram13 box12286_15_gram44
private theorem box12286_15_gram12_checked : box12286_15_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram12_run box12286_15_gram12_left_eq box12286_15_gram12_right_eq box12286_15_gram13_checked box12286_15_gram44_checked

def box12286_15_gram0 : Tree 12 := .split 2 0x74b9b397 6 11 (-111668667659751) box12286_15_gram1 box12286_15_gram12
private theorem box12286_15_gram0_checked : box12286_15_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_start = true :=
  Tree.checkToFrom_split_eq box12286_15_gram0_run box12286_15_gram0_left_eq box12286_15_gram0_right_eq box12286_15_gram1_checked box12286_15_gram12_checked

def box12286_15 : CoherenceTree 12 := .box box12286_15_gram0

theorem box12286_15_checked : box12286_15.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12286_15_gram0)
    box12286_15_start_eq box12286_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
