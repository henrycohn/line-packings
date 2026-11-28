module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.box27702_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.box27702_6_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.box27702_6_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.box27702_6_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.box27702_6_gram74

/-! # Gram checks for row 27702 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_6_gram43 : Tree 12 := .split 2 0x61b8b041 3 11 (-85536448378965) box27702_6_gram44 box27702_6_gram67
private theorem box27702_6_gram43_checked : box27702_6_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram43_run box27702_6_gram43_left_eq box27702_6_gram43_right_eq box27702_6_gram44_checked box27702_6_gram67_checked

def box27702_6_gram33 : Tree 12 := .split 0 0x0 1 11 (62929221345545) box27702_6_gram34 box27702_6_gram43
private theorem box27702_6_gram33_checked : box27702_6_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram33_run box27702_6_gram33_left_eq box27702_6_gram33_right_eq box27702_6_gram34_checked box27702_6_gram43_checked

def box27702_6_gram1 : Tree 12 := .split 0 0x0 3 11 (-125815610414991) box27702_6_gram2 box27702_6_gram33
private theorem box27702_6_gram1_checked : box27702_6_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram1_run box27702_6_gram1_left_eq box27702_6_gram1_right_eq box27702_6_gram2_checked box27702_6_gram33_checked

def box27702_6_gram0 : Tree 12 := .split 15 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b386b041 1 11 (105794334605112) box27702_6_gram1 box27702_6_gram74
private theorem box27702_6_gram0_checked : box27702_6_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_start = true :=
  Tree.checkToFrom_split_eq box27702_6_gram0_run box27702_6_gram0_left_eq box27702_6_gram0_right_eq box27702_6_gram1_checked box27702_6_gram74_checked

def box27702_6 : CoherenceTree 12 := .box box27702_6_gram0

theorem box27702_6_checked : box27702_6.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27702_6_gram0)
    box27702_6_start_eq box27702_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
