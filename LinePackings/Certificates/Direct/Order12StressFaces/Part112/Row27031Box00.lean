module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.box27031_0_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.box27031_0_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.box27031_0_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.box27031_0_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.box27031_0_gram279
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.box27031_0_gram320

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_0_gram2 : Tree 12 := .split 0 0x0 0 7 (108883598559678) box27031_0_gram3 box27031_0_gram66
private theorem box27031_0_gram2_checked : box27031_0_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram2_run box27031_0_gram2_left_eq box27031_0_gram2_right_eq box27031_0_gram3_checked box27031_0_gram66_checked

def box27031_0_gram205 : Tree 12 := .split 1 0x7320 4 7 (-108883598559678) box27031_0_gram206 box27031_0_gram279
private theorem box27031_0_gram205_checked : box27031_0_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram125_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram205_run box27031_0_gram205_left_eq box27031_0_gram205_right_eq box27031_0_gram206_checked box27031_0_gram279_checked

def box27031_0_gram125 : Tree 12 := .split 0 0x0 0 7 (108883598559678) box27031_0_gram126 box27031_0_gram205
private theorem box27031_0_gram125_checked : box27031_0_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram125_run box27031_0_gram125_left_eq box27031_0_gram125_right_eq box27031_0_gram126_checked box27031_0_gram205_checked

def box27031_0_gram1 : Tree 12 := .split 0 0x0 0 10 (-108390407756531) box27031_0_gram2 box27031_0_gram125
private theorem box27031_0_gram1_checked : box27031_0_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram1_run box27031_0_gram1_left_eq box27031_0_gram1_right_eq box27031_0_gram2_checked box27031_0_gram125_checked

def box27031_0_gram0 : Tree 12 := .split 10 0x4210213032102130321021303210213032102130 0 10 (-12623496467615) box27031_0_gram1 box27031_0_gram320
private theorem box27031_0_gram0_checked : box27031_0_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_start = true :=
  Tree.checkToFrom_split_eq box27031_0_gram0_run box27031_0_gram0_left_eq box27031_0_gram0_right_eq box27031_0_gram1_checked box27031_0_gram320_checked

def box27031_0 : CoherenceTree 12 := .box box27031_0_gram0

theorem box27031_0_checked : box27031_0.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27031_0_gram0)
    box27031_0_start_eq box27031_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
