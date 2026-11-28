module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.box27970_7_gram96

/-! # Gram checks for row 27970 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_7_gram12 : Tree 12 := .split 0 0x0 1 11 (51288410796311) box27970_7_gram13 box27970_7_gram28
private theorem box27970_7_gram12_checked : box27970_7_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram12_run box27970_7_gram12_left_eq box27970_7_gram12_right_eq box27970_7_gram13_checked box27970_7_gram28_checked

def box27970_7_gram2 : Tree 12 := .split 0 0x0 3 11 (-160344178163677) box27970_7_gram3 box27970_7_gram12
private theorem box27970_7_gram2_checked : box27970_7_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram2_run box27970_7_gram2_left_eq box27970_7_gram2_right_eq box27970_7_gram3_checked box27970_7_gram12_checked

def box27970_7_gram1 : Tree 12 := .split 0 0x0 1 11 (81430220119842) box27970_7_gram2 box27970_7_gram45
private theorem box27970_7_gram1_checked : box27970_7_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram1_run box27970_7_gram1_left_eq box27970_7_gram1_right_eq box27970_7_gram2_checked box27970_7_gram45_checked

def box27970_7_gram68 : Tree 12 := .split 0 0x0 3 11 (-90745389818229) box27970_7_gram69 box27970_7_gram84
private theorem box27970_7_gram68_checked : box27970_7_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram68_run box27970_7_gram68_left_eq box27970_7_gram68_right_eq box27970_7_gram69_checked box27970_7_gram84_checked

def box27970_7_gram52 : Tree 12 := .split 0 0x0 1 11 (67167443027604) box27970_7_gram53 box27970_7_gram68
private theorem box27970_7_gram52_checked : box27970_7_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram52_run box27970_7_gram52_left_eq box27970_7_gram52_right_eq box27970_7_gram53_checked box27970_7_gram68_checked

def box27970_7_gram51 : Tree 12 := .split 0 0x0 3 11 (-67545793703079) box27970_7_gram52 box27970_7_gram91
private theorem box27970_7_gram51_checked : box27970_7_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram51_run box27970_7_gram51_left_eq box27970_7_gram51_right_eq box27970_7_gram52_checked box27970_7_gram91_checked

def box27970_7_gram50 : Tree 12 := .split 1 0xb093 1 11 (113188284582429) box27970_7_gram51 box27970_7_gram96
private theorem box27970_7_gram50_checked : box27970_7_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram50_run box27970_7_gram50_left_eq box27970_7_gram50_right_eq box27970_7_gram51_checked box27970_7_gram96_checked

def box27970_7_gram0 : Tree 12 := .split 12 0x32102130321021303210213032102130a093b286a3958271 3 11 (-113944985933378) box27970_7_gram1 box27970_7_gram50
private theorem box27970_7_gram0_checked : box27970_7_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_start = true :=
  Tree.checkToFrom_split_eq box27970_7_gram0_run box27970_7_gram0_left_eq box27970_7_gram0_right_eq box27970_7_gram1_checked box27970_7_gram50_checked

def box27970_7 : CoherenceTree 12 := .box box27970_7_gram0

theorem box27970_7_checked : box27970_7.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27970_7_gram0)
    box27970_7_start_eq box27970_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
