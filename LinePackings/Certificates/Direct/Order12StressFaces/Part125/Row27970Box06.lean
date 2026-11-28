module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.box27970_6_gram80

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_6_gram10 : Tree 12 := .split 0 0x0 1 11 (50807183485078) box27970_6_gram11 box27970_6_gram24
private theorem box27970_6_gram10_checked : box27970_6_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram10_run box27970_6_gram10_left_eq box27970_6_gram10_right_eq box27970_6_gram11_checked box27970_6_gram24_checked

def box27970_6_gram2 : Tree 12 := .split 0 0x0 3 11 (-159796477886777) box27970_6_gram3 box27970_6_gram10
private theorem box27970_6_gram2_checked : box27970_6_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram2_run box27970_6_gram2_left_eq box27970_6_gram2_right_eq box27970_6_gram3_checked box27970_6_gram10_checked

def box27970_6_gram1 : Tree 12 := .split 0 0x0 1 11 (81550258884179) box27970_6_gram2 box27970_6_gram39
private theorem box27970_6_gram1_checked : box27970_6_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram1_run box27970_6_gram1_left_eq box27970_6_gram1_right_eq box27970_6_gram2_checked box27970_6_gram39_checked

def box27970_6_gram46 : Tree 12 := .split 0 0x0 1 11 (66565018421401) box27970_6_gram47 box27970_6_gram58
private theorem box27970_6_gram46_checked : box27970_6_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram46_run box27970_6_gram46_left_eq box27970_6_gram46_right_eq box27970_6_gram47_checked box27970_6_gram58_checked

def box27970_6_gram45 : Tree 12 := .split 0 0x0 3 11 (-66641564686245) box27970_6_gram46 box27970_6_gram75
private theorem box27970_6_gram45_checked : box27970_6_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram45_run box27970_6_gram45_left_eq box27970_6_gram45_right_eq box27970_6_gram46_checked box27970_6_gram75_checked

def box27970_6_gram44 : Tree 12 := .split 1 0xb093 1 11 (113065928756824) box27970_6_gram45 box27970_6_gram80
private theorem box27970_6_gram44_checked : box27970_6_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram44_run box27970_6_gram44_left_eq box27970_6_gram44_right_eq box27970_6_gram45_checked box27970_6_gram80_checked

def box27970_6_gram0 : Tree 12 := .split 10 0x32102130321021303210a0932130321096a5a395 3 11 (-113219021286511) box27970_6_gram1 box27970_6_gram44
private theorem box27970_6_gram0_checked : box27970_6_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_start = true :=
  Tree.checkToFrom_split_eq box27970_6_gram0_run box27970_6_gram0_left_eq box27970_6_gram0_right_eq box27970_6_gram1_checked box27970_6_gram44_checked

def box27970_6 : CoherenceTree 12 := .box box27970_6_gram0

theorem box27970_6_checked : box27970_6.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27970_6_gram0)
    box27970_6_start_eq box27970_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
