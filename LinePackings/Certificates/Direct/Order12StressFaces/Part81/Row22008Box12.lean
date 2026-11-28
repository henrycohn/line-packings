module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.box22008_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.box22008_12_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.box22008_12_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.box22008_12_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.box22008_12_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.box22008_12_gram72

/-! # Gram checks for row 22008 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22008_12_gram44 : Tree 12 := .split 1 0xa3b8 1 11 (91736455261764) box22008_12_gram45 box22008_12_gram68
private theorem box22008_12_gram44_checked : box22008_12_gram44.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram44_run box22008_12_gram44_left_eq box22008_12_gram44_right_eq box22008_12_gram45_checked box22008_12_gram68_checked

def box22008_12_gram43 : Tree 12 := .split 2 0x71b871b5 3 11 (-99721014603215) box22008_12_gram44 box22008_12_gram71
private theorem box22008_12_gram43_checked : box22008_12_gram43.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram43_run box22008_12_gram43_left_eq box22008_12_gram43_right_eq box22008_12_gram44_checked box22008_12_gram71_checked

def box22008_12_gram27 : Tree 12 := .split 4 0x7120b39773b973b8 1 11 (70750424260746) box22008_12_gram28 box22008_12_gram43
private theorem box22008_12_gram27_checked : box22008_12_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram27_run box22008_12_gram27_left_eq box22008_12_gram27_right_eq box22008_12_gram28_checked box22008_12_gram43_checked

def box22008_12_gram1 : Tree 12 := .split 3 0x213021533210 3 11 (-133202044065257) box22008_12_gram2 box22008_12_gram27
private theorem box22008_12_gram1_checked : box22008_12_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram1_run box22008_12_gram1_left_eq box22008_12_gram1_right_eq box22008_12_gram2_checked box22008_12_gram27_checked

def box22008_12_gram0 : Tree 12 := .split 13 0x2153805150212130321021532130321073852185658121303210 1 11 (112722486262782) box22008_12_gram1 box22008_12_gram72
private theorem box22008_12_gram0_checked : box22008_12_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_start = true :=
  Tree.checkToFrom_split_eq box22008_12_gram0_run box22008_12_gram0_left_eq box22008_12_gram0_right_eq box22008_12_gram1_checked box22008_12_gram72_checked

def box22008_12 : CoherenceTree 12 := .box box22008_12_gram0

theorem box22008_12_checked : box22008_12.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22008_12_gram0)
    box22008_12_start_eq box22008_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
