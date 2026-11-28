module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.box27141_13_gram84

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_13_gram33 : Tree 12 := .split 0 0x0 4 6 (-68066153126450) box27141_13_gram34 box27141_13_gram43
private theorem box27141_13_gram33_checked : box27141_13_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram33_run box27141_13_gram33_left_eq box27141_13_gram33_right_eq box27141_13_gram34_checked box27141_13_gram43_checked

def box27141_13_gram32 : Tree 12 := .split 6 0xa04174a693a463a4a964a164 1 6 (142481401950508) box27141_13_gram33 box27141_13_gram56
private theorem box27141_13_gram32_checked : box27141_13_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram32_run box27141_13_gram32_left_eq box27141_13_gram32_right_eq box27141_13_gram33_checked box27141_13_gram56_checked

def box27141_13_gram57 : Tree 12 := .split 0 0x0 1 6 (142481401950508) box27141_13_gram58 box27141_13_gram67
private theorem box27141_13_gram57_checked : box27141_13_gram57.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram57_run box27141_13_gram57_left_eq box27141_13_gram57_right_eq box27141_13_gram58_checked box27141_13_gram67_checked

def box27141_13_gram31 : Tree 12 := .split 3 0x86b998b1b165 4 6 (-54604866118409) box27141_13_gram32 box27141_13_gram57
private theorem box27141_13_gram31_checked : box27141_13_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram31_run box27141_13_gram31_left_eq box27141_13_gram31_right_eq box27141_13_gram32_checked box27141_13_gram57_checked

def box27141_13_gram30 : Tree 12 := .split 0 0x0 1 6 (164640929912196) box27141_13_gram31 box27141_13_gram84
private theorem box27141_13_gram30_checked : box27141_13_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram30_run box27141_13_gram30_left_eq box27141_13_gram30_right_eq box27141_13_gram31_checked box27141_13_gram84_checked

def box27141_13_gram28 : Tree 12 := .split 1 0xb691 4 6 (-81527440134490) box27141_13_gram29 box27141_13_gram30
private theorem box27141_13_gram28_checked : box27141_13_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram28_run box27141_13_gram28_left_eq box27141_13_gram28_right_eq box27141_13_gram29_checked box27141_13_gram30_checked

def box27141_13_gram0 : Tree 12 := .split 9 0x76a22130321042a663a4a04398b1b0419041 1 6 (120321873988820) box27141_13_gram1 box27141_13_gram28
private theorem box27141_13_gram0_checked : box27141_13_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_start = true :=
  Tree.checkToFrom_split_eq box27141_13_gram0_run box27141_13_gram0_left_eq box27141_13_gram0_right_eq box27141_13_gram1_checked box27141_13_gram28_checked

def box27141_13 : CoherenceTree 12 := .box box27141_13_gram0

theorem box27141_13_checked : box27141_13.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27141_13_gram0)
    box27141_13_start_eq box27141_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
