module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.box27141_14_gram96

/-! # Gram checks for row 27141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_14_gram1 : Tree 12 := .split 0 0x0 4 6 (-81934432674120) box27141_14_gram2 box27141_14_gram13
private theorem box27141_14_gram1_checked : box27141_14_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram1_run box27141_14_gram1_left_eq box27141_14_gram1_right_eq box27141_14_gram2_checked box27141_14_gram13_checked

def box27141_14_gram35 : Tree 12 := .split 0 0x0 4 6 (-68645415070268) box27141_14_gram36 box27141_14_gram45
private theorem box27141_14_gram35_checked : box27141_14_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram35_run box27141_14_gram35_left_eq box27141_14_gram35_right_eq box27141_14_gram36_checked box27141_14_gram45_checked

def box27141_14_gram34 : Tree 12 := .split 9 0x76a2a2636394a04174a693a463a4a964a164 1 6 (143099958150569) box27141_14_gram35 box27141_14_gram62
private theorem box27141_14_gram34_checked : box27141_14_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram34_run box27141_14_gram34_left_eq box27141_14_gram34_right_eq box27141_14_gram35_checked box27141_14_gram62_checked

def box27141_14_gram63 : Tree 12 := .split 0 0x0 1 6 (143099958150569) box27141_14_gram64 box27141_14_gram77
private theorem box27141_14_gram63_checked : box27141_14_gram63.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram63_run box27141_14_gram63_left_eq box27141_14_gram63_right_eq box27141_14_gram64_checked box27141_14_gram77_checked

def box27141_14_gram33 : Tree 12 := .split 3 0x86b998b1b165 4 6 (-55356397466415) box27141_14_gram34 box27141_14_gram63
private theorem box27141_14_gram33_checked : box27141_14_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram33_run box27141_14_gram33_left_eq box27141_14_gram33_right_eq box27141_14_gram34_checked box27141_14_gram63_checked

def box27141_14_gram32 : Tree 12 := .split 0 0x0 1 6 (165176446014548) box27141_14_gram33 box27141_14_gram96
private theorem box27141_14_gram32_checked : box27141_14_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram32_run box27141_14_gram32_left_eq box27141_14_gram32_right_eq box27141_14_gram33_checked box27141_14_gram96_checked

def box27141_14_gram30 : Tree 12 := .split 1 0xb691 4 6 (-81934432674120) box27141_14_gram31 box27141_14_gram32
private theorem box27141_14_gram30_checked : box27141_14_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram30_run box27141_14_gram30_left_eq box27141_14_gram30_right_eq box27141_14_gram31_checked box27141_14_gram32_checked

def box27141_14_gram0 : Tree 12 := .split 13 0x321076a22130321074a642a663a4a04398b1b041904121303210 1 6 (121023470286590) box27141_14_gram1 box27141_14_gram30
private theorem box27141_14_gram0_checked : box27141_14_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_start = true :=
  Tree.checkToFrom_split_eq box27141_14_gram0_run box27141_14_gram0_left_eq box27141_14_gram0_right_eq box27141_14_gram1_checked box27141_14_gram30_checked

def box27141_14 : CoherenceTree 12 := .box box27141_14_gram0

theorem box27141_14_checked : box27141_14.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27141_14_gram0)
    box27141_14_start_eq box27141_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
