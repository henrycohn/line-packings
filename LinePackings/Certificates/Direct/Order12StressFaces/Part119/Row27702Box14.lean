module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.box27702_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.box27702_14_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.box27702_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.box27702_14_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.box27702_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.box27702_14_gram110

/-! # Gram checks for row 27702 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_14_gram56 : Tree 12 := .split 2 0x43b1b041 3 11 (-110618550653804) box27702_14_gram57 box27702_14_gram66
private theorem box27702_14_gram56_checked : box27702_14_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram56_run box27702_14_gram56_left_eq box27702_14_gram56_right_eq box27702_14_gram57_checked box27702_14_gram66_checked

def box27702_14_gram34 : Tree 12 := .split 2 0xa3b8ba53 1 11 (67903773022049) box27702_14_gram35 box27702_14_gram56
private theorem box27702_14_gram34_checked : box27702_14_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram34_run box27702_14_gram34_left_eq box27702_14_gram34_right_eq box27702_14_gram35_checked box27702_14_gram56_checked

def box27702_14_gram33 : Tree 12 := .split 0 0x0 3 11 (-90876376436063) box27702_14_gram34 box27702_14_gram85
private theorem box27702_14_gram33_checked : box27702_14_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram33_run box27702_14_gram33_left_eq box27702_14_gram33_right_eq box27702_14_gram34_checked box27702_14_gram85_checked

def box27702_14_gram32 : Tree 12 := .split 0 0x0 1 11 (107029183785389) box27702_14_gram33 box27702_14_gram110
private theorem box27702_14_gram32_checked : box27702_14_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram32_run box27702_14_gram32_left_eq box27702_14_gram32_right_eq box27702_14_gram33_checked box27702_14_gram110_checked

def box27702_14_gram0 : Tree 12 := .split 8 0xb29692b6b29661b892b6b296a953b041 3 11 (-130360724871544) box27702_14_gram1 box27702_14_gram32
private theorem box27702_14_gram0_checked : box27702_14_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_start = true :=
  Tree.checkToFrom_split_eq box27702_14_gram0_run box27702_14_gram0_left_eq box27702_14_gram0_right_eq box27702_14_gram1_checked box27702_14_gram32_checked

def box27702_14 : CoherenceTree 12 := .box box27702_14_gram0

theorem box27702_14_checked : box27702_14.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27702_14_gram0)
    box27702_14_start_eq box27702_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
