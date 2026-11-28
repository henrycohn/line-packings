module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.box27136_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.box27136_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.box27136_6_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.box27136_6_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.box27136_6_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.box27136_6_gram54

/-! # Gram checks for row 27136 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_6_gram29 : Tree 12 := .split 0 0x0 4 7 (-43093700770098) box27136_6_gram30 box27136_6_gram45
private theorem box27136_6_gram29_checked : box27136_6_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram29_run box27136_6_gram29_left_eq box27136_6_gram29_right_eq box27136_6_gram30_checked box27136_6_gram45_checked

def box27136_6_gram28 : Tree 12 := .split 0 0x0 3 7 (160910657686000) box27136_6_gram29 box27136_6_gram54
private theorem box27136_6_gram28_checked : box27136_6_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram28_run box27136_6_gram28_left_eq box27136_6_gram28_right_eq box27136_6_gram29_checked box27136_6_gram54_checked

def box27136_6_gram18 : Tree 12 := .split 1 0x7043 4 7 (-66123293454217) box27136_6_gram19 box27136_6_gram28
private theorem box27136_6_gram18_checked : box27136_6_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram18_run box27136_6_gram18_left_eq box27136_6_gram18_right_eq box27136_6_gram19_checked box27136_6_gram28_checked

def box27136_6_gram2 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (115447380884958) box27136_6_gram3 box27136_6_gram18
private theorem box27136_6_gram2_checked : box27136_6_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram2_run box27136_6_gram2_left_eq box27136_6_gram2_right_eq box27136_6_gram3_checked box27136_6_gram18_checked

def box27136_6_gram0 : Tree 12 := .split 11 0x32109276769221303210927654a3ba53a04376929041 4 7 (-112182478822456) box27136_6_gram1 box27136_6_gram2
private theorem box27136_6_gram0_checked : box27136_6_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_start = true :=
  Tree.checkToFrom_split_eq box27136_6_gram0_run box27136_6_gram0_left_eq box27136_6_gram0_right_eq box27136_6_gram1_checked box27136_6_gram2_checked

def box27136_6 : CoherenceTree 12 := .box box27136_6_gram0

theorem box27136_6_checked : box27136_6.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27136_6_gram0)
    box27136_6_start_eq box27136_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
