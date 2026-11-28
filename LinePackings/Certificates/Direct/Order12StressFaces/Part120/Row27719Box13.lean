module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.box27719_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.box27719_13_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.box27719_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.box27719_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.box27719_13_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.box27719_13_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.box27719_13_gram100

/-! # Gram checks for row 27719 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_13_gram33 : Tree 12 := .split 1 0x6120 1 6 (76568464350219) box27719_13_gram34 box27719_13_gram45
private theorem box27719_13_gram33_checked : box27719_13_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram33_run box27719_13_gram33_left_eq box27719_13_gram33_right_eq box27719_13_gram34_checked box27719_13_gram45_checked

def box27719_13_gram9 : Tree 12 := .split 1 0xa186 0 6 (163640562402261) box27719_13_gram10 box27719_13_gram33
private theorem box27719_13_gram9_checked : box27719_13_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram9_run box27719_13_gram9_left_eq box27719_13_gram9_right_eq box27719_13_gram10_checked box27719_13_gram33_checked

def box27719_13_gram80 : Tree 12 := .split 0 0x0 1 6 (164640929912196) box27719_13_gram81 box27719_13_gram100
private theorem box27719_13_gram80_checked : box27719_13_gram80.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram80_run box27719_13_gram80_left_eq box27719_13_gram80_right_eq box27719_13_gram81_checked box27719_13_gram100_checked

def box27719_13_gram66 : Tree 12 := .split 0 0x0 0 6 (163640562402261) box27719_13_gram67 box27719_13_gram80
private theorem box27719_13_gram66_checked : box27719_13_gram66.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram66_run box27719_13_gram66_left_eq box27719_13_gram66_right_eq box27719_13_gram67_checked box27719_13_gram80_checked

def box27719_13_gram8 : Tree 12 := .split 0 0x0 1 6 (120321873988820) box27719_13_gram9 box27719_13_gram66
private theorem box27719_13_gram8_checked : box27719_13_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram8_run box27719_13_gram8_left_eq box27719_13_gram8_right_eq box27719_13_gram9_checked box27719_13_gram66_checked

def box27719_13_gram0 : Tree 12 := .split 3 0x63a5a953b041 0 6 (118321138968950) box27719_13_gram1 box27719_13_gram8
private theorem box27719_13_gram0_checked : box27719_13_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_start = true :=
  Tree.checkToFrom_split_eq box27719_13_gram0_run box27719_13_gram0_left_eq box27719_13_gram0_right_eq box27719_13_gram1_checked box27719_13_gram8_checked

def box27719_13 : CoherenceTree 12 := .box box27719_13_gram0

theorem box27719_13_checked : box27719_13.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27719_13_gram0)
    box27719_13_start_eq box27719_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
