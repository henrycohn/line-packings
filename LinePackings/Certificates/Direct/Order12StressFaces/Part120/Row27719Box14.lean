module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.box27719_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.box27719_14_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.box27719_14_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.box27719_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.box27719_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.box27719_14_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.box27719_14_gram112

/-! # Gram checks for row 27719 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_14_gram33 : Tree 12 := .split 1 0x6120 1 6 (77357216077247) box27719_14_gram34 box27719_14_gram45
private theorem box27719_14_gram33_checked : box27719_14_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram33_run box27719_14_gram33_left_eq box27719_14_gram33_right_eq box27719_14_gram34_checked box27719_14_gram45_checked

def box27719_14_gram9 : Tree 12 := .split 1 0xa186 0 6 (164191656871557) box27719_14_gram10 box27719_14_gram33
private theorem box27719_14_gram9_checked : box27719_14_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram9_run box27719_14_gram9_left_eq box27719_14_gram9_right_eq box27719_14_gram10_checked box27719_14_gram33_checked

def box27719_14_gram88 : Tree 12 := .split 0 0x0 1 6 (165176446014548) box27719_14_gram89 box27719_14_gram112
private theorem box27719_14_gram88_checked : box27719_14_gram88.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram88_run box27719_14_gram88_left_eq box27719_14_gram88_right_eq box27719_14_gram89_checked box27719_14_gram112_checked

def box27719_14_gram74 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box27719_14_gram75 box27719_14_gram88
private theorem box27719_14_gram74_checked : box27719_14_gram74.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram74_run box27719_14_gram74_left_eq box27719_14_gram74_right_eq box27719_14_gram75_checked box27719_14_gram88_checked

def box27719_14_gram8 : Tree 12 := .split 0 0x0 1 6 (121023470286590) box27719_14_gram9 box27719_14_gram74
private theorem box27719_14_gram8_checked : box27719_14_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram8_run box27719_14_gram8_left_eq box27719_14_gram8_right_eq box27719_14_gram9_checked box27719_14_gram74_checked

def box27719_14_gram0 : Tree 12 := .split 4 0x63a5a95398b1b041 0 6 (119053892000608) box27719_14_gram1 box27719_14_gram8
private theorem box27719_14_gram0_checked : box27719_14_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_start = true :=
  Tree.checkToFrom_split_eq box27719_14_gram0_run box27719_14_gram0_left_eq box27719_14_gram0_right_eq box27719_14_gram1_checked box27719_14_gram8_checked

def box27719_14 : CoherenceTree 12 := .box box27719_14_gram0

theorem box27719_14_checked : box27719_14.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27719_14_gram0)
    box27719_14_start_eq box27719_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
