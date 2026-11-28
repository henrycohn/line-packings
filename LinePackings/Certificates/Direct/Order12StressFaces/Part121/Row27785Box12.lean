module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.box27785_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.box27785_12_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.box27785_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.box27785_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.box27785_12_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.box27785_12_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.box27785_12_gram66

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_12_gram40 : Tree 12 := .split 1 0xa784 3 4 (106470064197159) box27785_12_gram41 box27785_12_gram50
private theorem box27785_12_gram40_checked : box27785_12_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram40_run box27785_12_gram40_left_eq box27785_12_gram40_right_eq box27785_12_gram41_checked box27785_12_gram50_checked

def box27785_12_gram24 : Tree 12 := .split 2 0xb3844031 4 8 (-88342755530994) box27785_12_gram25 box27785_12_gram40
private theorem box27785_12_gram24_checked : box27785_12_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram24_run box27785_12_gram24_left_eq box27785_12_gram24_right_eq box27785_12_gram25_checked box27785_12_gram40_checked

def box27785_12_gram12 : Tree 12 := .split 0 0x0 3 4 (87594115504502) box27785_12_gram13 box27785_12_gram24
private theorem box27785_12_gram12_checked : box27785_12_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram12_run box27785_12_gram12_left_eq box27785_12_gram12_right_eq box27785_12_gram13_checked box27785_12_gram24_checked

def box27785_12_gram11 : Tree 12 := .split 0 0x0 4 8 (-67757890848815) box27785_12_gram12 box27785_12_gram65
private theorem box27785_12_gram11_checked : box27785_12_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram11_run box27785_12_gram11_left_eq box27785_12_gram11_right_eq box27785_12_gram12_checked box27785_12_gram65_checked

def box27785_12_gram10 : Tree 12 := .split 0 0x0 3 4 (125346012889817) box27785_12_gram11 box27785_12_gram66
private theorem box27785_12_gram10_checked : box27785_12_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram10_run box27785_12_gram10_left_eq box27785_12_gram10_right_eq box27785_12_gram11_checked box27785_12_gram66_checked

def box27785_12_gram0 : Tree 12 := .split 8 0x213076b23210b27676b2843082714390 4 8 (-108927620213172) box27785_12_gram1 box27785_12_gram10
private theorem box27785_12_gram0_checked : box27785_12_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_start = true :=
  Tree.checkToFrom_split_eq box27785_12_gram0_run box27785_12_gram0_left_eq box27785_12_gram0_right_eq box27785_12_gram1_checked box27785_12_gram10_checked

def box27785_12 : CoherenceTree 12 := .box box27785_12_gram0

theorem box27785_12_checked : box27785_12.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27785_12_gram0)
    box27785_12_start_eq box27785_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
