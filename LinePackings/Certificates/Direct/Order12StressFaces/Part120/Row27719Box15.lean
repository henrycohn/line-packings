module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.box27719_15_gram140

/-! # Gram checks for row 27719 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_15_gram35 : Tree 12 := .split 1 0x6120 1 6 (78148425213168) box27719_15_gram36 box27719_15_gram49
private theorem box27719_15_gram35_checked : box27719_15_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram35_run box27719_15_gram35_left_eq box27719_15_gram35_right_eq box27719_15_gram36_checked box27719_15_gram49_checked

def box27719_15_gram9 : Tree 12 := .split 1 0xa186 0 6 (164743236225479) box27719_15_gram10 box27719_15_gram35
private theorem box27719_15_gram9_checked : box27719_15_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram9_run box27719_15_gram9_left_eq box27719_15_gram9_right_eq box27719_15_gram10_checked box27719_15_gram35_checked

def box27719_15_gram128 : Tree 12 := .split 0 0x0 0 6 (187221046937459) box27719_15_gram129 box27719_15_gram140
private theorem box27719_15_gram128_checked : box27719_15_gram128.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram128_run box27719_15_gram128_left_eq box27719_15_gram128_right_eq box27719_15_gram129_checked box27719_15_gram140_checked

def box27719_15_gram102 : Tree 12 := .split 0 0x0 1 6 (165712614131302) box27719_15_gram103 box27719_15_gram128
private theorem box27719_15_gram102_checked : box27719_15_gram102.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram102_run box27719_15_gram102_left_eq box27719_15_gram102_right_eq box27719_15_gram103_checked box27719_15_gram128_checked

def box27719_15_gram80 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box27719_15_gram81 box27719_15_gram102
private theorem box27719_15_gram80_checked : box27719_15_gram80.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram80_run box27719_15_gram80_left_eq box27719_15_gram80_right_eq box27719_15_gram81_checked box27719_15_gram102_checked

def box27719_15_gram8 : Tree 12 := .split 0 0x0 1 6 (121726370613165) box27719_15_gram9 box27719_15_gram80
private theorem box27719_15_gram8_checked : box27719_15_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram8_run box27719_15_gram8_left_eq box27719_15_gram8_right_eq box27719_15_gram9_checked box27719_15_gram80_checked

def box27719_15_gram0 : Tree 12 := .split 4 0x63a5a95398b1b041 0 6 (119787614801520) box27719_15_gram1 box27719_15_gram8
private theorem box27719_15_gram0_checked : box27719_15_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_start = true :=
  Tree.checkToFrom_split_eq box27719_15_gram0_run box27719_15_gram0_left_eq box27719_15_gram0_right_eq box27719_15_gram1_checked box27719_15_gram8_checked

def box27719_15 : CoherenceTree 12 := .box box27719_15_gram0

theorem box27719_15_checked : box27719_15.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27719_15_gram0)
    box27719_15_start_eq box27719_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
