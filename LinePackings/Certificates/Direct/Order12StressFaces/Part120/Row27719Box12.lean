module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.box27719_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.box27719_12_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.box27719_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.box27719_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.box27719_12_gram68

/-! # Gram checks for row 27719 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_12_gram9 : Tree 12 := .split 1 0xa165 0 6 (163089952817594) box27719_12_gram10 box27719_12_gram27
private theorem box27719_12_gram9_checked : box27719_12_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram9_run box27719_12_gram9_left_eq box27719_12_gram9_right_eq box27719_12_gram10_checked box27719_12_gram27_checked

def box27719_12_gram54 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box27719_12_gram55 box27719_12_gram68
private theorem box27719_12_gram54_checked : box27719_12_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram54_run box27719_12_gram54_left_eq box27719_12_gram54_right_eq box27719_12_gram55_checked box27719_12_gram68_checked

def box27719_12_gram8 : Tree 12 := .split 0 0x0 1 6 (119621583717204) box27719_12_gram9 box27719_12_gram54
private theorem box27719_12_gram8_checked : box27719_12_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram8_run box27719_12_gram8_left_eq box27719_12_gram8_right_eq box27719_12_gram9_checked box27719_12_gram54_checked

def box27719_12_gram0 : Tree 12 := .split 3 0x63a5a953b041 0 6 (117589355706549) box27719_12_gram1 box27719_12_gram8
private theorem box27719_12_gram0_checked : box27719_12_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_start = true :=
  Tree.checkToFrom_split_eq box27719_12_gram0_run box27719_12_gram0_left_eq box27719_12_gram0_right_eq box27719_12_gram1_checked box27719_12_gram8_checked

def box27719_12 : CoherenceTree 12 := .box box27719_12_gram0

theorem box27719_12_checked : box27719_12.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27719_12_gram0)
    box27719_12_start_eq box27719_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
