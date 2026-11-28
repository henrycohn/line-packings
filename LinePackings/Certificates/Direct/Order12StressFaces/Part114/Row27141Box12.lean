module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.box27141_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.box27141_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.box27141_12_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.box27141_12_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.box27141_12_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.box27141_12_gram78

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_12_gram49 : Tree 12 := .split 0 0x0 1 6 (141863825270063) box27141_12_gram50 box27141_12_gram57
private theorem box27141_12_gram49_checked : box27141_12_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram49_run box27141_12_gram49_left_eq box27141_12_gram49_right_eq box27141_12_gram50_checked box27141_12_gram57_checked

def box27141_12_gram27 : Tree 12 := .split 3 0x86b998b1b165 4 6 (-53852133618772) box27141_12_gram28 box27141_12_gram49
private theorem box27141_12_gram27_checked : box27141_12_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram27_run box27141_12_gram27_left_eq box27141_12_gram27_right_eq box27141_12_gram28_checked box27141_12_gram49_checked

def box27141_12_gram26 : Tree 12 := .split 0 0x0 1 6 (164106066822922) box27141_12_gram27 box27141_12_gram78
private theorem box27141_12_gram26_checked : box27141_12_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram26_run box27141_12_gram26_left_eq box27141_12_gram26_right_eq box27141_12_gram27_checked box27141_12_gram78_checked

def box27141_12_gram24 : Tree 12 := .split 2 0x86b9b691 4 6 (-81116105753086) box27141_12_gram25 box27141_12_gram26
private theorem box27141_12_gram24_checked : box27141_12_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram24_run box27141_12_gram24_left_eq box27141_12_gram24_right_eq box27141_12_gram25_checked box27141_12_gram26_checked

def box27141_12_gram0 : Tree 12 := .split 10 0x321074a642a663a4a04376a298b1b04190412130 1 6 (119621583717204) box27141_12_gram1 box27141_12_gram24
private theorem box27141_12_gram0_checked : box27141_12_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_start = true :=
  Tree.checkToFrom_split_eq box27141_12_gram0_run box27141_12_gram0_left_eq box27141_12_gram0_right_eq box27141_12_gram1_checked box27141_12_gram24_checked

def box27141_12 : CoherenceTree 12 := .box box27141_12_gram0

theorem box27141_12_checked : box27141_12.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27141_12_gram0)
    box27141_12_start_eq box27141_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
