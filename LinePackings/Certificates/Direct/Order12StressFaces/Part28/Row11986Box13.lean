module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.box11986_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.box11986_13_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.box11986_13_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.box11986_13_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.box11986_13_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.box11986_13_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.box11986_13_gram58

/-! # Gram checks for row 11986 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_13_gram38 : Tree 12 := .split 0 0x0 0 10 (119725126050939) box11986_13_gram39 box11986_13_gram46
private theorem box11986_13_gram38_checked : box11986_13_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box11986_13_gram38_run box11986_13_gram38_left_eq box11986_13_gram38_right_eq box11986_13_gram39_checked box11986_13_gram46_checked

def box11986_13_gram37 : Tree 12 := .split 2 0xa130a310 0 5 (134900270631387) box11986_13_gram38 box11986_13_gram57
private theorem box11986_13_gram37_checked : box11986_13_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box11986_13_gram37_run box11986_13_gram37_left_eq box11986_13_gram37_right_eq box11986_13_gram38_checked box11986_13_gram57_checked

def box11986_13_gram27 : Tree 12 := .split 0 0x0 0 10 (101878154094013) box11986_13_gram28 box11986_13_gram37
private theorem box11986_13_gram27_checked : box11986_13_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box11986_13_gram27_run box11986_13_gram27_left_eq box11986_13_gram27_right_eq box11986_13_gram28_checked box11986_13_gram37_checked

def box11986_13_gram26 : Tree 12 := .split 2 0x81707053 0 10 (137572098007866) box11986_13_gram27 box11986_13_gram58
private theorem box11986_13_gram26_checked : box11986_13_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box11986_13_gram26_run box11986_13_gram26_left_eq box11986_13_gram26_right_eq box11986_13_gram27_checked box11986_13_gram58_checked

def box11986_13_gram12 : Tree 12 := .split 0 0x0 0 5 (102846037786103) box11986_13_gram13 box11986_13_gram26
private theorem box11986_13_gram12_checked : box11986_13_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_13_gram12_run box11986_13_gram12_left_eq box11986_13_gram12_right_eq box11986_13_gram13_checked box11986_13_gram26_checked

def box11986_13_gram0 : Tree 12 := .split 9 0x213032705187a385a08551737053b0724031 0 10 (66184210180160) box11986_13_gram1 box11986_13_gram12
private theorem box11986_13_gram0_checked : box11986_13_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_start = true :=
  Tree.checkToFrom_split_eq box11986_13_gram0_run box11986_13_gram0_left_eq box11986_13_gram0_right_eq box11986_13_gram1_checked box11986_13_gram12_checked

def box11986_13 : CoherenceTree 12 := .box box11986_13_gram0

theorem box11986_13_checked : box11986_13.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11986_13_gram0)
    box11986_13_start_eq box11986_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
