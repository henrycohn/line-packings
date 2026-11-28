module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.box11986_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.box11986_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.box11986_12_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.box11986_12_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.box11986_12_gram52

/-! # Gram checks for row 11986 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_12_gram23 : Tree 12 := .split 0 0x0 0 10 (100902060364897) box11986_12_gram24 box11986_12_gram33
private theorem box11986_12_gram23_checked : box11986_12_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram23_run box11986_12_gram23_left_eq box11986_12_gram23_right_eq box11986_12_gram24_checked box11986_12_gram33_checked

def box11986_12_gram22 : Tree 12 := .split 2 0x81707053 0 10 (136798223552811) box11986_12_gram23 box11986_12_gram52
private theorem box11986_12_gram22_checked : box11986_12_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram22_run box11986_12_gram22_left_eq box11986_12_gram22_right_eq box11986_12_gram23_checked box11986_12_gram52_checked

def box11986_12_gram10 : Tree 12 := .split 0 0x0 0 5 (103043178308471) box11986_12_gram11 box11986_12_gram22
private theorem box11986_12_gram10_checked : box11986_12_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram10_run box11986_12_gram10_left_eq box11986_12_gram10_right_eq box11986_12_gram11_checked box11986_12_gram22_checked

def box11986_12_gram0 : Tree 12 := .split 9 0x21303270b5a85187a385a08551737053b072 0 10 (65005897176983) box11986_12_gram1 box11986_12_gram10
private theorem box11986_12_gram0_checked : box11986_12_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_start = true :=
  Tree.checkToFrom_split_eq box11986_12_gram0_run box11986_12_gram0_left_eq box11986_12_gram0_right_eq box11986_12_gram1_checked box11986_12_gram10_checked

def box11986_12 : CoherenceTree 12 := .box box11986_12_gram0

theorem box11986_12_checked : box11986_12.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11986_12_gram0)
    box11986_12_start_eq box11986_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
