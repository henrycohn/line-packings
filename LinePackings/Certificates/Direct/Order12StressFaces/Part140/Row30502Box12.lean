module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.box30502_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.box30502_12_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.box30502_12_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.box30502_12_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.box30502_12_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.box30502_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.box30502_12_gram48

/-! # Gram checks for row 30502 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_12_gram19 : Tree 12 := .split 5 0x91757120216060522150 2 3 (91936278800453) box30502_12_gram20 box30502_12_gram31
private theorem box30502_12_gram19_checked : box30502_12_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram19_run box30502_12_gram19_left_eq box30502_12_gram19_right_eq box30502_12_gram20_checked box30502_12_gram31_checked

def box30502_12_gram9 : Tree 12 := .split 1 0x7032 0 5 (170255231025964) box30502_12_gram10 box30502_12_gram19
private theorem box30502_12_gram9_checked : box30502_12_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram9_run box30502_12_gram9_left_eq box30502_12_gram9_right_eq box30502_12_gram10_checked box30502_12_gram19_checked

def box30502_12_gram7 : Tree 12 := .split 0 0x0 2 3 (70153573028455) box30502_12_gram8 box30502_12_gram9
private theorem box30502_12_gram7_checked : box30502_12_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram7_run box30502_12_gram7_left_eq box30502_12_gram7_right_eq box30502_12_gram8_checked box30502_12_gram9_checked

def box30502_12_gram1 : Tree 12 := .split 0 0x0 0 5 (131919912123289) box30502_12_gram2 box30502_12_gram7
private theorem box30502_12_gram1_checked : box30502_12_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram1_run box30502_12_gram1_left_eq box30502_12_gram1_right_eq box30502_12_gram2_checked box30502_12_gram7_checked

def box30502_12_gram46 : Tree 12 := .split 2 0xb9869832 0 5 (131919912123289) box30502_12_gram47 box30502_12_gram48
private theorem box30502_12_gram46_checked : box30502_12_gram46.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram46_run box30502_12_gram46_left_eq box30502_12_gram46_right_eq box30502_12_gram47_checked box30502_12_gram48_checked

def box30502_12_gram0 : Tree 12 := .split 3 0x74957692b682 2 3 (113718984572452) box30502_12_gram1 box30502_12_gram46
private theorem box30502_12_gram0_checked : box30502_12_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_start = true :=
  Tree.checkToFrom_split_eq box30502_12_gram0_run box30502_12_gram0_left_eq box30502_12_gram0_right_eq box30502_12_gram1_checked box30502_12_gram46_checked

def box30502_12 : CoherenceTree 12 := .box box30502_12_gram0

theorem box30502_12_checked : box30502_12.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30502_12_gram0)
    box30502_12_start_eq box30502_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
