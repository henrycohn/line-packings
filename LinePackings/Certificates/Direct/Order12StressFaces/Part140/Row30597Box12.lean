module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.box30597_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.box30597_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.box30597_12_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.box30597_12_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.box30597_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.box30597_12_gram66

/-! # Gram checks for row 30597 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_12_gram3 : Tree 12 := .split 1 0x3210 1 10 (108832914196289) box30597_12_gram4 box30597_12_gram15
private theorem box30597_12_gram3_checked : box30597_12_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram3_run box30597_12_gram3_left_eq box30597_12_gram3_right_eq box30597_12_gram4_checked box30597_12_gram15_checked

def box30597_12_gram1 : Tree 12 := .split 3 0xb1a571a521a5 1 2 (116258088482641) box30597_12_gram2 box30597_12_gram3
private theorem box30597_12_gram1_checked : box30597_12_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram1_run box30597_12_gram1_left_eq box30597_12_gram1_right_eq box30597_12_gram2_checked box30597_12_gram3_checked

def box30597_12_gram46 : Tree 12 := .split 1 0x3210 1 10 (175338004684523) box30597_12_gram47 box30597_12_gram66
private theorem box30597_12_gram46_checked : box30597_12_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram46_run box30597_12_gram46_left_eq box30597_12_gram46_right_eq box30597_12_gram47_checked box30597_12_gram66_checked

def box30597_12_gram38 : Tree 12 := .split 1 0x81a5 1 2 (112531539799783) box30597_12_gram39 box30597_12_gram46
private theorem box30597_12_gram38_checked : box30597_12_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram38_run box30597_12_gram38_left_eq box30597_12_gram38_right_eq box30597_12_gram39_checked box30597_12_gram46_checked

def box30597_12_gram0 : Tree 12 := .split 6 0xa675a1752175a7b2b7a2b062 1 10 (142085459440406) box30597_12_gram1 box30597_12_gram38
private theorem box30597_12_gram0_checked : box30597_12_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_start = true :=
  Tree.checkToFrom_split_eq box30597_12_gram0_run box30597_12_gram0_left_eq box30597_12_gram0_right_eq box30597_12_gram1_checked box30597_12_gram38_checked

def box30597_12 : CoherenceTree 12 := .box box30597_12_gram0

theorem box30597_12_checked : box30597_12.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30597_12_gram0)
    box30597_12_start_eq box30597_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
