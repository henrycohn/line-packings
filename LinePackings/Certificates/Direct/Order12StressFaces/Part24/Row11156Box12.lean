module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.box11156_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.box11156_12_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.box11156_12_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.box11156_12_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.box11156_12_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.box11156_12_gram62

/-! # Gram checks for row 11156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11156_12_gram21 : Tree 12 := .split 0 0x0 3 6 (91194379029624) box11156_12_gram22 box11156_12_gram37
private theorem box11156_12_gram21_checked : box11156_12_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram21_run box11156_12_gram21_left_eq box11156_12_gram21_right_eq box11156_12_gram22_checked box11156_12_gram37_checked

def box11156_12_gram20 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11156_12_gram21 box11156_12_gram56
private theorem box11156_12_gram20_checked : box11156_12_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram20_run box11156_12_gram20_left_eq box11156_12_gram20_right_eq box11156_12_gram21_checked box11156_12_gram56_checked

def box11156_12_gram2 : Tree 12 := .split 1 0x3210 3 6 (69658973181235) box11156_12_gram3 box11156_12_gram20
private theorem box11156_12_gram2_checked : box11156_12_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram2_run box11156_12_gram2_left_eq box11156_12_gram2_right_eq box11156_12_gram3_checked box11156_12_gram20_checked

def box11156_12_gram1 : Tree 12 := .split 0 0x0 3 4 (104622441789191) box11156_12_gram2 box11156_12_gram61
private theorem box11156_12_gram1_checked : box11156_12_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram1_run box11156_12_gram1_left_eq box11156_12_gram1_right_eq box11156_12_gram2_checked box11156_12_gram61_checked

def box11156_12_gram0 : Tree 12 := .split 4 0x84a9a142a0427261 3 6 (112729784878013) box11156_12_gram1 box11156_12_gram62
private theorem box11156_12_gram0_checked : box11156_12_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_start = true :=
  Tree.checkToFrom_split_eq box11156_12_gram0_run box11156_12_gram0_left_eq box11156_12_gram0_right_eq box11156_12_gram1_checked box11156_12_gram62_checked

def box11156_12 : CoherenceTree 12 := .box box11156_12_gram0

theorem box11156_12_checked : box11156_12.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11156_12_gram0)
    box11156_12_start_eq box11156_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
