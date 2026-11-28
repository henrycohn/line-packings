module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.box11439_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.box11439_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.box11439_12_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.box11439_12_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.box11439_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.box11439_12_gram76

/-! # Gram checks for row 11439 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_12_gram5 : Tree 12 := .split 0 0x0 3 5 (-71108139688007) box11439_12_gram6 box11439_12_gram21
private theorem box11439_12_gram5_checked : box11439_12_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram5_run box11439_12_gram5_left_eq box11439_12_gram5_right_eq box11439_12_gram6_checked box11439_12_gram21_checked

def box11439_12_gram4 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box11439_12_gram5 box11439_12_gram32
private theorem box11439_12_gram4_checked : box11439_12_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram4_run box11439_12_gram4_left_eq box11439_12_gram4_right_eq box11439_12_gram5_checked box11439_12_gram32_checked

def box11439_12_gram3 : Tree 12 := .split 0 0x0 0 5 (113718984572452) box11439_12_gram4 box11439_12_gram55
private theorem box11439_12_gram3_checked : box11439_12_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram3_run box11439_12_gram3_left_eq box11439_12_gram3_right_eq box11439_12_gram4_checked box11439_12_gram55_checked

def box11439_12_gram1 : Tree 12 := .split 0 0x0 3 5 (-115628117891555) box11439_12_gram2 box11439_12_gram3
private theorem box11439_12_gram1_checked : box11439_12_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram1_run box11439_12_gram1_left_eq box11439_12_gram1_right_eq box11439_12_gram2_checked box11439_12_gram3_checked

def box11439_12_gram0 : Tree 12 := .split 5 0x21304253637240313270 3 10 (-117589355706549) box11439_12_gram1 box11439_12_gram76
private theorem box11439_12_gram0_checked : box11439_12_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_start = true :=
  Tree.checkToFrom_split_eq box11439_12_gram0_run box11439_12_gram0_left_eq box11439_12_gram0_right_eq box11439_12_gram1_checked box11439_12_gram76_checked

def box11439_12 : CoherenceTree 12 := .box box11439_12_gram0

theorem box11439_12_checked : box11439_12.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11439_12_gram0)
    box11439_12_start_eq box11439_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
