module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.box30485_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.box30485_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.box30485_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.box30485_12_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.box30485_12_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.box30485_12_gram20

/-! # Gram checks for row 30485 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30485_12_gram5 : Tree 12 := .split 5 0xb497b475b7a9b7627654 5 6 (91925870301171) box30485_12_gram6 box30485_12_gram11
private theorem box30485_12_gram5_checked : box30485_12_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_12_gram5_run box30485_12_gram5_left_eq box30485_12_gram5_right_eq box30485_12_gram6_checked box30485_12_gram11_checked

def box30485_12_gram4 : Tree 12 := .split 1 0xb265 4 5 (61820651595397) box30485_12_gram5 box30485_12_gram16
private theorem box30485_12_gram4_checked : box30485_12_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_12_gram4_run box30485_12_gram4_left_eq box30485_12_gram4_right_eq box30485_12_gram5_checked box30485_12_gram16_checked

def box30485_12_gram2 : Tree 12 := .split 0 0x0 5 6 (71501452702703) box30485_12_gram3 box30485_12_gram4
private theorem box30485_12_gram2_checked : box30485_12_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_12_gram2_run box30485_12_gram2_left_eq box30485_12_gram2_right_eq box30485_12_gram3_checked box30485_12_gram4_checked

def box30485_12_gram1 : Tree 12 := .split 3 0x407270655062 4 5 (97053141706336) box30485_12_gram2 box30485_12_gram19
private theorem box30485_12_gram1_checked : box30485_12_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_12_gram1_run box30485_12_gram1_left_eq box30485_12_gram1_right_eq box30485_12_gram2_checked box30485_12_gram19_checked

def box30485_12_gram0 : Tree 12 := .split 3 0xb4a954976082 5 6 (112350287899639) box30485_12_gram1 box30485_12_gram20
private theorem box30485_12_gram0_checked : box30485_12_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_start = true :=
  Tree.checkToFrom_split_eq box30485_12_gram0_run box30485_12_gram0_left_eq box30485_12_gram0_right_eq box30485_12_gram1_checked box30485_12_gram20_checked

def box30485_12 : CoherenceTree 12 := .box box30485_12_gram0

theorem box30485_12_checked : box30485_12.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30485_12_gram0)
    box30485_12_start_eq box30485_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
