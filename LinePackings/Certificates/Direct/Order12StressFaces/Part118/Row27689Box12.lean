module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.box27689_12_gram104

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_12_gram5 : Tree 12 := .split 1 0x8271 3 7 (52894859058627) box27689_12_gram6 box27689_12_gram17
private theorem box27689_12_gram5_checked : box27689_12_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram5_run box27689_12_gram5_left_eq box27689_12_gram5_right_eq box27689_12_gram6_checked box27689_12_gram17_checked

def box27689_12_gram32 : Tree 12 := .split 1 0xa187 3 7 (52894859058627) box27689_12_gram33 box27689_12_gram46
private theorem box27689_12_gram32_checked : box27689_12_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram32_run box27689_12_gram32_left_eq box27689_12_gram32_right_eq box27689_12_gram33_checked box27689_12_gram46_checked

def box27689_12_gram4 : Tree 12 := .split 0 0x0 1 7 (-70861200318567) box27689_12_gram5 box27689_12_gram32
private theorem box27689_12_gram4_checked : box27689_12_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram4_run box27689_12_gram4_left_eq box27689_12_gram4_right_eq box27689_12_gram5_checked box27689_12_gram32_checked

def box27689_12_gram75 : Tree 12 := .split 0 0x0 3 7 (97379342164345) box27689_12_gram76 box27689_12_gram93
private theorem box27689_12_gram75_checked : box27689_12_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram75_run box27689_12_gram75_left_eq box27689_12_gram75_right_eq box27689_12_gram76_checked box27689_12_gram93_checked

def box27689_12_gram69 : Tree 12 := .split 0 0x0 1 7 (-70861200318567) box27689_12_gram70 box27689_12_gram75
private theorem box27689_12_gram69_checked : box27689_12_gram69.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram69_run box27689_12_gram69_left_eq box27689_12_gram69_right_eq box27689_12_gram70_checked box27689_12_gram75_checked

def box27689_12_gram3 : Tree 12 := .split 0 0x0 3 7 (75137100611486) box27689_12_gram4 box27689_12_gram69
private theorem box27689_12_gram3_checked : box27689_12_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram3_run box27689_12_gram3_left_eq box27689_12_gram3_right_eq box27689_12_gram4_checked box27689_12_gram69_checked

def box27689_12_gram1 : Tree 12 := .split 0 0x0 1 7 (-115134239152676) box27689_12_gram2 box27689_12_gram3
private theorem box27689_12_gram1_checked : box27689_12_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram1_run box27689_12_gram1_left_eq box27689_12_gram1_right_eq box27689_12_gram2_checked box27689_12_gram3_checked

def box27689_12_gram0 : Tree 12 := .split 7 0x76b2b27676b2b27676b2b27664b7 3 7 (119621583717204) box27689_12_gram1 box27689_12_gram104
private theorem box27689_12_gram0_checked : box27689_12_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_start = true :=
  Tree.checkToFrom_split_eq box27689_12_gram0_run box27689_12_gram0_left_eq box27689_12_gram0_right_eq box27689_12_gram1_checked box27689_12_gram104_checked

def box27689_12 : CoherenceTree 12 := .box box27689_12_gram0

theorem box27689_12_checked : box27689_12.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27689_12_gram0)
    box27689_12_start_eq box27689_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
