module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.box30129_12_gram156

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_12_gram22 : Tree 12 := .split 3 0xb194b4859154 2 8 (-173693487255782) box30129_12_gram23 box30129_12_gram40
private theorem box30129_12_gram22_checked : box30129_12_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram22_run box30129_12_gram22_left_eq box30129_12_gram22_right_eq box30129_12_gram23_checked box30129_12_gram40_checked

def box30129_12_gram4 : Tree 12 := .split 2 0x85baba85 4 5 (73909542334549) box30129_12_gram5 box30129_12_gram22
private theorem box30129_12_gram4_checked : box30129_12_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram4_run box30129_12_gram4_left_eq box30129_12_gram4_right_eq box30129_12_gram5_checked box30129_12_gram22_checked

def box30129_12_gram3 : Tree 12 := .split 0 0x0 5 8 (-85982480814152) box30129_12_gram4 box30129_12_gram55
private theorem box30129_12_gram3_checked : box30129_12_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram3_run box30129_12_gram3_left_eq box30129_12_gram3_right_eq box30129_12_gram4_checked box30129_12_gram55_checked

def box30129_12_gram74 : Tree 12 := .split 0 0x0 5 8 (-85982480814152) box30129_12_gram75 box30129_12_gram90
private theorem box30129_12_gram74_checked : box30129_12_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram74_run box30129_12_gram74_left_eq box30129_12_gram74_right_eq box30129_12_gram75_checked box30129_12_gram90_checked

def box30129_12_gram2 : Tree 12 := .split 1 0x4295 2 8 (-138796424582923) box30129_12_gram3 box30129_12_gram74
private theorem box30129_12_gram2_checked : box30129_12_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram2_run box30129_12_gram2_left_eq box30129_12_gram2_right_eq box30129_12_gram3_checked box30129_12_gram74_checked

def box30129_12_gram1 : Tree 12 := .split 0 0x0 4 5 (117166467163331) box30129_12_gram2 box30129_12_gram105
private theorem box30129_12_gram1_checked : box30129_12_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram1_run box30129_12_gram1_left_eq box30129_12_gram1_right_eq box30129_12_gram2_checked box30129_12_gram105_checked

def box30129_12_gram0 : Tree 12 := .split 5 0x65b285baa2b582b554a1 2 8 (-69002299237206) box30129_12_gram1 box30129_12_gram156
private theorem box30129_12_gram0_checked : box30129_12_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_start = true :=
  Tree.checkToFrom_split_eq box30129_12_gram0_run box30129_12_gram0_left_eq box30129_12_gram0_right_eq box30129_12_gram1_checked box30129_12_gram156_checked

def box30129_12 : CoherenceTree 12 := .box box30129_12_gram0

theorem box30129_12_checked : box30129_12.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30129_12_gram0)
    box30129_12_start_eq box30129_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
