module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.box8141_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.box8141_12_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.box8141_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.box8141_12_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.box8141_12_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.box8141_12_gram96

/-! # Gram checks for row 8141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8141_12_gram1 : Tree 12 := .split 5 0x76b996b776b996b776b9 1 7 (81729521514790) box8141_12_gram2 box8141_12_gram19
private theorem box8141_12_gram1_checked : box8141_12_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram1_run box8141_12_gram1_left_eq box8141_12_gram1_right_eq box8141_12_gram2_checked box8141_12_gram19_checked

def box8141_12_gram40 : Tree 12 := .split 1 0x5194 1 7 (51068493047225) box8141_12_gram41 box8141_12_gram64
private theorem box8141_12_gram40_checked : box8141_12_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram40_run box8141_12_gram40_left_eq box8141_12_gram40_right_eq box8141_12_gram41_checked box8141_12_gram64_checked

def box8141_12_gram39 : Tree 12 := .split 2 0x76b93210 1 9 (163242345344072) box8141_12_gram40 box8141_12_gram87
private theorem box8141_12_gram39_checked : box8141_12_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram39_run box8141_12_gram39_left_eq box8141_12_gram39_right_eq box8141_12_gram40_checked box8141_12_gram87_checked

def box8141_12_gram38 : Tree 12 := .split 0 0x0 1 7 (75548824609992) box8141_12_gram39 box8141_12_gram96
private theorem box8141_12_gram38_checked : box8141_12_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram38_run box8141_12_gram38_left_eq box8141_12_gram38_right_eq box8141_12_gram39_checked box8141_12_gram96_checked

def box8141_12_gram0 : Tree 12 := .split 12 0x4021b398839785ba87b9a9b8b49872949674a17491429042 1 9 (122804373867251) box8141_12_gram1 box8141_12_gram38
private theorem box8141_12_gram0_checked : box8141_12_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_start = true :=
  Tree.checkToFrom_split_eq box8141_12_gram0_run box8141_12_gram0_left_eq box8141_12_gram0_right_eq box8141_12_gram1_checked box8141_12_gram38_checked

def box8141_12 : CoherenceTree 12 := .box box8141_12_gram0

theorem box8141_12_checked : box8141_12.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box8141_12_gram0)
    box8141_12_start_eq box8141_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
