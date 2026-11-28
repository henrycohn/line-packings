module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.box26397_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.box26397_12_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.box26397_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.box26397_12_gram78

/-! # Gram checks for row 26397 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_12_gram23 : Tree 12 := .split 2 0x32402140 4 7 (-72088758595504) box26397_12_gram24 box26397_12_gram47
private theorem box26397_12_gram23_checked : box26397_12_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram23_run box26397_12_gram23_left_eq box26397_12_gram23_right_eq box26397_12_gram24_checked box26397_12_gram47_checked

def box26397_12_gram22 : Tree 12 := .split 0 0x0 2 4 (-105930352600688) box26397_12_gram23 box26397_12_gram78
private theorem box26397_12_gram22_checked : box26397_12_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram22_run box26397_12_gram22_left_eq box26397_12_gram22_right_eq box26397_12_gram23_checked box26397_12_gram78_checked

def box26397_12_gram0 : Tree 12 := .split 10 0xb165216075a971b8a78495a3a04390435261b061 4 7 (-117589355706549) box26397_12_gram1 box26397_12_gram22
private theorem box26397_12_gram0_checked : box26397_12_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_start = true :=
  Tree.checkToFrom_split_eq box26397_12_gram0_run box26397_12_gram0_left_eq box26397_12_gram0_right_eq box26397_12_gram1_checked box26397_12_gram22_checked

def box26397_12 : CoherenceTree 12 := .box box26397_12_gram0

theorem box26397_12_checked : box26397_12.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26397_12_gram0)
    box26397_12_start_eq box26397_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
