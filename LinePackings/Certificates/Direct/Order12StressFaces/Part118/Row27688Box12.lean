module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.box27688_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.box27688_12_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.box27688_12_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.box27688_12_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.box27688_12_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.box27688_12_gram92

/-! # Gram checks for row 27688 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27688_12_gram17 : Tree 12 := .split 0 0x0 1 7 (-92997719735622) box27688_12_gram18 box27688_12_gram35
private theorem box27688_12_gram17_checked : box27688_12_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram17_run box27688_12_gram17_left_eq box27688_12_gram17_right_eq box27688_12_gram18_checked box27688_12_gram35_checked

def box27688_12_gram16 : Tree 12 := .split 0 0x0 3 7 (64450177252509) box27688_12_gram17 box27688_12_gram60
private theorem box27688_12_gram16_checked : box27688_12_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram16_run box27688_12_gram16_left_eq box27688_12_gram16_right_eq box27688_12_gram17_checked box27688_12_gram60_checked

def box27688_12_gram15 : Tree 12 := .split 0 0x0 1 7 (-70861200318567) box27688_12_gram16 box27688_12_gram65
private theorem box27688_12_gram15_checked : box27688_12_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram15_run box27688_12_gram15_left_eq box27688_12_gram15_right_eq box27688_12_gram16_checked box27688_12_gram65_checked

def box27688_12_gram14 : Tree 12 := .split 1 0x7541 3 7 (102312193020560) box27688_12_gram15 box27688_12_gram92
private theorem box27688_12_gram14_checked : box27688_12_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram14_run box27688_12_gram14_left_eq box27688_12_gram14_right_eq box27688_12_gram15_checked box27688_12_gram92_checked

def box27688_12_gram0 : Tree 12 := .split 10 0x3210b27697b476b24351213073a8a4b7b2765481 1 7 (-115134239152676) box27688_12_gram1 box27688_12_gram14
private theorem box27688_12_gram0_checked : box27688_12_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_start = true :=
  Tree.checkToFrom_split_eq box27688_12_gram0_run box27688_12_gram0_left_eq box27688_12_gram0_right_eq box27688_12_gram1_checked box27688_12_gram14_checked

def box27688_12 : CoherenceTree 12 := .box box27688_12_gram0

theorem box27688_12_checked : box27688_12.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27688_12_gram0)
    box27688_12_start_eq box27688_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
