module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.box12134_15_gram244

/-! # Gram checks for row 12134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_15_gram60 : Tree 12 := .split 0 0x0 3 9 (74831993377561) box12134_15_gram61 box12134_15_gram74
private theorem box12134_15_gram60_checked : box12134_15_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram60_run box12134_15_gram60_left_eq box12134_15_gram60_right_eq box12134_15_gram61_checked box12134_15_gram74_checked

def box12134_15_gram40 : Tree 12 := .split 1 0xb4a9 3 10 (-74831993377562) box12134_15_gram41 box12134_15_gram60
private theorem box12134_15_gram40_checked : box12134_15_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram40_run box12134_15_gram40_left_eq box12134_15_gram40_right_eq box12134_15_gram41_checked box12134_15_gram60_checked

def box12134_15_gram39 : Tree 12 := .split 0 0x0 9 10 (119787614801520) box12134_15_gram40 box12134_15_gram91
private theorem box12134_15_gram39_checked : box12134_15_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram39_run box12134_15_gram39_left_eq box12134_15_gram39_right_eq box12134_15_gram40_checked box12134_15_gram91_checked

def box12134_15_gram1 : Tree 12 := .split 0 0x0 3 10 (-119787614801521) box12134_15_gram2 box12134_15_gram39
private theorem box12134_15_gram1_checked : box12134_15_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram1_run box12134_15_gram1_left_eq box12134_15_gram1_right_eq box12134_15_gram2_checked box12134_15_gram39_checked

def box12134_15_gram157 : Tree 12 := .split 0 0x0 3 9 (164743236225479) box12134_15_gram158 box12134_15_gram195
private theorem box12134_15_gram157_checked : box12134_15_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram157_run box12134_15_gram157_left_eq box12134_15_gram157_right_eq box12134_15_gram158_checked box12134_15_gram195_checked

def box12134_15_gram156 : Tree 12 := .split 0 0x0 9 10 (119787614801520) box12134_15_gram157 box12134_15_gram244
private theorem box12134_15_gram156_checked : box12134_15_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram126_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram156_run box12134_15_gram156_left_eq box12134_15_gram156_right_eq box12134_15_gram157_checked box12134_15_gram244_checked

def box12134_15_gram126 : Tree 12 := .split 0 0x0 3 10 (-119787614801521) box12134_15_gram127 box12134_15_gram156
private theorem box12134_15_gram126_checked : box12134_15_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram126_run box12134_15_gram126_left_eq box12134_15_gram126_right_eq box12134_15_gram127_checked box12134_15_gram156_checked

def box12134_15_gram0 : Tree 12 := .split 22 0x21303210b8952130321095b8b8952130321095b8b89595b8b8954031213095b8a8b596b586b592b5b7654371 3 9 (119787614801520) box12134_15_gram1 box12134_15_gram126
private theorem box12134_15_gram0_checked : box12134_15_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_start = true :=
  Tree.checkToFrom_split_eq box12134_15_gram0_run box12134_15_gram0_left_eq box12134_15_gram0_right_eq box12134_15_gram1_checked box12134_15_gram126_checked

def box12134_15 : CoherenceTree 12 := .box box12134_15_gram0

theorem box12134_15_checked : box12134_15.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12134_15_gram0)
    box12134_15_start_eq box12134_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
