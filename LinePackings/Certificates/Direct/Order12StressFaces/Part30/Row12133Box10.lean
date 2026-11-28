module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram235
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.box12133_10_gram278

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_10_gram29 : Tree 12 := .split 0 0x0 1 8 (73411554828950) box12133_10_gram30 box12133_10_gram41
private theorem box12133_10_gram29_checked : box12133_10_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram29_run box12133_10_gram29_left_eq box12133_10_gram29_right_eq box12133_10_gram30_checked box12133_10_gram41_checked

def box12133_10_gram3 : Tree 12 := .split 1 0x4081 1 10 (70267208676881) box12133_10_gram4 box12133_10_gram29
private theorem box12133_10_gram3_checked : box12133_10_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram3_run box12133_10_gram3_left_eq box12133_10_gram3_right_eq box12133_10_gram4_checked box12133_10_gram29_checked

def box12133_10_gram2 : Tree 12 := .split 0 0x0 4 8 (100724898904024) box12133_10_gram3 box12133_10_gram80
private theorem box12133_10_gram2_checked : box12133_10_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram2_run box12133_10_gram2_left_eq box12133_10_gram2_right_eq box12133_10_gram3_checked box12133_10_gram80_checked

def box12133_10_gram84 : Tree 12 := .split 0 0x0 4 8 (62565308884137) box12133_10_gram85 box12133_10_gram128
private theorem box12133_10_gram84_checked : box12133_10_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram84_run box12133_10_gram84_left_eq box12133_10_gram84_right_eq box12133_10_gram85_checked box12133_10_gram128_checked

def box12133_10_gram141 : Tree 12 := .split 1 0x8431 4 8 (66242812003210) box12133_10_gram142 box12133_10_gram151
private theorem box12133_10_gram141_checked : box12133_10_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram141_run box12133_10_gram141_left_eq box12133_10_gram141_right_eq box12133_10_gram142_checked box12133_10_gram151_checked

def box12133_10_gram83 : Tree 12 := .split 0 0x0 1 8 (163038303686166) box12133_10_gram84 box12133_10_gram141
private theorem box12133_10_gram83_checked : box12133_10_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram83_run box12133_10_gram83_left_eq box12133_10_gram83_right_eq box12133_10_gram84_checked box12133_10_gram141_checked

def box12133_10_gram178 : Tree 12 := .split 0 0x0 1 8 (163038303686166) box12133_10_gram179 box12133_10_gram216
private theorem box12133_10_gram178_checked : box12133_10_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram178_run box12133_10_gram178_left_eq box12133_10_gram178_right_eq box12133_10_gram179_checked box12133_10_gram216_checked

def box12133_10_gram82 : Tree 12 := .split 0 0x0 1 10 (70267208676881) box12133_10_gram83 box12133_10_gram178
private theorem box12133_10_gram82_checked : box12133_10_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram82_run box12133_10_gram82_left_eq box12133_10_gram82_right_eq box12133_10_gram83_checked box12133_10_gram178_checked

def box12133_10_gram81 : Tree 12 := .split 0 0x0 4 8 (100724898904024) box12133_10_gram82 box12133_10_gram233
private theorem box12133_10_gram81_checked : box12133_10_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram81_run box12133_10_gram81_left_eq box12133_10_gram81_right_eq box12133_10_gram82_checked box12133_10_gram233_checked

def box12133_10_gram1 : Tree 12 := .split 0 0x0 1 8 (118224929257558) box12133_10_gram2 box12133_10_gram81
private theorem box12133_10_gram1_checked : box12133_10_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram1_run box12133_10_gram1_left_eq box12133_10_gram1_right_eq box12133_10_gram2_checked box12133_10_gram81_checked

def box12133_10_gram234 : Tree 12 := .split 2 0x91a451a4 1 8 (118224929257558) box12133_10_gram235 box12133_10_gram278
private theorem box12133_10_gram234_checked : box12133_10_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram234_run box12133_10_gram234_left_eq box12133_10_gram234_right_eq box12133_10_gram235_checked box12133_10_gram278_checked

def box12133_10_gram0 : Tree 12 := .split 14 0x612021303210213032102130321021303210213084b987b3b083b173 1 10 (116128698489512) box12133_10_gram1 box12133_10_gram234
private theorem box12133_10_gram0_checked : box12133_10_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_start = true :=
  Tree.checkToFrom_split_eq box12133_10_gram0_run box12133_10_gram0_left_eq box12133_10_gram0_right_eq box12133_10_gram1_checked box12133_10_gram234_checked

def box12133_10 : CoherenceTree 12 := .box box12133_10_gram0

theorem box12133_10_checked : box12133_10.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12133_10_gram0)
    box12133_10_start_eq box12133_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
