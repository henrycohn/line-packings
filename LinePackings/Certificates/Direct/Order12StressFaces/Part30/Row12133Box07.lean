module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.box12133_7_gram244

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_7_gram29 : Tree 12 := .split 0 0x0 1 8 (70838004121503) box12133_7_gram30 box12133_7_gram39
private theorem box12133_7_gram29_checked : box12133_7_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram29_run box12133_7_gram29_left_eq box12133_7_gram29_right_eq box12133_7_gram30_checked box12133_7_gram39_checked

def box12133_7_gram3 : Tree 12 := .split 1 0x4081 1 10 (67545793703079) box12133_7_gram4 box12133_7_gram29
private theorem box12133_7_gram3_checked : box12133_7_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram3_run box12133_7_gram3_left_eq box12133_7_gram3_right_eq box12133_7_gram4_checked box12133_7_gram29_checked

def box12133_7_gram2 : Tree 12 := .split 0 0x0 4 8 (98352620757526) box12133_7_gram3 box12133_7_gram74
private theorem box12133_7_gram2_checked : box12133_7_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram2_run box12133_7_gram2_left_eq box12133_7_gram2_right_eq box12133_7_gram3_checked box12133_7_gram74_checked

def box12133_7_gram78 : Tree 12 := .split 0 0x0 4 8 (59749611115153) box12133_7_gram79 box12133_7_gram112
private theorem box12133_7_gram78_checked : box12133_7_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram78_run box12133_7_gram78_left_eq box12133_7_gram78_right_eq box12133_7_gram79_checked box12133_7_gram112_checked

def box12133_7_gram77 : Tree 12 := .split 0 0x0 1 8 (161441581636485) box12133_7_gram78 box12133_7_gram125
private theorem box12133_7_gram77_checked : box12133_7_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram76_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram77_run box12133_7_gram77_left_eq box12133_7_gram77_right_eq box12133_7_gram78_checked box12133_7_gram125_checked

def box12133_7_gram76 : Tree 12 := .split 0 0x0 1 10 (67545793703079) box12133_7_gram77 box12133_7_gram156
private theorem box12133_7_gram76_checked : box12133_7_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram76_run box12133_7_gram76_left_eq box12133_7_gram76_right_eq box12133_7_gram77_checked box12133_7_gram156_checked

def box12133_7_gram75 : Tree 12 := .split 0 0x0 4 8 (98352620757526) box12133_7_gram76 box12133_7_gram203
private theorem box12133_7_gram75_checked : box12133_7_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram75_run box12133_7_gram75_left_eq box12133_7_gram75_right_eq box12133_7_gram76_checked box12133_7_gram203_checked

def box12133_7_gram1 : Tree 12 := .split 0 0x0 1 8 (116139792878994) box12133_7_gram2 box12133_7_gram75
private theorem box12133_7_gram1_checked : box12133_7_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram1_run box12133_7_gram1_left_eq box12133_7_gram1_right_eq box12133_7_gram2_checked box12133_7_gram75_checked

def box12133_7_gram204 : Tree 12 := .split 2 0x91a451a4 1 8 (116139792878994) box12133_7_gram205 box12133_7_gram244
private theorem box12133_7_gram204_checked : box12133_7_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram204_run box12133_7_gram204_left_eq box12133_7_gram204_right_eq box12133_7_gram205_checked box12133_7_gram244_checked

def box12133_7_gram0 : Tree 12 := .split 12 0x61203210213032102130321021303210213084b9b083b173 1 10 (113944985933378) box12133_7_gram1 box12133_7_gram204
private theorem box12133_7_gram0_checked : box12133_7_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_start = true :=
  Tree.checkToFrom_split_eq box12133_7_gram0_run box12133_7_gram0_left_eq box12133_7_gram0_right_eq box12133_7_gram1_checked box12133_7_gram204_checked

def box12133_7 : CoherenceTree 12 := .box box12133_7_gram0

theorem box12133_7_checked : box12133_7.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12133_7_gram0)
    box12133_7_start_eq box12133_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
