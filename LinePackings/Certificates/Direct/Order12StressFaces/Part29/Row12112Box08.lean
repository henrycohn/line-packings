module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram209
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram258
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram351
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram366
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram387
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram418
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram455
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.box12112_8_gram516

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_8_gram149 : Tree 12 := .split 0 0x0 2 3 (47729622753570) box12112_8_gram150 box12112_8_gram179
private theorem box12112_8_gram149_checked : box12112_8_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram149_run box12112_8_gram149_left_eq box12112_8_gram149_right_eq box12112_8_gram150_checked box12112_8_gram179_checked

def box12112_8_gram113 : Tree 12 := .split 1 0x6130 2 8 (-158563993521761) box12112_8_gram114 box12112_8_gram149
private theorem box12112_8_gram113_checked : box12112_8_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram113_run box12112_8_gram113_left_eq box12112_8_gram113_right_eq box12112_8_gram114_checked box12112_8_gram149_checked

def box12112_8_gram57 : Tree 12 := .split 1 0x6032 3 6 (-35533985837067) box12112_8_gram58 box12112_8_gram113
private theorem box12112_8_gram57_checked : box12112_8_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram57_run box12112_8_gram57_left_eq box12112_8_gram57_right_eq box12112_8_gram58_checked box12112_8_gram113_checked

def box12112_8_gram56 : Tree 12 := .split 1 0x3280 2 3 (77554305579231) box12112_8_gram57 box12112_8_gram206
private theorem box12112_8_gram56_checked : box12112_8_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram56_run box12112_8_gram56_left_eq box12112_8_gram56_right_eq box12112_8_gram57_checked box12112_8_gram206_checked

def box12112_8_gram208 : Tree 12 := .split 1 0x6032 3 6 (-35533985837067) box12112_8_gram209 box12112_8_gram258
private theorem box12112_8_gram208_checked : box12112_8_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram208_run box12112_8_gram208_left_eq box12112_8_gram208_right_eq box12112_8_gram209_checked box12112_8_gram258_checked

def box12112_8_gram207 : Tree 12 := .split 0 0x0 2 3 (83864767450234) box12112_8_gram208 box12112_8_gram295
private theorem box12112_8_gram207_checked : box12112_8_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram207_run box12112_8_gram207_left_eq box12112_8_gram207_right_eq box12112_8_gram208_checked box12112_8_gram295_checked

def box12112_8_gram55 : Tree 12 := .split 0 0x0 2 8 (-111677642323811) box12112_8_gram56 box12112_8_gram207
private theorem box12112_8_gram55_checked : box12112_8_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram55_run box12112_8_gram55_left_eq box12112_8_gram55_right_eq box12112_8_gram56_checked box12112_8_gram207_checked

def box12112_8_gram1 : Tree 12 := .split 0 0x0 3 6 (-83730851948422) box12112_8_gram2 box12112_8_gram55
private theorem box12112_8_gram1_checked : box12112_8_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram1_run box12112_8_gram1_left_eq box12112_8_gram1_right_eq box12112_8_gram2_checked box12112_8_gram55_checked

def box12112_8_gram350 : Tree 12 := .split 0 0x0 2 3 (47729622753570) box12112_8_gram351 box12112_8_gram366
private theorem box12112_8_gram350_checked : box12112_8_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram350_run box12112_8_gram350_left_eq box12112_8_gram350_right_eq box12112_8_gram351_checked box12112_8_gram366_checked

def box12112_8_gram326 : Tree 12 := .split 2 0x61306032 2 8 (-158563993521761) box12112_8_gram327 box12112_8_gram350
private theorem box12112_8_gram326_checked : box12112_8_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram325_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram326_run box12112_8_gram326_left_eq box12112_8_gram326_right_eq box12112_8_gram327_checked box12112_8_gram350_checked

def box12112_8_gram325 : Tree 12 := .split 0 0x0 3 6 (60859746385644) box12112_8_gram326 box12112_8_gram387
private theorem box12112_8_gram325_checked : box12112_8_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram324_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram325_run box12112_8_gram325_left_eq box12112_8_gram325_right_eq box12112_8_gram326_checked box12112_8_gram387_checked

def box12112_8_gram324 : Tree 12 := .split 1 0x3280 2 3 (77554305579231) box12112_8_gram325 box12112_8_gram418
private theorem box12112_8_gram324_checked : box12112_8_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram324_run box12112_8_gram324_left_eq box12112_8_gram324_right_eq box12112_8_gram325_checked box12112_8_gram418_checked

def box12112_8_gram323 : Tree 12 := .split 0 0x0 2 8 (-111677642323811) box12112_8_gram324 box12112_8_gram455
private theorem box12112_8_gram323_checked : box12112_8_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram323_run box12112_8_gram323_left_eq box12112_8_gram323_right_eq box12112_8_gram324_checked box12112_8_gram455_checked

def box12112_8_gram322 : Tree 12 := .split 0 0x0 3 6 (109056612497000) box12112_8_gram323 box12112_8_gram516
private theorem box12112_8_gram322_checked : box12112_8_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram322_run box12112_8_gram322_left_eq box12112_8_gram322_right_eq box12112_8_gram323_checked box12112_8_gram516_checked

def box12112_8_gram0 : Tree 12 := .split 3 0xb38740316320 3 6 (12662880274289) box12112_8_gram1 box12112_8_gram322
private theorem box12112_8_gram0_checked : box12112_8_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_start = true :=
  Tree.checkToFrom_split_eq box12112_8_gram0_run box12112_8_gram0_left_eq box12112_8_gram0_right_eq box12112_8_gram1_checked box12112_8_gram322_checked

def box12112_8 : CoherenceTree 12 := .box box12112_8_gram0

theorem box12112_8_checked : box12112_8.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (205265626766245, 205450344719711) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205450344719711)) (t := box12112_8_gram0)
    box12112_8_start_eq box12112_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
