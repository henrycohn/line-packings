module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.box30498_12_gram160

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_12_gram5 : Tree 12 := .split 0 0x0 2 10 (-92997719735622) box30498_12_gram6 box30498_12_gram13
private theorem box30498_12_gram5_checked : box30498_12_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram5_run box30498_12_gram5_left_eq box30498_12_gram5_right_eq box30498_12_gram6_checked box30498_12_gram13_checked

def box30498_12_gram49 : Tree 12 := .split 3 0x876265a775a2 2 10 (-81929460027095) box30498_12_gram50 box30498_12_gram57
private theorem box30498_12_gram49_checked : box30498_12_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram49_run box30498_12_gram49_left_eq box30498_12_gram49_right_eq box30498_12_gram50_checked box30498_12_gram57_checked

def box30498_12_gram82 : Tree 12 := .split 3 0x65a775a2a072 5 10 (88724982390422) box30498_12_gram83 box30498_12_gram90
private theorem box30498_12_gram82_checked : box30498_12_gram82.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram82_run box30498_12_gram82_left_eq box30498_12_gram82_right_eq box30498_12_gram83_checked box30498_12_gram90_checked

def box30498_12_gram66 : Tree 12 := .split 3 0xb7628762b2a5 2 10 (-81929460027095) box30498_12_gram67 box30498_12_gram82
private theorem box30498_12_gram66_checked : box30498_12_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram66_run box30498_12_gram66_left_eq box30498_12_gram66_right_eq box30498_12_gram67_checked box30498_12_gram82_checked

def box30498_12_gram48 : Tree 12 := .split 2 0x70a676a2 5 10 (79848293689570) box30498_12_gram49 box30498_12_gram66
private theorem box30498_12_gram48_checked : box30498_12_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram48_run box30498_12_gram48_left_eq box30498_12_gram48_right_eq box30498_12_gram49_checked box30498_12_gram66_checked

def box30498_12_gram30 : Tree 12 := .split 0 0x0 2 10 (-92997719735622) box30498_12_gram31 box30498_12_gram48
private theorem box30498_12_gram30_checked : box30498_12_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram30_run box30498_12_gram30_left_eq box30498_12_gram30_right_eq box30498_12_gram31_checked box30498_12_gram48_checked

def box30498_12_gram4 : Tree 12 := .split 3 0x70a676a2a082 5 10 (62094916287866) box30498_12_gram5 box30498_12_gram30
private theorem box30498_12_gram4_checked : box30498_12_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram4_run box30498_12_gram4_left_eq box30498_12_gram4_right_eq box30498_12_gram5_checked box30498_12_gram30_checked

def box30498_12_gram3 : Tree 12 := .split 0 0x0 2 10 (-70861200318567) box30498_12_gram4 box30498_12_gram105
private theorem box30498_12_gram3_checked : box30498_12_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram3_run box30498_12_gram3_left_eq box30498_12_gram3_right_eq box30498_12_gram4_checked box30498_12_gram105_checked

def box30498_12_gram121 : Tree 12 := .split 2 0x876292a7 5 10 (105314905332282) box30498_12_gram122 box30498_12_gram137
private theorem box30498_12_gram121_checked : box30498_12_gram121.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram121_run box30498_12_gram121_left_eq box30498_12_gram121_right_eq box30498_12_gram122_checked box30498_12_gram137_checked

def box30498_12_gram111 : Tree 12 := .split 0 0x0 2 10 (-81929460027095) box30498_12_gram112 box30498_12_gram121
private theorem box30498_12_gram111_checked : box30498_12_gram111.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram111_run box30498_12_gram111_left_eq box30498_12_gram111_right_eq box30498_12_gram112_checked box30498_12_gram121_checked

def box30498_12_gram110 : Tree 12 := .split 1 0x76a2 5 10 (113028139573290) box30498_12_gram111 box30498_12_gram150
private theorem box30498_12_gram110_checked : box30498_12_gram110.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram110_run box30498_12_gram110_left_eq box30498_12_gram110_right_eq box30498_12_gram111_checked box30498_12_gram150_checked

def box30498_12_gram108 : Tree 12 := .split 0 0x0 2 10 (-92997719735622) box30498_12_gram109 box30498_12_gram110
private theorem box30498_12_gram108_checked : box30498_12_gram108.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram107_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram108_run box30498_12_gram108_left_eq box30498_12_gram108_right_eq box30498_12_gram109_checked box30498_12_gram110_checked

def box30498_12_gram107 : Tree 12 := .split 2 0x703232a7 5 10 (128454608055307) box30498_12_gram108 box30498_12_gram159
private theorem box30498_12_gram107_checked : box30498_12_gram107.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram107_run box30498_12_gram107_left_eq box30498_12_gram107_right_eq box30498_12_gram108_checked box30498_12_gram159_checked

def box30498_12_gram106 : Tree 12 := .split 1 0xa375 2 10 (-70861200318567) box30498_12_gram107 box30498_12_gram160
private theorem box30498_12_gram106_checked : box30498_12_gram106.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram106_run box30498_12_gram106_left_eq box30498_12_gram106_right_eq box30498_12_gram107_checked box30498_12_gram160_checked

def box30498_12_gram2 : Tree 12 := .split 1 0xa062 5 10 (97601671091274) box30498_12_gram3 box30498_12_gram106
private theorem box30498_12_gram2_checked : box30498_12_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram2_run box30498_12_gram2_left_eq box30498_12_gram2_right_eq box30498_12_gram3_checked box30498_12_gram106_checked

def box30498_12_gram0 : Tree 12 := .split 2 0x54979574 2 10 (-115134239152676) box30498_12_gram1 box30498_12_gram2
private theorem box30498_12_gram0_checked : box30498_12_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_start = true :=
  Tree.checkToFrom_split_eq box30498_12_gram0_run box30498_12_gram0_left_eq box30498_12_gram0_right_eq box30498_12_gram1_checked box30498_12_gram2_checked

def box30498_12 : CoherenceTree 12 := .box box30498_12_gram0

theorem box30498_12_checked : box30498_12.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30498_12_gram0)
    box30498_12_start_eq box30498_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
