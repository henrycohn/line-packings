module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram182
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram271
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram288
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram350
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram377
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram433
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.box12112_4_gram448

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_4_gram139 : Tree 12 := .split 0 0x0 2 3 (46583895623567) box12112_4_gram140 box12112_4_gram161
private theorem box12112_4_gram139_checked : box12112_4_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram107_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram139_run box12112_4_gram139_left_eq box12112_4_gram139_right_eq box12112_4_gram140_checked box12112_4_gram161_checked

def box12112_4_gram107 : Tree 12 := .split 1 0x6130 2 8 (-157471987160356) box12112_4_gram108 box12112_4_gram139
private theorem box12112_4_gram107_checked : box12112_4_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram107_run box12112_4_gram107_left_eq box12112_4_gram107_right_eq box12112_4_gram108_checked box12112_4_gram139_checked

def box12112_4_gram57 : Tree 12 := .split 1 0x6032 3 6 (-37358548929089) box12112_4_gram58 box12112_4_gram107
private theorem box12112_4_gram57_checked : box12112_4_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram57_run box12112_4_gram57_left_eq box12112_4_gram57_right_eq box12112_4_gram58_checked box12112_4_gram107_checked

def box12112_4_gram56 : Tree 12 := .split 2 0xa2853280 2 3 (77414261323248) box12112_4_gram57 box12112_4_gram180
private theorem box12112_4_gram56_checked : box12112_4_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram56_run box12112_4_gram56_left_eq box12112_4_gram56_right_eq box12112_4_gram57_checked box12112_4_gram180_checked

def box12112_4_gram181 : Tree 12 := .split 0 0x0 2 3 (82250968029182) box12112_4_gram182 box12112_4_gram245
private theorem box12112_4_gram181_checked : box12112_4_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram181_run box12112_4_gram181_left_eq box12112_4_gram181_right_eq box12112_4_gram182_checked box12112_4_gram245_checked

def box12112_4_gram55 : Tree 12 := .split 0 0x0 2 8 (-110232501414866) box12112_4_gram56 box12112_4_gram181
private theorem box12112_4_gram55_checked : box12112_4_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram55_run box12112_4_gram55_left_eq box12112_4_gram55_right_eq box12112_4_gram56_checked box12112_4_gram181_checked

def box12112_4_gram1 : Tree 12 := .split 0 0x0 3 6 (-85772553296075) box12112_4_gram2 box12112_4_gram55
private theorem box12112_4_gram1_checked : box12112_4_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram1_run box12112_4_gram1_left_eq box12112_4_gram1_right_eq box12112_4_gram2_checked box12112_4_gram55_checked

def box12112_4_gram270 : Tree 12 := .split 2 0x61306032 2 8 (-157471987160356) box12112_4_gram271 box12112_4_gram288
private theorem box12112_4_gram270_checked : box12112_4_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram269_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram270_run box12112_4_gram270_left_eq box12112_4_gram270_right_eq box12112_4_gram271_checked box12112_4_gram288_checked

def box12112_4_gram269 : Tree 12 := .split 0 0x0 3 6 (59469459804884) box12112_4_gram270 box12112_4_gram321
private theorem box12112_4_gram269_checked : box12112_4_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram268_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram269_run box12112_4_gram269_left_eq box12112_4_gram269_right_eq box12112_4_gram270_checked box12112_4_gram321_checked

def box12112_4_gram268 : Tree 12 := .split 2 0xa2853280 2 3 (77414261323248) box12112_4_gram269 box12112_4_gram350
private theorem box12112_4_gram268_checked : box12112_4_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram268_run box12112_4_gram268_left_eq box12112_4_gram268_right_eq box12112_4_gram269_checked box12112_4_gram350_checked

def box12112_4_gram267 : Tree 12 := .split 0 0x0 2 8 (-110232501414866) box12112_4_gram268 box12112_4_gram377
private theorem box12112_4_gram267_checked : box12112_4_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram267_run box12112_4_gram267_left_eq box12112_4_gram267_right_eq box12112_4_gram268_checked box12112_4_gram377_checked

def box12112_4_gram432 : Tree 12 := .split 0 0x0 2 8 (-110232501414866) box12112_4_gram433 box12112_4_gram448
private theorem box12112_4_gram432_checked : box12112_4_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram432_run box12112_4_gram432_left_eq box12112_4_gram432_right_eq box12112_4_gram433_checked box12112_4_gram448_checked

def box12112_4_gram266 : Tree 12 := .split 0 0x0 3 6 (107883464171871) box12112_4_gram267 box12112_4_gram432
private theorem box12112_4_gram266_checked : box12112_4_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram266_run box12112_4_gram266_left_eq box12112_4_gram266_right_eq box12112_4_gram267_checked box12112_4_gram432_checked

def box12112_4_gram0 : Tree 12 := .split 2 0xb3874031 3 6 (11055455437898) box12112_4_gram1 box12112_4_gram266
private theorem box12112_4_gram0_checked : box12112_4_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_start = true :=
  Tree.checkToFrom_split_eq box12112_4_gram0_run box12112_4_gram0_left_eq box12112_4_gram0_right_eq box12112_4_gram1_checked box12112_4_gram266_checked

def box12112_4 : CoherenceTree 12 := .box box12112_4_gram0

theorem box12112_4_checked : box12112_4.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (204526754952379, 204711472905845) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204711472905845)) (t := box12112_4_gram0)
    box12112_4_start_eq box12112_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
