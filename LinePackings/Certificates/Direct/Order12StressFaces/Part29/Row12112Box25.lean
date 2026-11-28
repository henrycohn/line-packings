module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram286
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram329
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram378
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram418
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram465
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram476
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram494
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram541
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram584
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram587
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram627
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram660
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram695
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram727
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram758
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram794
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram816
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram826
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram859
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram868
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram905
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram909
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram948
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram971
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram974
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram1009
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram1069
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.box12112_25_gram1090

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_25_gram119 : Tree 12 := .split 6 0x726351635162653261326130 2 8 (-139604416164545) box12112_25_gram120 box12112_25_gram149
private theorem box12112_25_gram119_checked : box12112_25_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram99_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram119_run box12112_25_gram119_left_eq box12112_25_gram119_right_eq box12112_25_gram120_checked box12112_25_gram149_checked

def box12112_25_gram99 : Tree 12 := .split 2 0x60322130 3 6 (-51155392891709) box12112_25_gram100 box12112_25_gram119
private theorem box12112_25_gram99_checked : box12112_25_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram99_run box12112_25_gram99_left_eq box12112_25_gram99_right_eq box12112_25_gram100_checked box12112_25_gram119_checked

def box12112_25_gram98 : Tree 12 := .split 0 0x0 2 3 (52456834736515) box12112_25_gram99 box12112_25_gram168
private theorem box12112_25_gram98_checked : box12112_25_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram98_run box12112_25_gram98_left_eq box12112_25_gram98_right_eq box12112_25_gram99_checked box12112_25_gram168_checked

def box12112_25_gram82 : Tree 12 := .split 0 0x0 2 8 (-161346065189231) box12112_25_gram83 box12112_25_gram98
private theorem box12112_25_gram82_checked : box12112_25_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram81_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram82_run box12112_25_gram82_left_eq box12112_25_gram82_right_eq box12112_25_gram83_checked box12112_25_gram98_checked

def box12112_25_gram223 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-140544712837055) box12112_25_gram224 box12112_25_gram263
private theorem box12112_25_gram223_checked : box12112_25_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram223_run box12112_25_gram223_left_eq box12112_25_gram223_right_eq box12112_25_gram224_checked box12112_25_gram263_checked

def box12112_25_gram222 : Tree 12 := .split 1 0x2130 3 6 (-3928857833464) box12112_25_gram223 box12112_25_gram286
private theorem box12112_25_gram222_checked : box12112_25_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram222_run box12112_25_gram222_left_eq box12112_25_gram222_right_eq box12112_25_gram223_checked box12112_25_gram286_checked

def box12112_25_gram221 : Tree 12 := .split 0 0x0 2 3 (52456834736515) box12112_25_gram222 box12112_25_gram329
private theorem box12112_25_gram221_checked : box12112_25_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram221_run box12112_25_gram221_left_eq box12112_25_gram221_right_eq box12112_25_gram222_checked box12112_25_gram329_checked

def box12112_25_gram179 : Tree 12 := .split 1 0x6130 2 8 (-163226658534250) box12112_25_gram180 box12112_25_gram221
private theorem box12112_25_gram179_checked : box12112_25_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram81_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram179_run box12112_25_gram179_left_eq box12112_25_gram179_right_eq box12112_25_gram180_checked box12112_25_gram221_checked

def box12112_25_gram81 : Tree 12 := .split 1 0x6032 3 6 (-27542125362586) box12112_25_gram82 box12112_25_gram179
private theorem box12112_25_gram81_checked : box12112_25_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram81_run box12112_25_gram81_left_eq box12112_25_gram81_right_eq box12112_25_gram82_checked box12112_25_gram179_checked

def box12112_25_gram80 : Tree 12 := .split 1 0x3280 2 3 (77778685121952) box12112_25_gram81 box12112_25_gram378
private theorem box12112_25_gram80_checked : box12112_25_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram80_run box12112_25_gram80_left_eq box12112_25_gram80_right_eq box12112_25_gram81_checked box12112_25_gram378_checked

def box12112_25_gram382 : Tree 12 := .split 0 0x0 2 3 (58961656574287) box12112_25_gram383 box12112_25_gram418
private theorem box12112_25_gram382_checked : box12112_25_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram382_run box12112_25_gram382_left_eq box12112_25_gram382_right_eq box12112_25_gram383_checked box12112_25_gram418_checked

def box12112_25_gram381 : Tree 12 := .split 2 0xb2637263 2 8 (-72498875745469) box12112_25_gram382 box12112_25_gram465
private theorem box12112_25_gram381_checked : box12112_25_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram381_run box12112_25_gram381_left_eq box12112_25_gram381_right_eq box12112_25_gram382_checked box12112_25_gram465_checked

def box12112_25_gram493 : Tree 12 := .split 2 0x61306032 3 6 (-3928857833464) box12112_25_gram494 box12112_25_gram541
private theorem box12112_25_gram493_checked : box12112_25_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram475_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram493_run box12112_25_gram493_left_eq box12112_25_gram493_right_eq box12112_25_gram494_checked box12112_25_gram541_checked

def box12112_25_gram475 : Tree 12 := .split 0 0x0 2 3 (58961656574287) box12112_25_gram476 box12112_25_gram493
private theorem box12112_25_gram475_checked : box12112_25_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram475_run box12112_25_gram475_left_eq box12112_25_gram475_right_eq box12112_25_gram476_checked box12112_25_gram493_checked

def box12112_25_gram474 : Tree 12 := .split 2 0x65326130 2 8 (-72498875745469) box12112_25_gram475 box12112_25_gram584
private theorem box12112_25_gram474_checked : box12112_25_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram474_run box12112_25_gram474_left_eq box12112_25_gram474_right_eq box12112_25_gram475_checked box12112_25_gram584_checked

def box12112_25_gram380 : Tree 12 := .split 1 0x6032 3 6 (-27542125362586) box12112_25_gram381 box12112_25_gram474
private theorem box12112_25_gram380_checked : box12112_25_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram379_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram380_run box12112_25_gram380_left_eq box12112_25_gram380_right_eq box12112_25_gram381_checked box12112_25_gram474_checked

def box12112_25_gram379 : Tree 12 := .split 1 0x4285 2 3 (90788328797496) box12112_25_gram380 box12112_25_gram587
private theorem box12112_25_gram379_checked : box12112_25_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram379_run box12112_25_gram379_left_eq box12112_25_gram379_right_eq box12112_25_gram380_checked box12112_25_gram587_checked

def box12112_25_gram79 : Tree 12 := .split 0 0x0 2 8 (-117862767139859) box12112_25_gram80 box12112_25_gram379
private theorem box12112_25_gram79_checked : box12112_25_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram79_run box12112_25_gram79_left_eq box12112_25_gram79_right_eq box12112_25_gram80_checked box12112_25_gram379_checked

def box12112_25_gram1 : Tree 12 := .split 0 0x0 3 6 (-74768660420831) box12112_25_gram2 box12112_25_gram79
private theorem box12112_25_gram1_checked : box12112_25_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1_run box12112_25_gram1_left_eq box12112_25_gram1_right_eq box12112_25_gram2_checked box12112_25_gram79_checked

def box12112_25_gram659 : Tree 12 := .split 1 0x2130 3 6 (43297677224781) box12112_25_gram660 box12112_25_gram695
private theorem box12112_25_gram659_checked : box12112_25_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram658_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram659_run box12112_25_gram659_left_eq box12112_25_gram659_right_eq box12112_25_gram660_checked box12112_25_gram695_checked

def box12112_25_gram726 : Tree 12 := .split 3 0x728342532130 3 6 (43297677224781) box12112_25_gram727 box12112_25_gram758
private theorem box12112_25_gram726_checked : box12112_25_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram658_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram726_run box12112_25_gram726_left_eq box12112_25_gram726_right_eq box12112_25_gram727_checked box12112_25_gram758_checked

def box12112_25_gram658 : Tree 12 := .split 0 0x0 2 3 (52456834736515) box12112_25_gram659 box12112_25_gram726
private theorem box12112_25_gram658_checked : box12112_25_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram626_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram658_run box12112_25_gram658_left_eq box12112_25_gram658_right_eq box12112_25_gram659_checked box12112_25_gram726_checked

def box12112_25_gram626 : Tree 12 := .split 2 0x61306032 2 8 (-163226658534250) box12112_25_gram627 box12112_25_gram658
private theorem box12112_25_gram626_checked : box12112_25_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram625_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram626_run box12112_25_gram626_left_eq box12112_25_gram626_right_eq box12112_25_gram627_checked box12112_25_gram658_checked

def box12112_25_gram825 : Tree 12 := .split 1 0x2130 3 6 (90524212283026) box12112_25_gram826 box12112_25_gram859
private theorem box12112_25_gram825_checked : box12112_25_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram815_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram825_run box12112_25_gram825_left_eq box12112_25_gram825_right_eq box12112_25_gram826_checked box12112_25_gram859_checked

def box12112_25_gram815 : Tree 12 := .split 1 0x6582 2 3 (52456834736515) box12112_25_gram816 box12112_25_gram825
private theorem box12112_25_gram815_checked : box12112_25_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram793_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram815_run box12112_25_gram815_left_eq box12112_25_gram815_right_eq box12112_25_gram816_checked box12112_25_gram825_checked

def box12112_25_gram793 : Tree 12 := .split 1 0x6130 2 8 (-163226658534250) box12112_25_gram794 box12112_25_gram815
private theorem box12112_25_gram793_checked : box12112_25_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram625_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram793_run box12112_25_gram793_left_eq box12112_25_gram793_right_eq box12112_25_gram794_checked box12112_25_gram815_checked

def box12112_25_gram625 : Tree 12 := .split 0 0x0 3 6 (66910944753904) box12112_25_gram626 box12112_25_gram793
private theorem box12112_25_gram625_checked : box12112_25_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram624_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram625_run box12112_25_gram625_left_eq box12112_25_gram625_right_eq box12112_25_gram626_checked box12112_25_gram793_checked

def box12112_25_gram624 : Tree 12 := .split 1 0x3280 2 3 (77778685121952) box12112_25_gram625 box12112_25_gram868
private theorem box12112_25_gram624_checked : box12112_25_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram623_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram624_run box12112_25_gram624_left_eq box12112_25_gram624_right_eq box12112_25_gram625_checked box12112_25_gram868_checked

def box12112_25_gram908 : Tree 12 := .split 0 0x0 3 6 (43297677224781) box12112_25_gram909 box12112_25_gram948
private theorem box12112_25_gram908_checked : box12112_25_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram904_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram908_run box12112_25_gram908_left_eq box12112_25_gram908_right_eq box12112_25_gram909_checked box12112_25_gram948_checked

def box12112_25_gram904 : Tree 12 := .split 0 0x0 2 3 (59047044670884) box12112_25_gram905 box12112_25_gram908
private theorem box12112_25_gram904_checked : box12112_25_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram903_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram904_run box12112_25_gram904_left_eq box12112_25_gram904_right_eq box12112_25_gram905_checked box12112_25_gram908_checked

def box12112_25_gram903 : Tree 12 := .split 2 0x61306032 2 8 (-72498875745469) box12112_25_gram904 box12112_25_gram971
private theorem box12112_25_gram903_checked : box12112_25_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram902_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram903_run box12112_25_gram903_left_eq box12112_25_gram903_right_eq box12112_25_gram904_checked box12112_25_gram971_checked

def box12112_25_gram902 : Tree 12 := .split 0 0x0 3 6 (66910944753904) box12112_25_gram903 box12112_25_gram974
private theorem box12112_25_gram902_checked : box12112_25_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram901_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram902_run box12112_25_gram902_left_eq box12112_25_gram902_right_eq box12112_25_gram903_checked box12112_25_gram974_checked

def box12112_25_gram901 : Tree 12 := .split 1 0x4285 2 3 (90959104990691) box12112_25_gram902 box12112_25_gram1009
private theorem box12112_25_gram901_checked : box12112_25_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram623_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram901_run box12112_25_gram901_left_eq box12112_25_gram901_right_eq box12112_25_gram902_checked box12112_25_gram1009_checked

def box12112_25_gram623 : Tree 12 := .split 0 0x0 2 8 (-117862767139859) box12112_25_gram624 box12112_25_gram901
private theorem box12112_25_gram623_checked : box12112_25_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram622_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram623_run box12112_25_gram623_left_eq box12112_25_gram623_right_eq box12112_25_gram624_checked box12112_25_gram901_checked

def box12112_25_gram1068 : Tree 12 := .split 0 0x0 2 8 (-117862767139859) box12112_25_gram1069 box12112_25_gram1090
private theorem box12112_25_gram1068_checked : box12112_25_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram622_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1068_run box12112_25_gram1068_left_eq box12112_25_gram1068_right_eq box12112_25_gram1069_checked box12112_25_gram1090_checked

def box12112_25_gram622 : Tree 12 := .split 0 0x0 3 6 (114137479812149) box12112_25_gram623 box12112_25_gram1068
private theorem box12112_25_gram622_checked : box12112_25_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram622_run box12112_25_gram622_left_eq box12112_25_gram622_right_eq box12112_25_gram623_checked box12112_25_gram1068_checked

def box12112_25_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (19684409695659) box12112_25_gram1 box12112_25_gram622
private theorem box12112_25_gram0_checked : box12112_25_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_start = true :=
  Tree.checkToFrom_split_eq box12112_25_gram0_run box12112_25_gram0_left_eq box12112_25_gram0_right_eq box12112_25_gram1_checked box12112_25_gram622_checked

def box12112_25 : CoherenceTree 12 := .box box12112_25_gram0

theorem box12112_25_checked : box12112_25.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (208405831975173, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (208405831975173, 208590549928640)) (t := box12112_25_gram0)
    box12112_25_start_eq box12112_25_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
