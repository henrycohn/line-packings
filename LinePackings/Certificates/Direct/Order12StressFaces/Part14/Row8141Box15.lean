module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram182
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.box8141_15_gram194

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8141_15_gram16 : Tree 12 := .split 11 0xb0628062607182b6b27676b190417240b19790717031 1 9 (115631168782545) box8141_15_gram17 box8141_15_gram26
private theorem box8141_15_gram16_checked : box8141_15_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram16_run box8141_15_gram16_left_eq box8141_15_gram16_right_eq box8141_15_gram17_checked box8141_15_gram26_checked

def box8141_15_gram10 : Tree 12 := .split 1 0x5194 1 7 (69676050053675) box8141_15_gram11 box8141_15_gram16
private theorem box8141_15_gram10_checked : box8141_15_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram10_run box8141_15_gram10_left_eq box8141_15_gram10_right_eq box8141_15_gram11_checked box8141_15_gram16_checked

def box8141_15_gram8 : Tree 12 := .split 6 0x80418174b173907340717031 1 9 (106166641845101) box8141_15_gram9 box8141_15_gram10
private theorem box8141_15_gram8_checked : box8141_15_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram8_run box8141_15_gram8_left_eq box8141_15_gram8_right_eq box8141_15_gram9_checked box8141_15_gram10_checked

def box8141_15_gram4 : Tree 12 := .split 2 0xb198b194 1 7 (56409490686984) box8141_15_gram5 box8141_15_gram8
private theorem box8141_15_gram4_checked : box8141_15_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram4_run box8141_15_gram4_left_eq box8141_15_gram4_right_eq box8141_15_gram5_checked box8141_15_gram8_checked

def box8141_15_gram2 : Tree 12 := .split 4 0x3210214040717031 1 9 (87237587970213) box8141_15_gram3 box8141_15_gram4
private theorem box8141_15_gram2_checked : box8141_15_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram2_run box8141_15_gram2_left_eq box8141_15_gram2_right_eq box8141_15_gram3_checked box8141_15_gram4_checked

def box8141_15_gram55 : Tree 12 := .split 57 0x76b9b19896b761948164b173964176b996b76194964176b996b76194964176b996b7619476b996b7964176b9b39896b76194986483646371964176b996b76194964176b9b09896b7619476b951b950b896b7b06176b996b76071634190418041403176b9b198b09780744391409196419031 1 7 (95548252440071) box8141_15_gram56 box8141_15_gram61
private theorem box8141_15_gram55_checked : box8141_15_gram55.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram55_run box8141_15_gram55_left_eq box8141_15_gram55_right_eq box8141_15_gram56_checked box8141_15_gram61_checked

def box8141_15_gram69 : Tree 12 := .split 18 0x619496b776b1b1946194836496b16371b47076b1b071b173b37051b850b8b07140717031 1 9 (110898905313823) box8141_15_gram70 box8141_15_gram73
private theorem box8141_15_gram69_checked : box8141_15_gram69.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram69_run box8141_15_gram69_left_eq box8141_15_gram69_right_eq box8141_15_gram70_checked box8141_15_gram73_checked

def box8141_15_gram68 : Tree 12 := .split 34 0xb1988164619496b776b996b7964176b996b7619476b996b7964176b996b7619476b996b7964176b9b09896b76194b06176b996b776b1607176b9b1988091964190419031 1 7 (89245430930218) box8141_15_gram69 box8141_15_gram80
private theorem box8141_15_gram68_checked : box8141_15_gram68.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram68_run box8141_15_gram68_left_eq box8141_15_gram68_right_eq box8141_15_gram69_checked box8141_15_gram80_checked

def box8141_15_gram67 : Tree 12 := .split 11 0xb0626071637096b776b1b19780747243437140717031 1 9 (115631168782545) box8141_15_gram68 box8141_15_gram85
private theorem box8141_15_gram67_checked : box8141_15_gram67.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram67_run box8141_15_gram67_left_eq box8141_15_gram67_right_eq box8141_15_gram68_checked box8141_15_gram85_checked

def box8141_15_gram66 : Tree 12 := .split 1 0x5194 1 7 (95548252440071) box8141_15_gram67 box8141_15_gram90
private theorem box8141_15_gram66_checked : box8141_15_gram66.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram66_run box8141_15_gram66_left_eq box8141_15_gram66_right_eq box8141_15_gram67_checked box8141_15_gram90_checked

def box8141_15_gram54 : Tree 12 := .split 6 0x321021408041437190717031 1 9 (106166641845101) box8141_15_gram55 box8141_15_gram66
private theorem box8141_15_gram54_checked : box8141_15_gram54.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram54_run box8141_15_gram54_left_eq box8141_15_gram54_right_eq box8141_15_gram55_checked box8141_15_gram66_checked

def box8141_15_gram53 : Tree 12 := .split 2 0xb198b194 1 7 (108153895459777) box8141_15_gram54 box8141_15_gram91
private theorem box8141_15_gram53_checked : box8141_15_gram53.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram53_run box8141_15_gram53_left_eq box8141_15_gram53_right_eq box8141_15_gram54_checked box8141_15_gram91_checked

def box8141_15_gram51 : Tree 12 := .split 8 0x96b776b996b776b996b776b996b78174 1 9 (87237587970213) box8141_15_gram52 box8141_15_gram53
private theorem box8141_15_gram51_checked : box8141_15_gram51.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram51_run box8141_15_gram51_left_eq box8141_15_gram51_right_eq box8141_15_gram52_checked box8141_15_gram53_checked

def box8141_15_gram1 : Tree 12 := .split 9 0x76b996b776b996b776b996b776b996b776b9 1 7 (82942609420366) box8141_15_gram2 box8141_15_gram51
private theorem box8141_15_gram1_checked : box8141_15_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram1_run box8141_15_gram1_left_eq box8141_15_gram1_right_eq box8141_15_gram2_checked box8141_15_gram51_checked

def box8141_15_gram95 : Tree 12 := .split 0 0x0 1 9 (144024749594877) box8141_15_gram96 box8141_15_gram107
private theorem box8141_15_gram95_checked : box8141_15_gram95.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram95_run box8141_15_gram95_left_eq box8141_15_gram95_right_eq box8141_15_gram96_checked box8141_15_gram107_checked

def box8141_15_gram134 : Tree 12 := .split 6 0xb0626071b19776b140717031 1 9 (134560222657433) box8141_15_gram135 box8141_15_gram142
private theorem box8141_15_gram134_checked : box8141_15_gram134.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram134_run box8141_15_gram134_left_eq box8141_15_gram134_right_eq box8141_15_gram135_checked box8141_15_gram142_checked

def box8141_15_gram133 : Tree 12 := .split 1 0xb194 1 7 (63949368937238) box8141_15_gram134 box8141_15_gram159
private theorem box8141_15_gram133_checked : box8141_15_gram133.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram132_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram133_run box8141_15_gram133_left_eq box8141_15_gram133_right_eq box8141_15_gram134_checked box8141_15_gram159_checked

def box8141_15_gram132 : Tree 12 := .split 6 0x8041b197b062607140717031 1 9 (144024749594877) box8141_15_gram133 box8141_15_gram182
private theorem box8141_15_gram132_checked : box8141_15_gram132.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram132_run box8141_15_gram132_left_eq box8141_15_gram132_right_eq box8141_15_gram133_checked box8141_15_gram182_checked

def box8141_15_gram94 : Tree 12 := .split 1 0x5194 1 7 (52591703276026) box8141_15_gram95 box8141_15_gram132
private theorem box8141_15_gram94_checked : box8141_15_gram94.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram94_run box8141_15_gram94_left_eq box8141_15_gram94_right_eq box8141_15_gram95_checked box8141_15_gram132_checked

def box8141_15_gram93 : Tree 12 := .split 5 0x76b996b776b996b776b9 1 9 (162953803469765) box8141_15_gram94 box8141_15_gram187
private theorem box8141_15_gram93_checked : box8141_15_gram93.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram93_run box8141_15_gram93_left_eq box8141_15_gram93_right_eq box8141_15_gram94_checked box8141_15_gram187_checked

def box8141_15_gram92 : Tree 12 := .split 0 0x0 1 7 (75307034598450) box8141_15_gram93 box8141_15_gram194
private theorem box8141_15_gram92_checked : box8141_15_gram92.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram92_run box8141_15_gram92_left_eq box8141_15_gram92_right_eq box8141_15_gram93_checked box8141_15_gram194_checked

def box8141_15_gram0 : Tree 12 := .split 12 0xb3988374402185ba87b985b9b49872949674a37491429042 1 9 (125095695719989) box8141_15_gram1 box8141_15_gram92
private theorem box8141_15_gram0_checked : box8141_15_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_start = true :=
  Tree.checkToFrom_split_eq box8141_15_gram0_run box8141_15_gram0_left_eq box8141_15_gram0_right_eq box8141_15_gram1_checked box8141_15_gram92_checked

def box8141_15 : CoherenceTree 12 := .box box8141_15_gram0

theorem box8141_15_checked : box8141_15.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box8141_15_gram0)
    box8141_15_start_eq box8141_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
