module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram172
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram220
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram234
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram253
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram259
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram266
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram269
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram278
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram286
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram293
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.box30493_14_gram298

/-! # Gram checks for row 30493 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_14_gram23 : Tree 12 := .split 5 0xb4505471745375325032 2 3 (79119122786178) box30493_14_gram24 box30493_14_gram29
private theorem box30493_14_gram23_checked : box30493_14_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram23_run box30493_14_gram23_left_eq box30493_14_gram23_right_eq box30493_14_gram24_checked box30493_14_gram29_checked

def box30493_14_gram17 : Tree 12 := .split 14 0x74304031439242319031431054937531872071203120215395327032 3 5 (-113411671391740) box30493_14_gram18 box30493_14_gram23
private theorem box30493_14_gram17_checked : box30493_14_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram17_run box30493_14_gram17_left_eq box30493_14_gram17_right_eq box30493_14_gram18_checked box30493_14_gram23_checked

def box30493_14_gram13 : Tree 12 := .split 4 0xb360b07521535032 2 3 (74542690010954) box30493_14_gram14 box30493_14_gram17
private theorem box30493_14_gram13_checked : box30493_14_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram13_run box30493_14_gram13_left_eq box30493_14_gram13_right_eq box30493_14_gram14_checked box30493_14_gram17_checked

def box30493_14_gram36 : Tree 12 := .split 0 0x0 3 5 (-102127230174003) box30493_14_gram37 box30493_14_gram48
private theorem box30493_14_gram36_checked : box30493_14_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram36_run box30493_14_gram36_left_eq box30493_14_gram36_right_eq box30493_14_gram37_checked box30493_14_gram48_checked

def box30493_14_gram32 : Tree 12 := .split 1 0x8720 2 3 (74542690010954) box30493_14_gram33 box30493_14_gram36
private theorem box30493_14_gram32_checked : box30493_14_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram32_run box30493_14_gram32_left_eq box30493_14_gram32_right_eq box30493_14_gram33_checked box30493_14_gram36_checked

def box30493_14_gram12 : Tree 12 := .split 1 0x7032 3 5 (-107769450782871) box30493_14_gram13 box30493_14_gram32
private theorem box30493_14_gram12_checked : box30493_14_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram12_run box30493_14_gram12_left_eq box30493_14_gram12_right_eq box30493_14_gram13_checked box30493_14_gram32_checked

def box30493_14_gram65 : Tree 12 := .split 0 0x0 2 3 (92848421111852) box30493_14_gram66 box30493_14_gram77
private theorem box30493_14_gram65_checked : box30493_14_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram65_run box30493_14_gram65_left_eq box30493_14_gram65_right_eq box30493_14_gram66_checked box30493_14_gram77_checked

def box30493_14_gram57 : Tree 12 := .split 3 0x215398329532 3 5 (-107769450782871) box30493_14_gram58 box30493_14_gram65
private theorem box30493_14_gram57_checked : box30493_14_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram57_run box30493_14_gram57_left_eq box30493_14_gram57_right_eq box30493_14_gram58_checked box30493_14_gram65_checked

def box30493_14_gram11 : Tree 12 := .split 0 0x0 2 3 (83695555561403) box30493_14_gram12 box30493_14_gram57
private theorem box30493_14_gram11_checked : box30493_14_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram11_run box30493_14_gram11_left_eq box30493_14_gram11_right_eq box30493_14_gram12_checked box30493_14_gram57_checked

def box30493_14_gram84 : Tree 12 := .split 0 0x0 2 3 (74542690010954) box30493_14_gram85 box30493_14_gram88
private theorem box30493_14_gram84_checked : box30493_14_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram84_run box30493_14_gram84_left_eq box30493_14_gram84_right_eq box30493_14_gram85_checked box30493_14_gram88_checked

def box30493_14_gram103 : Tree 12 := .split 0 0x0 2 3 (74542690010954) box30493_14_gram104 box30493_14_gram107
private theorem box30493_14_gram103_checked : box30493_14_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram103_run box30493_14_gram103_left_eq box30493_14_gram103_right_eq box30493_14_gram104_checked box30493_14_gram107_checked

def box30493_14_gram83 : Tree 12 := .split 2 0x87207032 3 5 (-85200568347397) box30493_14_gram84 box30493_14_gram103
private theorem box30493_14_gram83_checked : box30493_14_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram83_run box30493_14_gram83_left_eq box30493_14_gram83_right_eq box30493_14_gram84_checked box30493_14_gram103_checked

def box30493_14_gram119 : Tree 12 := .split 0 0x0 2 3 (92848421111852) box30493_14_gram120 box30493_14_gram135
private theorem box30493_14_gram119_checked : box30493_14_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram119_run box30493_14_gram119_left_eq box30493_14_gram119_right_eq box30493_14_gram120_checked box30493_14_gram135_checked

def box30493_14_gram144 : Tree 12 := .split 2 0x87208253 2 3 (92848421111852) box30493_14_gram145 box30493_14_gram160
private theorem box30493_14_gram144_checked : box30493_14_gram144.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram118_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram144_run box30493_14_gram144_left_eq box30493_14_gram144_right_eq box30493_14_gram145_checked box30493_14_gram160_checked

def box30493_14_gram118 : Tree 12 := .split 2 0x95327032 3 5 (-85200568347397) box30493_14_gram119 box30493_14_gram144
private theorem box30493_14_gram118_checked : box30493_14_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram82_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram118_run box30493_14_gram118_left_eq box30493_14_gram118_right_eq box30493_14_gram119_checked box30493_14_gram144_checked

def box30493_14_gram82 : Tree 12 := .split 0 0x0 2 3 (83695555561403) box30493_14_gram83 box30493_14_gram118
private theorem box30493_14_gram82_checked : box30493_14_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram82_run box30493_14_gram82_left_eq box30493_14_gram82_right_eq box30493_14_gram83_checked box30493_14_gram118_checked

def box30493_14_gram10 : Tree 12 := .split 0 0x0 3 5 (-96485009565134) box30493_14_gram11 box30493_14_gram82
private theorem box30493_14_gram10_checked : box30493_14_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram10_run box30493_14_gram10_left_eq box30493_14_gram10_right_eq box30493_14_gram11_checked box30493_14_gram82_checked

def box30493_14_gram8 : Tree 12 := .split 0 0x0 2 3 (65389824460505) box30493_14_gram9 box30493_14_gram10
private theorem box30493_14_gram8_checked : box30493_14_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram8_run box30493_14_gram8_left_eq box30493_14_gram8_right_eq box30493_14_gram9_checked box30493_14_gram10_checked

def box30493_14_gram176 : Tree 12 := .split 5 0x87658653765363527532 2 3 (74542690010954) box30493_14_gram177 box30493_14_gram178
private theorem box30493_14_gram176_checked : box30493_14_gram176.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram175_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram176_run box30493_14_gram176_left_eq box30493_14_gram176_right_eq box30493_14_gram177_checked box30493_14_gram178_checked

def box30493_14_gram175 : Tree 12 := .split 2 0x50737032 3 5 (-62631685911922) box30493_14_gram176 box30493_14_gram185
private theorem box30493_14_gram175_checked : box30493_14_gram175.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram174_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram175_run box30493_14_gram175_left_eq box30493_14_gram175_right_eq box30493_14_gram176_checked box30493_14_gram185_checked

def box30493_14_gram193 : Tree 12 := .split 4 0x8032872082532153 2 3 (92848421111852) box30493_14_gram194 box30493_14_gram201
private theorem box30493_14_gram193_checked : box30493_14_gram193.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram192_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram193_run box30493_14_gram193_left_eq box30493_14_gram193_right_eq box30493_14_gram194_checked box30493_14_gram201_checked

def box30493_14_gram192 : Tree 12 := .split 0 0x0 3 5 (-62631685911922) box30493_14_gram193 box30493_14_gram208
private theorem box30493_14_gram192_checked : box30493_14_gram192.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram174_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram192_run box30493_14_gram192_left_eq box30493_14_gram192_right_eq box30493_14_gram193_checked box30493_14_gram208_checked

def box30493_14_gram174 : Tree 12 := .split 0 0x0 2 3 (83695555561403) box30493_14_gram175 box30493_14_gram192
private theorem box30493_14_gram174_checked : box30493_14_gram174.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram173_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram174_run box30493_14_gram174_left_eq box30493_14_gram174_right_eq box30493_14_gram175_checked box30493_14_gram192_checked

def box30493_14_gram219 : Tree 12 := .split 1 0x5073 2 3 (83695555561403) box30493_14_gram220 box30493_14_gram223
private theorem box30493_14_gram219_checked : box30493_14_gram219.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram173_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram219_run box30493_14_gram219_left_eq box30493_14_gram219_right_eq box30493_14_gram220_checked box30493_14_gram223_checked

def box30493_14_gram173 : Tree 12 := .split 1 0x7032 3 5 (-51347244694185) box30493_14_gram174 box30493_14_gram219
private theorem box30493_14_gram173_checked : box30493_14_gram173.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram171_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram173_run box30493_14_gram173_left_eq box30493_14_gram173_right_eq box30493_14_gram174_checked box30493_14_gram219_checked

def box30493_14_gram171 : Tree 12 := .split 0 0x0 2 3 (65389824460505) box30493_14_gram172 box30493_14_gram173
private theorem box30493_14_gram171_checked : box30493_14_gram171.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram171_run box30493_14_gram171_left_eq box30493_14_gram171_right_eq box30493_14_gram172_checked box30493_14_gram173_checked

def box30493_14_gram7 : Tree 12 := .split 0 0x0 3 5 (-73916127129659) box30493_14_gram8 box30493_14_gram171
private theorem box30493_14_gram7_checked : box30493_14_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram7_run box30493_14_gram7_left_eq box30493_14_gram7_right_eq box30493_14_gram8_checked box30493_14_gram171_checked

def box30493_14_gram236 : Tree 12 := .split 2 0x71207032 3 5 (-85200568347397) box30493_14_gram237 box30493_14_gram242
private theorem box30493_14_gram236_checked : box30493_14_gram236.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram235_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram236_run box30493_14_gram236_left_eq box30493_14_gram236_right_eq box30493_14_gram237_checked box30493_14_gram242_checked

def box30493_14_gram235 : Tree 12 := .split 5 0x43924253439242533265 2 3 (115678600381597) box30493_14_gram236 box30493_14_gram253
private theorem box30493_14_gram235_checked : box30493_14_gram235.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram233_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram235_run box30493_14_gram235_left_eq box30493_14_gram235_right_eq box30493_14_gram236_checked box30493_14_gram253_checked

def box30493_14_gram233 : Tree 12 := .split 4 0xb361312032652153 3 5 (-96485009565134) box30493_14_gram234 box30493_14_gram235
private theorem box30493_14_gram233_checked : box30493_14_gram233.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram232_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram233_run box30493_14_gram233_left_eq box30493_14_gram233_right_eq box30493_14_gram234_checked box30493_14_gram235_checked

def box30493_14_gram258 : Tree 12 := .split 11 0x21533120215381603120865321536352605295325032 2 3 (109346213720205) box30493_14_gram259 box30493_14_gram266
private theorem box30493_14_gram258_checked : box30493_14_gram258.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram257_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram258_run box30493_14_gram258_left_eq box30493_14_gram258_right_eq box30493_14_gram259_checked box30493_14_gram266_checked

def box30493_14_gram257 : Tree 12 := .split 2 0x50737032 3 5 (-62631685911922) box30493_14_gram258 box30493_14_gram269
private theorem box30493_14_gram257_checked : box30493_14_gram257.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram256_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram257_run box30493_14_gram257_left_eq box30493_14_gram257_right_eq box30493_14_gram258_checked box30493_14_gram269_checked

def box30493_14_gram256 : Tree 12 := .split 1 0x9532 2 3 (116691140778109) box30493_14_gram257 box30493_14_gram278
private theorem box30493_14_gram256_checked : box30493_14_gram256.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram255_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram256_run box30493_14_gram256_left_eq box30493_14_gram256_right_eq box30493_14_gram257_checked box30493_14_gram278_checked

def box30493_14_gram285 : Tree 12 := .split 1 0x5073 2 3 (116691140778109) box30493_14_gram286 box30493_14_gram293
private theorem box30493_14_gram285_checked : box30493_14_gram285.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram255_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram285_run box30493_14_gram285_left_eq box30493_14_gram285_right_eq box30493_14_gram286_checked box30493_14_gram293_checked

def box30493_14_gram255 : Tree 12 := .split 1 0x7032 3 5 (-51347244694185) box30493_14_gram256 box30493_14_gram285
private theorem box30493_14_gram255_checked : box30493_14_gram255.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram254_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram255_run box30493_14_gram255_left_eq box30493_14_gram255_right_eq box30493_14_gram256_checked box30493_14_gram285_checked

def box30493_14_gram254 : Tree 12 := .split 0 0x0 2 3 (131380994893917) box30493_14_gram255 box30493_14_gram298
private theorem box30493_14_gram254_checked : box30493_14_gram254.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram232_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram254_run box30493_14_gram254_left_eq box30493_14_gram254_right_eq box30493_14_gram255_checked box30493_14_gram298_checked

def box30493_14_gram232 : Tree 12 := .split 2 0xb2639832 3 5 (-73916127129659) box30493_14_gram233 box30493_14_gram254
private theorem box30493_14_gram232_checked : box30493_14_gram232.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram232_run box30493_14_gram232_left_eq box30493_14_gram232_right_eq box30493_14_gram233_checked box30493_14_gram254_checked

def box30493_14_gram6 : Tree 12 := .split 0 0x0 2 3 (102001286662301) box30493_14_gram7 box30493_14_gram232
private theorem box30493_14_gram6_checked : box30493_14_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram6_run box30493_14_gram6_left_eq box30493_14_gram6_right_eq box30493_14_gram7_checked box30493_14_gram232_checked

def box30493_14_gram0 : Tree 12 := .split 2 0xb1655061 3 5 (-119053892000608) box30493_14_gram1 box30493_14_gram6
private theorem box30493_14_gram0_checked : box30493_14_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_start = true :=
  Tree.checkToFrom_split_eq box30493_14_gram0_run box30493_14_gram0_left_eq box30493_14_gram0_right_eq box30493_14_gram1_checked box30493_14_gram6_checked

def box30493_14 : CoherenceTree 12 := .box box30493_14_gram0

theorem box30493_14_checked : box30493_14.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30493_14_gram0)
    box30493_14_start_eq box30493_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
