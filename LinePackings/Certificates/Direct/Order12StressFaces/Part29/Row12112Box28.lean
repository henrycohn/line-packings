module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram172
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram253
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram279
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram312
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram376
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram382
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram401
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram424
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram473
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram490
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram514
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram562
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram595
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram608
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram617
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram659
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram684
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram725
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram765
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram798
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram836
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram856
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram868
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram903
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram914
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram953
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram961
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram1008
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram1045
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram1049
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram1086
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram1089
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram1149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.box12112_28_gram1170

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_28_gram117 : Tree 12 := .split 7 0x8673726351635162653261326130 2 8 (-139632807724321) box12112_28_gram118 box12112_28_gram149
private theorem box12112_28_gram117_checked : box12112_28_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram95_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram117_run box12112_28_gram117_left_eq box12112_28_gram117_right_eq box12112_28_gram118_checked box12112_28_gram149_checked

def box12112_28_gram95 : Tree 12 := .split 2 0x60322130 3 6 (-49615230648674) box12112_28_gram96 box12112_28_gram117
private theorem box12112_28_gram95_checked : box12112_28_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram94_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram95_run box12112_28_gram95_left_eq box12112_28_gram95_right_eq box12112_28_gram96_checked box12112_28_gram117_checked

def box12112_28_gram94 : Tree 12 := .split 0 0x0 2 3 (53258921607695) box12112_28_gram95 box12112_28_gram172
private theorem box12112_28_gram94_checked : box12112_28_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram94_run box12112_28_gram94_left_eq box12112_28_gram94_right_eq box12112_28_gram95_checked box12112_28_gram172_checked

def box12112_28_gram78 : Tree 12 := .split 0 0x0 2 8 (-160304082424767) box12112_28_gram79 box12112_28_gram94
private theorem box12112_28_gram78_checked : box12112_28_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram77_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram78_run box12112_28_gram78_left_eq box12112_28_gram78_right_eq box12112_28_gram79_checked box12112_28_gram94_checked

def box12112_28_gram214 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram215 box12112_28_gram242
private theorem box12112_28_gram214_checked : box12112_28_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram214_run box12112_28_gram214_left_eq box12112_28_gram214_right_eq box12112_28_gram215_checked box12112_28_gram242_checked

def box12112_28_gram213 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-141507325715166) box12112_28_gram214 box12112_28_gram253
private theorem box12112_28_gram213_checked : box12112_28_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram213_run box12112_28_gram213_left_eq box12112_28_gram213_right_eq box12112_28_gram214_checked box12112_28_gram253_checked

def box12112_28_gram278 : Tree 12 := .split 4 0x5163516265326132 2 8 (-141507325715166) box12112_28_gram279 box12112_28_gram312
private theorem box12112_28_gram278_checked : box12112_28_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram278_run box12112_28_gram278_left_eq box12112_28_gram278_right_eq box12112_28_gram279_checked box12112_28_gram312_checked

def box12112_28_gram212 : Tree 12 := .split 1 0x2130 3 6 (-2567969841817) box12112_28_gram213 box12112_28_gram278
private theorem box12112_28_gram212_checked : box12112_28_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram212_run box12112_28_gram212_left_eq box12112_28_gram212_right_eq box12112_28_gram213_checked box12112_28_gram278_checked

def box12112_28_gram211 : Tree 12 := .split 0 0x0 2 3 (53258921607695) box12112_28_gram212 box12112_28_gram327
private theorem box12112_28_gram211_checked : box12112_28_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram211_run box12112_28_gram211_left_eq box12112_28_gram211_right_eq box12112_28_gram212_checked box12112_28_gram327_checked

def box12112_28_gram183 : Tree 12 := .split 1 0x6130 2 8 (-164053118406457) box12112_28_gram184 box12112_28_gram211
private theorem box12112_28_gram183_checked : box12112_28_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram183_run box12112_28_gram183_left_eq box12112_28_gram183_right_eq box12112_28_gram184_checked box12112_28_gram211_checked

def box12112_28_gram77 : Tree 12 := .split 1 0x6032 3 6 (-26091600245245) box12112_28_gram78 box12112_28_gram183
private theorem box12112_28_gram77_checked : box12112_28_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram77_run box12112_28_gram77_left_eq box12112_28_gram77_right_eq box12112_28_gram78_checked box12112_28_gram183_checked

def box12112_28_gram76 : Tree 12 := .split 1 0x3280 2 3 (77739480956680) box12112_28_gram77 box12112_28_gram376
private theorem box12112_28_gram76_checked : box12112_28_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram76_run box12112_28_gram76_left_eq box12112_28_gram76_right_eq box12112_28_gram77_checked box12112_28_gram376_checked

def box12112_28_gram381 : Tree 12 := .split 1 0x6032 3 6 (-49615230648674) box12112_28_gram382 box12112_28_gram401
private theorem box12112_28_gram381_checked : box12112_28_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram381_run box12112_28_gram381_left_eq box12112_28_gram381_right_eq box12112_28_gram382_checked box12112_28_gram401_checked

def box12112_28_gram380 : Tree 12 := .split 0 0x0 2 3 (60399702941129) box12112_28_gram381 box12112_28_gram424
private theorem box12112_28_gram380_checked : box12112_28_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram379_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram380_run box12112_28_gram380_left_eq box12112_28_gram380_right_eq box12112_28_gram381_checked box12112_28_gram424_checked

def box12112_28_gram379 : Tree 12 := .split 2 0xb2637263 2 8 (-73869947641293) box12112_28_gram380 box12112_28_gram473
private theorem box12112_28_gram379_checked : box12112_28_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram379_run box12112_28_gram379_left_eq box12112_28_gram379_right_eq box12112_28_gram380_checked box12112_28_gram473_checked

def box12112_28_gram561 : Tree 12 := .split 4 0x5120506365326032 2 8 (-96415740332584) box12112_28_gram562 box12112_28_gram595
private theorem box12112_28_gram561_checked : box12112_28_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram561_run box12112_28_gram561_left_eq box12112_28_gram561_right_eq box12112_28_gram562_checked box12112_28_gram595_checked

def box12112_28_gram513 : Tree 12 := .split 0 0x0 3 6 (-2567969841817) box12112_28_gram514 box12112_28_gram561
private theorem box12112_28_gram513_checked : box12112_28_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram489_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram513_run box12112_28_gram513_left_eq box12112_28_gram513_right_eq box12112_28_gram514_checked box12112_28_gram561_checked

def box12112_28_gram489 : Tree 12 := .split 0 0x0 2 3 (60399702941129) box12112_28_gram490 box12112_28_gram513
private theorem box12112_28_gram489_checked : box12112_28_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram488_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram489_run box12112_28_gram489_left_eq box12112_28_gram489_right_eq box12112_28_gram490_checked box12112_28_gram513_checked

def box12112_28_gram488 : Tree 12 := .split 2 0x65326130 2 8 (-73869947641293) box12112_28_gram489 box12112_28_gram608
private theorem box12112_28_gram488_checked : box12112_28_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram488_run box12112_28_gram488_left_eq box12112_28_gram488_right_eq box12112_28_gram489_checked box12112_28_gram608_checked

def box12112_28_gram378 : Tree 12 := .split 1 0x6032 3 6 (-26091600245245) box12112_28_gram379 box12112_28_gram488
private theorem box12112_28_gram378_checked : box12112_28_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram378_run box12112_28_gram378_left_eq box12112_28_gram378_right_eq box12112_28_gram379_checked box12112_28_gram488_checked

def box12112_28_gram377 : Tree 12 := .split 1 0x4285 2 3 (92021043623549) box12112_28_gram378 box12112_28_gram617
private theorem box12112_28_gram377_checked : box12112_28_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram377_run box12112_28_gram377_left_eq box12112_28_gram377_right_eq box12112_28_gram378_checked box12112_28_gram617_checked

def box12112_28_gram75 : Tree 12 := .split 0 0x0 2 8 (-118961533023875) box12112_28_gram76 box12112_28_gram377
private theorem box12112_28_gram75_checked : box12112_28_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram75_run box12112_28_gram75_left_eq box12112_28_gram75_right_eq box12112_28_gram76_checked box12112_28_gram377_checked

def box12112_28_gram1 : Tree 12 := .split 0 0x0 3 6 (-73138861052102) box12112_28_gram2 box12112_28_gram75
private theorem box12112_28_gram1_checked : box12112_28_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1_run box12112_28_gram1_left_eq box12112_28_gram1_right_eq box12112_28_gram2_checked box12112_28_gram75_checked

def box12112_28_gram683 : Tree 12 := .split 1 0x2130 3 6 (44479290965040) box12112_28_gram684 box12112_28_gram725
private theorem box12112_28_gram683_checked : box12112_28_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram682_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram683_run box12112_28_gram683_left_eq box12112_28_gram683_right_eq box12112_28_gram684_checked box12112_28_gram725_checked

def box12112_28_gram764 : Tree 12 := .split 2 0x42532130 3 6 (44479290965040) box12112_28_gram765 box12112_28_gram798
private theorem box12112_28_gram764_checked : box12112_28_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram682_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram764_run box12112_28_gram764_left_eq box12112_28_gram764_right_eq box12112_28_gram765_checked box12112_28_gram798_checked

def box12112_28_gram682 : Tree 12 := .split 0 0x0 2 3 (53258921607695) box12112_28_gram683 box12112_28_gram764
private theorem box12112_28_gram682_checked : box12112_28_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram658_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram682_run box12112_28_gram682_left_eq box12112_28_gram682_right_eq box12112_28_gram683_checked box12112_28_gram764_checked

def box12112_28_gram658 : Tree 12 := .split 2 0x61306032 2 8 (-164053118406457) box12112_28_gram659 box12112_28_gram682
private theorem box12112_28_gram658_checked : box12112_28_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram658_run box12112_28_gram658_left_eq box12112_28_gram658_right_eq box12112_28_gram659_checked box12112_28_gram682_checked

def box12112_28_gram867 : Tree 12 := .split 1 0x2130 3 6 (91526551771896) box12112_28_gram868 box12112_28_gram903
private theorem box12112_28_gram867_checked : box12112_28_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram855_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram867_run box12112_28_gram867_left_eq box12112_28_gram867_right_eq box12112_28_gram868_checked box12112_28_gram903_checked

def box12112_28_gram855 : Tree 12 := .split 1 0x6582 2 3 (53258921607695) box12112_28_gram856 box12112_28_gram867
private theorem box12112_28_gram855_checked : box12112_28_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram835_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram855_run box12112_28_gram855_left_eq box12112_28_gram855_right_eq box12112_28_gram856_checked box12112_28_gram867_checked

def box12112_28_gram835 : Tree 12 := .split 1 0x6130 2 8 (-164053118406457) box12112_28_gram836 box12112_28_gram855
private theorem box12112_28_gram835_checked : box12112_28_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram657_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram835_run box12112_28_gram835_left_eq box12112_28_gram835_right_eq box12112_28_gram836_checked box12112_28_gram855_checked

def box12112_28_gram657 : Tree 12 := .split 0 0x0 3 6 (68002921368468) box12112_28_gram658 box12112_28_gram835
private theorem box12112_28_gram657_checked : box12112_28_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram656_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram657_run box12112_28_gram657_left_eq box12112_28_gram657_right_eq box12112_28_gram658_checked box12112_28_gram835_checked

def box12112_28_gram656 : Tree 12 := .split 1 0x3280 2 3 (77739480956680) box12112_28_gram657 box12112_28_gram914
private theorem box12112_28_gram656_checked : box12112_28_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram655_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram656_run box12112_28_gram656_left_eq box12112_28_gram656_right_eq box12112_28_gram657_checked box12112_28_gram914_checked

def box12112_28_gram960 : Tree 12 := .split 0 0x0 3 6 (44479290965040) box12112_28_gram961 box12112_28_gram1008
private theorem box12112_28_gram960_checked : box12112_28_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram952_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram960_run box12112_28_gram960_left_eq box12112_28_gram960_right_eq box12112_28_gram961_checked box12112_28_gram1008_checked

def box12112_28_gram952 : Tree 12 := .split 0 0x0 2 3 (60485458353265) box12112_28_gram953 box12112_28_gram960
private theorem box12112_28_gram952_checked : box12112_28_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram951_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram952_run box12112_28_gram952_left_eq box12112_28_gram952_right_eq box12112_28_gram953_checked box12112_28_gram960_checked

def box12112_28_gram951 : Tree 12 := .split 2 0x61306032 2 8 (-73869947641293) box12112_28_gram952 box12112_28_gram1045
private theorem box12112_28_gram951_checked : box12112_28_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram950_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram951_run box12112_28_gram951_left_eq box12112_28_gram951_right_eq box12112_28_gram952_checked box12112_28_gram1045_checked

def box12112_28_gram1048 : Tree 12 := .split 2 0x61308673 2 8 (-73869947641293) box12112_28_gram1049 box12112_28_gram1086
private theorem box12112_28_gram1048_checked : box12112_28_gram1048.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram950_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1048_run box12112_28_gram1048_left_eq box12112_28_gram1048_right_eq box12112_28_gram1049_checked box12112_28_gram1086_checked

def box12112_28_gram950 : Tree 12 := .split 0 0x0 3 6 (68002921368468) box12112_28_gram951 box12112_28_gram1048
private theorem box12112_28_gram950_checked : box12112_28_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram949_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram950_run box12112_28_gram950_left_eq box12112_28_gram950_right_eq box12112_28_gram951_checked box12112_28_gram1048_checked

def box12112_28_gram949 : Tree 12 := .split 1 0x4285 2 3 (92192554447821) box12112_28_gram950 box12112_28_gram1089
private theorem box12112_28_gram949_checked : box12112_28_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram655_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram949_run box12112_28_gram949_left_eq box12112_28_gram949_right_eq box12112_28_gram950_checked box12112_28_gram1089_checked

def box12112_28_gram655 : Tree 12 := .split 0 0x0 2 8 (-118961533023875) box12112_28_gram656 box12112_28_gram949
private theorem box12112_28_gram655_checked : box12112_28_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram654_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram655_run box12112_28_gram655_left_eq box12112_28_gram655_right_eq box12112_28_gram656_checked box12112_28_gram949_checked

def box12112_28_gram1148 : Tree 12 := .split 0 0x0 2 8 (-118961533023875) box12112_28_gram1149 box12112_28_gram1170
private theorem box12112_28_gram1148_checked : box12112_28_gram1148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram654_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1148_run box12112_28_gram1148_left_eq box12112_28_gram1148_right_eq box12112_28_gram1149_checked box12112_28_gram1170_checked

def box12112_28_gram654 : Tree 12 := .split 0 0x0 3 6 (115050182175325) box12112_28_gram655 box12112_28_gram1148
private theorem box12112_28_gram654_checked : box12112_28_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram654_run box12112_28_gram654_left_eq box12112_28_gram654_right_eq box12112_28_gram655_checked box12112_28_gram1148_checked

def box12112_28_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (20955660561612) box12112_28_gram1 box12112_28_gram654
private theorem box12112_28_gram0_checked : box12112_28_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_start = true :=
  Tree.checkToFrom_split_eq box12112_28_gram0_run box12112_28_gram0_left_eq box12112_28_gram0_right_eq box12112_28_gram1_checked box12112_28_gram654_checked

def box12112_28 : CoherenceTree 12 := .box box12112_28_gram0

theorem box12112_28_checked : box12112_28.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (208959985835573, 209144703789039) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209144703789039)) (t := box12112_28_gram0)
    box12112_28_start_eq box12112_28_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
