module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram253
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram279
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram308
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram323
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram372
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram377
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram416
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram465
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram476
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram498
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram545
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram588
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram591
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram631
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram662
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram703
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram737
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram770
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram808
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram828
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram839
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram886
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram925
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram931
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram976
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram1007
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram1010
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram1047
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram1109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.box12112_27_gram1130

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_27_gram113 : Tree 12 := .split 7 0x8673726351635162653261326130 2 8 (-139623965299868) box12112_27_gram114 box12112_27_gram145
private theorem box12112_27_gram113_checked : box12112_27_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram93_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram113_run box12112_27_gram113_left_eq box12112_27_gram113_right_eq box12112_27_gram114_checked box12112_27_gram145_checked

def box12112_27_gram93 : Tree 12 := .split 2 0x60322130 3 6 (-50130100256815) box12112_27_gram94 box12112_27_gram113
private theorem box12112_27_gram93_checked : box12112_27_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram93_run box12112_27_gram93_left_eq box12112_27_gram93_right_eq box12112_27_gram94_checked box12112_27_gram113_checked

def box12112_27_gram92 : Tree 12 := .split 0 0x0 2 3 (52992912359656) box12112_27_gram93 box12112_27_gram166
private theorem box12112_27_gram92_checked : box12112_27_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram92_run box12112_27_gram92_left_eq box12112_27_gram92_right_eq box12112_27_gram93_checked box12112_27_gram166_checked

def box12112_27_gram76 : Tree 12 := .split 0 0x0 2 8 (-160652895312846) box12112_27_gram77 box12112_27_gram92
private theorem box12112_27_gram76_checked : box12112_27_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram76_run box12112_27_gram76_left_eq box12112_27_gram76_right_eq box12112_27_gram77_checked box12112_27_gram92_checked

def box12112_27_gram213 : Tree 12 := .split 5 0x76838652863265322130 3 6 (-14799633971490) box12112_27_gram214 box12112_27_gram229
private theorem box12112_27_gram213_checked : box12112_27_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram213_run box12112_27_gram213_left_eq box12112_27_gram213_right_eq box12112_27_gram214_checked box12112_27_gram229_checked

def box12112_27_gram212 : Tree 12 := .split 1 0xa285 2 3 (40611498548930) box12112_27_gram213 box12112_27_gram242
private theorem box12112_27_gram212_checked : box12112_27_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram212_run box12112_27_gram212_left_eq box12112_27_gram212_right_eq box12112_27_gram213_checked box12112_27_gram242_checked

def box12112_27_gram211 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-141186272924060) box12112_27_gram212 box12112_27_gram253
private theorem box12112_27_gram211_checked : box12112_27_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram211_run box12112_27_gram211_left_eq box12112_27_gram211_right_eq box12112_27_gram212_checked box12112_27_gram253_checked

def box12112_27_gram278 : Tree 12 := .split 4 0x5163516265326132 2 8 (-141186272924060) box12112_27_gram279 box12112_27_gram308
private theorem box12112_27_gram278_checked : box12112_27_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram210_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram278_run box12112_27_gram278_left_eq box12112_27_gram278_right_eq box12112_27_gram279_checked box12112_27_gram308_checked

def box12112_27_gram210 : Tree 12 := .split 1 0x2130 3 6 (-3022811876381) box12112_27_gram211 box12112_27_gram278
private theorem box12112_27_gram210_checked : box12112_27_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram210_run box12112_27_gram210_left_eq box12112_27_gram210_right_eq box12112_27_gram211_checked box12112_27_gram278_checked

def box12112_27_gram209 : Tree 12 := .split 0 0x0 2 3 (52992912359656) box12112_27_gram210 box12112_27_gram323
private theorem box12112_27_gram209_checked : box12112_27_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram209_run box12112_27_gram209_left_eq box12112_27_gram209_right_eq box12112_27_gram210_checked box12112_27_gram323_checked

def box12112_27_gram177 : Tree 12 := .split 1 0x6130 2 8 (-163777510561231) box12112_27_gram178 box12112_27_gram209
private theorem box12112_27_gram177_checked : box12112_27_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram177_run box12112_27_gram177_left_eq box12112_27_gram177_right_eq box12112_27_gram178_checked box12112_27_gram209_checked

def box12112_27_gram75 : Tree 12 := .split 1 0x6032 3 6 (-26576456066598) box12112_27_gram76 box12112_27_gram177
private theorem box12112_27_gram75_checked : box12112_27_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram74_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram75_run box12112_27_gram75_left_eq box12112_27_gram75_right_eq box12112_27_gram76_checked box12112_27_gram177_checked

def box12112_27_gram74 : Tree 12 := .split 1 0x3280 2 3 (77755739981108) box12112_27_gram75 box12112_27_gram372
private theorem box12112_27_gram74_checked : box12112_27_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram73_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram74_run box12112_27_gram74_left_eq box12112_27_gram74_right_eq box12112_27_gram75_checked box12112_27_gram372_checked

def box12112_27_gram376 : Tree 12 := .split 0 0x0 2 3 (59919929878511) box12112_27_gram377 box12112_27_gram416
private theorem box12112_27_gram376_checked : box12112_27_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram376_run box12112_27_gram376_left_eq box12112_27_gram376_right_eq box12112_27_gram377_checked box12112_27_gram416_checked

def box12112_27_gram375 : Tree 12 := .split 2 0xb2637263 2 8 (-73412560012547) box12112_27_gram376 box12112_27_gram465
private theorem box12112_27_gram375_checked : box12112_27_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram374_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram375_run box12112_27_gram375_left_eq box12112_27_gram375_right_eq box12112_27_gram376_checked box12112_27_gram465_checked

def box12112_27_gram497 : Tree 12 := .split 2 0x61306032 3 6 (-3022811876381) box12112_27_gram498 box12112_27_gram545
private theorem box12112_27_gram497_checked : box12112_27_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram475_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram497_run box12112_27_gram497_left_eq box12112_27_gram497_right_eq box12112_27_gram498_checked box12112_27_gram545_checked

def box12112_27_gram475 : Tree 12 := .split 0 0x0 2 3 (59919929878511) box12112_27_gram476 box12112_27_gram497
private theorem box12112_27_gram475_checked : box12112_27_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram475_run box12112_27_gram475_left_eq box12112_27_gram475_right_eq box12112_27_gram476_checked box12112_27_gram497_checked

def box12112_27_gram474 : Tree 12 := .split 1 0x6130 2 8 (-73412560012547) box12112_27_gram475 box12112_27_gram588
private theorem box12112_27_gram474_checked : box12112_27_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram474_run box12112_27_gram474_left_eq box12112_27_gram474_right_eq box12112_27_gram475_checked box12112_27_gram588_checked

def box12112_27_gram374 : Tree 12 := .split 1 0x6032 3 6 (-26576456066598) box12112_27_gram375 box12112_27_gram474
private theorem box12112_27_gram374_checked : box12112_27_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram373_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram374_run box12112_27_gram374_left_eq box12112_27_gram374_right_eq box12112_27_gram375_checked box12112_27_gram474_checked

def box12112_27_gram373 : Tree 12 := .split 1 0x4285 2 3 (91609775018819) box12112_27_gram374 box12112_27_gram591
private theorem box12112_27_gram373_checked : box12112_27_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram373_run box12112_27_gram373_left_eq box12112_27_gram373_right_eq box12112_27_gram374_checked box12112_27_gram591_checked

def box12112_27_gram73 : Tree 12 := .split 0 0x0 2 8 (-118595035286889) box12112_27_gram74 box12112_27_gram373
private theorem box12112_27_gram73_checked : box12112_27_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram73_run box12112_27_gram73_left_eq box12112_27_gram73_right_eq box12112_27_gram74_checked box12112_27_gram373_checked

def box12112_27_gram1 : Tree 12 := .split 0 0x0 3 6 (-73683744447032) box12112_27_gram2 box12112_27_gram73
private theorem box12112_27_gram1_checked : box12112_27_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1_run box12112_27_gram1_left_eq box12112_27_gram1_right_eq box12112_27_gram2_checked box12112_27_gram73_checked

def box12112_27_gram661 : Tree 12 := .split 1 0x2130 3 6 (44084476504053) box12112_27_gram662 box12112_27_gram703
private theorem box12112_27_gram661_checked : box12112_27_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram660_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram661_run box12112_27_gram661_left_eq box12112_27_gram661_right_eq box12112_27_gram662_checked box12112_27_gram703_checked

def box12112_27_gram736 : Tree 12 := .split 3 0x728342532130 3 6 (44084476504053) box12112_27_gram737 box12112_27_gram770
private theorem box12112_27_gram736_checked : box12112_27_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram660_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram736_run box12112_27_gram736_left_eq box12112_27_gram736_right_eq box12112_27_gram737_checked box12112_27_gram770_checked

def box12112_27_gram660 : Tree 12 := .split 0 0x0 2 3 (52992912359656) box12112_27_gram661 box12112_27_gram736
private theorem box12112_27_gram660_checked : box12112_27_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram630_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram660_run box12112_27_gram660_left_eq box12112_27_gram660_right_eq box12112_27_gram661_checked box12112_27_gram736_checked

def box12112_27_gram630 : Tree 12 := .split 2 0x61306032 2 8 (-163777510561231) box12112_27_gram631 box12112_27_gram660
private theorem box12112_27_gram630_checked : box12112_27_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram629_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram630_run box12112_27_gram630_left_eq box12112_27_gram630_right_eq box12112_27_gram631_checked box12112_27_gram660_checked

def box12112_27_gram827 : Tree 12 := .split 1 0x6582 2 3 (52992912359656) box12112_27_gram828 box12112_27_gram839
private theorem box12112_27_gram827_checked : box12112_27_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram807_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram827_run box12112_27_gram827_left_eq box12112_27_gram827_right_eq box12112_27_gram828_checked box12112_27_gram839_checked

def box12112_27_gram807 : Tree 12 := .split 1 0x6130 2 8 (-163777510561231) box12112_27_gram808 box12112_27_gram827
private theorem box12112_27_gram807_checked : box12112_27_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram629_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram807_run box12112_27_gram807_left_eq box12112_27_gram807_right_eq box12112_27_gram808_checked box12112_27_gram827_checked

def box12112_27_gram629 : Tree 12 := .split 0 0x0 3 6 (67638120694270) box12112_27_gram630 box12112_27_gram807
private theorem box12112_27_gram629_checked : box12112_27_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram629_run box12112_27_gram629_left_eq box12112_27_gram629_right_eq box12112_27_gram630_checked box12112_27_gram807_checked

def box12112_27_gram628 : Tree 12 := .split 1 0x3280 2 3 (77755739981108) box12112_27_gram629 box12112_27_gram886
private theorem box12112_27_gram628_checked : box12112_27_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram627_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram628_run box12112_27_gram628_left_eq box12112_27_gram628_right_eq box12112_27_gram629_checked box12112_27_gram886_checked

def box12112_27_gram930 : Tree 12 := .split 0 0x0 3 6 (44084476504053) box12112_27_gram931 box12112_27_gram976
private theorem box12112_27_gram930_checked : box12112_27_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram924_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram930_run box12112_27_gram930_left_eq box12112_27_gram930_right_eq box12112_27_gram931_checked box12112_27_gram976_checked

def box12112_27_gram924 : Tree 12 := .split 0 0x0 2 3 (60005562759987) box12112_27_gram925 box12112_27_gram930
private theorem box12112_27_gram924_checked : box12112_27_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram923_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram924_run box12112_27_gram924_left_eq box12112_27_gram924_right_eq box12112_27_gram925_checked box12112_27_gram930_checked

def box12112_27_gram923 : Tree 12 := .split 2 0x61306032 2 8 (-73412560012547) box12112_27_gram924 box12112_27_gram1007
private theorem box12112_27_gram923_checked : box12112_27_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram922_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram923_run box12112_27_gram923_left_eq box12112_27_gram923_right_eq box12112_27_gram924_checked box12112_27_gram1007_checked

def box12112_27_gram922 : Tree 12 := .split 0 0x0 3 6 (67638120694270) box12112_27_gram923 box12112_27_gram1010
private theorem box12112_27_gram922_checked : box12112_27_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram921_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram922_run box12112_27_gram922_left_eq box12112_27_gram922_right_eq box12112_27_gram923_checked box12112_27_gram1010_checked

def box12112_27_gram921 : Tree 12 := .split 1 0x4285 2 3 (91781040781771) box12112_27_gram922 box12112_27_gram1047
private theorem box12112_27_gram921_checked : box12112_27_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram921_run box12112_27_gram921_left_eq box12112_27_gram921_right_eq box12112_27_gram922_checked box12112_27_gram1047_checked

def box12112_27_gram627 : Tree 12 := .split 0 0x0 2 8 (-118595035286889) box12112_27_gram628 box12112_27_gram921
private theorem box12112_27_gram627_checked : box12112_27_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram626_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram627_run box12112_27_gram627_left_eq box12112_27_gram627_right_eq box12112_27_gram628_checked box12112_27_gram921_checked

def box12112_27_gram1108 : Tree 12 := .split 0 0x0 2 8 (-118595035286889) box12112_27_gram1109 box12112_27_gram1130
private theorem box12112_27_gram1108_checked : box12112_27_gram1108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram626_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1108_run box12112_27_gram1108_left_eq box12112_27_gram1108_right_eq box12112_27_gram1109_checked box12112_27_gram1130_checked

def box12112_27_gram626 : Tree 12 := .split 0 0x0 3 6 (114745409074704) box12112_27_gram627 box12112_27_gram1108
private theorem box12112_27_gram626_checked : box12112_27_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram626_run box12112_27_gram626_left_eq box12112_27_gram626_right_eq box12112_27_gram627_checked box12112_27_gram1108_checked

def box12112_27_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (20530832313836) box12112_27_gram1 box12112_27_gram626
private theorem box12112_27_gram0_checked : box12112_27_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_start = true :=
  Tree.checkToFrom_split_eq box12112_27_gram0_run box12112_27_gram0_left_eq box12112_27_gram0_right_eq box12112_27_gram1_checked box12112_27_gram626_checked

def box12112_27 : CoherenceTree 12 := .box box12112_27_gram0

theorem box12112_27_checked : box12112_27.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (208775267882106, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (208775267882106, 208959985835573)) (t := box12112_27_gram0)
    box12112_27_start_eq box12112_27_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
