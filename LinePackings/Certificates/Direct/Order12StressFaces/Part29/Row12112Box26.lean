module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram172
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram222
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram287
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram316
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram331
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram385
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram420
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram469
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram480
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram502
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram547
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram590
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram593
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram633
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram666
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram707
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram739
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram772
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram808
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram830
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram842
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram877
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram886
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram925
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram931
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram974
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram1001
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram1004
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram1039
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.box12112_26_gram1100

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_26_gram121 : Tree 12 := .split 6 0x726351635162653261326130 2 8 (-139614498362666) box12112_26_gram122 box12112_26_gram153
private theorem box12112_26_gram121_checked : box12112_26_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram101_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram121_run box12112_26_gram121_left_eq box12112_26_gram121_right_eq box12112_26_gram122_checked box12112_26_gram153_checked

def box12112_26_gram101 : Tree 12 := .split 2 0x60322130 3 6 (-50643487233730) box12112_26_gram102 box12112_26_gram121
private theorem box12112_26_gram101_checked : box12112_26_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram100_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram101_run box12112_26_gram101_left_eq box12112_26_gram101_right_eq box12112_26_gram102_checked box12112_26_gram121_checked

def box12112_26_gram100 : Tree 12 := .split 0 0x0 2 3 (52725531689847) box12112_26_gram101 box12112_26_gram172
private theorem box12112_26_gram100_checked : box12112_26_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram84_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram100_run box12112_26_gram100_left_eq box12112_26_gram100_right_eq box12112_26_gram101_checked box12112_26_gram172_checked

def box12112_26_gram84 : Tree 12 := .split 0 0x0 2 8 (-161000216733114) box12112_26_gram85 box12112_26_gram100
private theorem box12112_26_gram84_checked : box12112_26_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram83_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram84_run box12112_26_gram84_left_eq box12112_26_gram84_right_eq box12112_26_gram85_checked box12112_26_gram100_checked

def box12112_26_gram221 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-140865401964690) box12112_26_gram222 box12112_26_gram263
private theorem box12112_26_gram221_checked : box12112_26_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram221_run box12112_26_gram221_left_eq box12112_26_gram221_right_eq box12112_26_gram222_checked box12112_26_gram263_checked

def box12112_26_gram286 : Tree 12 := .split 4 0x5163516265326132 2 8 (-140865401964690) box12112_26_gram287 box12112_26_gram316
private theorem box12112_26_gram286_checked : box12112_26_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram220_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram286_run box12112_26_gram286_left_eq box12112_26_gram286_right_eq box12112_26_gram287_checked box12112_26_gram316_checked

def box12112_26_gram220 : Tree 12 := .split 1 0x2130 3 6 (-3476440849032) box12112_26_gram221 box12112_26_gram286
private theorem box12112_26_gram220_checked : box12112_26_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram220_run box12112_26_gram220_left_eq box12112_26_gram220_right_eq box12112_26_gram221_checked box12112_26_gram286_checked

def box12112_26_gram219 : Tree 12 := .split 0 0x0 2 3 (52725531689847) box12112_26_gram220 box12112_26_gram331
private theorem box12112_26_gram219_checked : box12112_26_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram219_run box12112_26_gram219_left_eq box12112_26_gram219_right_eq box12112_26_gram220_checked box12112_26_gram331_checked

def box12112_26_gram183 : Tree 12 := .split 1 0x6130 2 8 (-163502023937162) box12112_26_gram184 box12112_26_gram219
private theorem box12112_26_gram183_checked : box12112_26_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram83_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram183_run box12112_26_gram183_left_eq box12112_26_gram183_right_eq box12112_26_gram184_checked box12112_26_gram219_checked

def box12112_26_gram83 : Tree 12 := .split 1 0x6032 3 6 (-27059964041381) box12112_26_gram84 box12112_26_gram183
private theorem box12112_26_gram83_checked : box12112_26_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram83_run box12112_26_gram83_left_eq box12112_26_gram83_right_eq box12112_26_gram84_checked box12112_26_gram183_checked

def box12112_26_gram82 : Tree 12 := .split 1 0x3280 2 3 (77768771277367) box12112_26_gram83 box12112_26_gram380
private theorem box12112_26_gram82_checked : box12112_26_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram81_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram82_run box12112_26_gram82_left_eq box12112_26_gram82_right_eq box12112_26_gram83_checked box12112_26_gram380_checked

def box12112_26_gram384 : Tree 12 := .split 0 0x0 2 3 (59440581089563) box12112_26_gram385 box12112_26_gram420
private theorem box12112_26_gram384_checked : box12112_26_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram384_run box12112_26_gram384_left_eq box12112_26_gram384_right_eq box12112_26_gram385_checked box12112_26_gram420_checked

def box12112_26_gram383 : Tree 12 := .split 2 0xb2637263 2 8 (-72955536047273) box12112_26_gram384 box12112_26_gram469
private theorem box12112_26_gram383_checked : box12112_26_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram383_run box12112_26_gram383_left_eq box12112_26_gram383_right_eq box12112_26_gram384_checked box12112_26_gram469_checked

def box12112_26_gram501 : Tree 12 := .split 2 0x61306032 3 6 (-3476440849032) box12112_26_gram502 box12112_26_gram547
private theorem box12112_26_gram501_checked : box12112_26_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram479_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram501_run box12112_26_gram501_left_eq box12112_26_gram501_right_eq box12112_26_gram502_checked box12112_26_gram547_checked

def box12112_26_gram479 : Tree 12 := .split 0 0x0 2 3 (59440581089563) box12112_26_gram480 box12112_26_gram501
private theorem box12112_26_gram479_checked : box12112_26_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram478_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram479_run box12112_26_gram479_left_eq box12112_26_gram479_right_eq box12112_26_gram480_checked box12112_26_gram501_checked

def box12112_26_gram478 : Tree 12 := .split 1 0x6130 2 8 (-72955536047273) box12112_26_gram479 box12112_26_gram590
private theorem box12112_26_gram478_checked : box12112_26_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram478_run box12112_26_gram478_left_eq box12112_26_gram478_right_eq box12112_26_gram479_checked box12112_26_gram590_checked

def box12112_26_gram382 : Tree 12 := .split 1 0x6032 3 6 (-27059964041381) box12112_26_gram383 box12112_26_gram478
private theorem box12112_26_gram382_checked : box12112_26_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram382_run box12112_26_gram382_left_eq box12112_26_gram382_right_eq box12112_26_gram383_checked box12112_26_gram478_checked

def box12112_26_gram381 : Tree 12 := .split 0 0x0 2 3 (91198870076799) box12112_26_gram382 box12112_26_gram593
private theorem box12112_26_gram381_checked : box12112_26_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram81_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram381_run box12112_26_gram381_left_eq box12112_26_gram381_right_eq box12112_26_gram382_checked box12112_26_gram593_checked

def box12112_26_gram81 : Tree 12 := .split 0 0x0 2 8 (-118228779992217) box12112_26_gram82 box12112_26_gram381
private theorem box12112_26_gram81_checked : box12112_26_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram81_run box12112_26_gram81_left_eq box12112_26_gram81_right_eq box12112_26_gram82_checked box12112_26_gram381_checked

def box12112_26_gram1 : Tree 12 := .split 0 0x0 3 6 (-74227010426078) box12112_26_gram2 box12112_26_gram81
private theorem box12112_26_gram1_checked : box12112_26_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1_run box12112_26_gram1_left_eq box12112_26_gram1_right_eq box12112_26_gram2_checked box12112_26_gram81_checked

def box12112_26_gram665 : Tree 12 := .split 1 0x2130 3 6 (43690605535665) box12112_26_gram666 box12112_26_gram707
private theorem box12112_26_gram665_checked : box12112_26_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram665_run box12112_26_gram665_left_eq box12112_26_gram665_right_eq box12112_26_gram666_checked box12112_26_gram707_checked

def box12112_26_gram738 : Tree 12 := .split 2 0x42532130 3 6 (43690605535665) box12112_26_gram739 box12112_26_gram772
private theorem box12112_26_gram738_checked : box12112_26_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram664_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram738_run box12112_26_gram738_left_eq box12112_26_gram738_right_eq box12112_26_gram739_checked box12112_26_gram772_checked

def box12112_26_gram664 : Tree 12 := .split 0 0x0 2 3 (52725531689847) box12112_26_gram665 box12112_26_gram738
private theorem box12112_26_gram664_checked : box12112_26_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram632_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram664_run box12112_26_gram664_left_eq box12112_26_gram664_right_eq box12112_26_gram665_checked box12112_26_gram738_checked

def box12112_26_gram632 : Tree 12 := .split 2 0x61306032 2 8 (-163502023937162) box12112_26_gram633 box12112_26_gram664
private theorem box12112_26_gram632_checked : box12112_26_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram631_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram632_run box12112_26_gram632_left_eq box12112_26_gram632_right_eq box12112_26_gram633_checked box12112_26_gram664_checked

def box12112_26_gram841 : Tree 12 := .split 1 0x2130 3 6 (90857651920362) box12112_26_gram842 box12112_26_gram877
private theorem box12112_26_gram841_checked : box12112_26_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram829_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram841_run box12112_26_gram841_left_eq box12112_26_gram841_right_eq box12112_26_gram842_checked box12112_26_gram877_checked

def box12112_26_gram829 : Tree 12 := .split 1 0x6582 2 3 (52725531689847) box12112_26_gram830 box12112_26_gram841
private theorem box12112_26_gram829_checked : box12112_26_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram807_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram829_run box12112_26_gram829_left_eq box12112_26_gram829_right_eq box12112_26_gram830_checked box12112_26_gram841_checked

def box12112_26_gram807 : Tree 12 := .split 1 0x6130 2 8 (-163502023937162) box12112_26_gram808 box12112_26_gram829
private theorem box12112_26_gram807_checked : box12112_26_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram631_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram807_run box12112_26_gram807_left_eq box12112_26_gram807_right_eq box12112_26_gram808_checked box12112_26_gram829_checked

def box12112_26_gram631 : Tree 12 := .split 0 0x0 3 6 (67274128728014) box12112_26_gram632 box12112_26_gram807
private theorem box12112_26_gram631_checked : box12112_26_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram631_run box12112_26_gram631_left_eq box12112_26_gram631_right_eq box12112_26_gram632_checked box12112_26_gram807_checked

def box12112_26_gram630 : Tree 12 := .split 1 0x3280 2 3 (77768771277367) box12112_26_gram631 box12112_26_gram886
private theorem box12112_26_gram630_checked : box12112_26_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram629_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram630_run box12112_26_gram630_left_eq box12112_26_gram630_right_eq box12112_26_gram631_checked box12112_26_gram886_checked

def box12112_26_gram930 : Tree 12 := .split 0 0x0 3 6 (43690605535665) box12112_26_gram931 box12112_26_gram974
private theorem box12112_26_gram930_checked : box12112_26_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram924_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram930_run box12112_26_gram930_left_eq box12112_26_gram930_right_eq box12112_26_gram931_checked box12112_26_gram974_checked

def box12112_26_gram924 : Tree 12 := .split 0 0x0 2 3 (59526091532558) box12112_26_gram925 box12112_26_gram930
private theorem box12112_26_gram924_checked : box12112_26_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram923_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram924_run box12112_26_gram924_left_eq box12112_26_gram924_right_eq box12112_26_gram925_checked box12112_26_gram930_checked

def box12112_26_gram923 : Tree 12 := .split 2 0x61306032 2 8 (-72955536047273) box12112_26_gram924 box12112_26_gram1001
private theorem box12112_26_gram923_checked : box12112_26_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram922_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram923_run box12112_26_gram923_left_eq box12112_26_gram923_right_eq box12112_26_gram924_checked box12112_26_gram1001_checked

def box12112_26_gram922 : Tree 12 := .split 0 0x0 3 6 (67274128728014) box12112_26_gram923 box12112_26_gram1004
private theorem box12112_26_gram922_checked : box12112_26_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram921_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram922_run box12112_26_gram922_left_eq box12112_26_gram922_right_eq box12112_26_gram923_checked box12112_26_gram1004_checked

def box12112_26_gram921 : Tree 12 := .split 1 0x4285 2 3 (91369890962789) box12112_26_gram922 box12112_26_gram1039
private theorem box12112_26_gram921_checked : box12112_26_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram629_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram921_run box12112_26_gram921_left_eq box12112_26_gram921_right_eq box12112_26_gram922_checked box12112_26_gram1039_checked

def box12112_26_gram629 : Tree 12 := .split 0 0x0 2 8 (-118228779992217) box12112_26_gram630 box12112_26_gram921
private theorem box12112_26_gram629_checked : box12112_26_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram629_run box12112_26_gram629_left_eq box12112_26_gram629_right_eq box12112_26_gram630_checked box12112_26_gram921_checked

def box12112_26_gram628 : Tree 12 := .split 0 0x0 3 6 (114441175112711) box12112_26_gram629 box12112_26_gram1100
private theorem box12112_26_gram628_checked : box12112_26_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram628_run box12112_26_gram628_left_eq box12112_26_gram628_right_eq box12112_26_gram629_checked box12112_26_gram1100_checked

def box12112_26_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (20107082343317) box12112_26_gram1 box12112_26_gram628
private theorem box12112_26_gram0_checked : box12112_26_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_start = true :=
  Tree.checkToFrom_split_eq box12112_26_gram0_run box12112_26_gram0_left_eq box12112_26_gram0_right_eq box12112_26_gram1_checked box12112_26_gram628_checked

def box12112_26 : CoherenceTree 12 := .box box12112_26_gram0

theorem box12112_26_checked : box12112_26.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (208590549928640, 208775267882106) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208775267882106)) (t := box12112_26_gram0)
    box12112_26_start_eq box12112_26_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
