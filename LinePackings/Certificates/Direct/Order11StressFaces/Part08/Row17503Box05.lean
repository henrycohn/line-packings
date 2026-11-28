module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram3
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram26
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram61
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram86
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram125
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram167
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram187
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram221
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram248
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram269
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram339
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram387
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram411
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram422
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram453
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram498
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram532
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram557
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram580
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram601
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram628
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram654
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram665
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram706
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram719
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram729
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram771
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram812
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram839
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram859
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram884
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram918
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram934
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram956
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram983
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1005
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1049
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1072
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1096
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1133
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1148
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1165
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1194
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1225
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.box17503_5_gram1252

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box17503_5_gram25 : Tree 11 := .split 0 0x0 8 10 (-145725307807677) box17503_5_gram26 box17503_5_gram61
private theorem box17503_5_gram25_checked : box17503_5_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram25_run box17503_5_gram25_left_eq box17503_5_gram25_right_eq box17503_5_gram26_checked box17503_5_gram61_checked

def box17503_5_gram85 : Tree 11 := .split 6 0xa28582a5a28582a5a28582a5 1 8 (147342032273129) box17503_5_gram86 box17503_5_gram125
private theorem box17503_5_gram85_checked : box17503_5_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram84_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram85_run box17503_5_gram85_left_eq box17503_5_gram85_right_eq box17503_5_gram86_checked box17503_5_gram125_checked

def box17503_5_gram220 : Tree 11 := .split 1 0x51a4 8 10 (-120189499548354) box17503_5_gram221 box17503_5_gram248
private theorem box17503_5_gram220_checked : box17503_5_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram186_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram220_run box17503_5_gram220_left_eq box17503_5_gram220_right_eq box17503_5_gram221_checked box17503_5_gram248_checked

def box17503_5_gram186 : Tree 11 := .split 1 0x8431 1 10 (69117883029706) box17503_5_gram187 box17503_5_gram220
private theorem box17503_5_gram186_checked : box17503_5_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram166_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram186_run box17503_5_gram186_left_eq box17503_5_gram186_right_eq box17503_5_gram187_checked box17503_5_gram220_checked

def box17503_5_gram166 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram167 box17503_5_gram186
private theorem box17503_5_gram166_checked : box17503_5_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram84_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram166_run box17503_5_gram166_left_eq box17503_5_gram166_right_eq box17503_5_gram167_checked box17503_5_gram186_checked

def box17503_5_gram84 : Tree 11 := .split 0 0x0 8 10 (-145725307807677) box17503_5_gram85 box17503_5_gram166
private theorem box17503_5_gram84_checked : box17503_5_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram84_run box17503_5_gram84_left_eq box17503_5_gram84_right_eq box17503_5_gram85_checked box17503_5_gram166_checked

def box17503_5_gram24 : Tree 11 := .split 0 0x0 1 10 (43582074770383) box17503_5_gram25 box17503_5_gram84
private theorem box17503_5_gram24_checked : box17503_5_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram24_run box17503_5_gram24_left_eq box17503_5_gram24_right_eq box17503_5_gram25_checked box17503_5_gram84_checked

def box17503_5_gram2 : Tree 11 := .split 2 0x82a5a285 1 8 (97887140219935) box17503_5_gram3 box17503_5_gram24
private theorem box17503_5_gram2_checked : box17503_5_gram2.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram2_run box17503_5_gram2_left_eq box17503_5_gram2_right_eq box17503_5_gram3_checked box17503_5_gram24_checked

def box17503_5_gram1 : Tree 11 := .split 0 0x0 8 10 (-94653691289030) box17503_5_gram2 box17503_5_gram269
private theorem box17503_5_gram1_checked : box17503_5_gram1.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1_run box17503_5_gram1_left_eq box17503_5_gram1_right_eq box17503_5_gram2_checked box17503_5_gram269_checked

def box17503_5_gram410 : Tree 11 := .split 0 0x0 1 8 (48432248166740) box17503_5_gram411 box17503_5_gram422
private theorem box17503_5_gram410_checked : box17503_5_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram386_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram410_run box17503_5_gram410_left_eq box17503_5_gram410_right_eq box17503_5_gram411_checked box17503_5_gram422_checked

def box17503_5_gram386 : Tree 11 := .split 1 0xa041 8 10 (-145725307807677) box17503_5_gram387 box17503_5_gram410
private theorem box17503_5_gram386_checked : box17503_5_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram338_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram386_run box17503_5_gram386_left_eq box17503_5_gram386_right_eq box17503_5_gram387_checked box17503_5_gram410_checked

def box17503_5_gram338 : Tree 11 := .split 1 0x8731 1 10 (145725307807677) box17503_5_gram339 box17503_5_gram386
private theorem box17503_5_gram338_checked : box17503_5_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram337_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram338_run box17503_5_gram338_left_eq box17503_5_gram338_right_eq box17503_5_gram339_checked box17503_5_gram386_checked

def box17503_5_gram531 : Tree 11 := .split 2 0x91a451a4 8 10 (-120189499548354) box17503_5_gram532 box17503_5_gram557
private theorem box17503_5_gram531_checked : box17503_5_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram497_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram531_run box17503_5_gram531_left_eq box17503_5_gram531_right_eq box17503_5_gram532_checked box17503_5_gram557_checked

def box17503_5_gram497 : Tree 11 := .split 0 0x0 1 10 (120189499548353) box17503_5_gram498 box17503_5_gram531
private theorem box17503_5_gram497_checked : box17503_5_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram496_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram497_run box17503_5_gram497_left_eq box17503_5_gram497_right_eq box17503_5_gram498_checked box17503_5_gram531_checked

def box17503_5_gram579 : Tree 11 := .split 0 0x0 8 10 (-120189499548354) box17503_5_gram580 box17503_5_gram601
private theorem box17503_5_gram579_checked : box17503_5_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram578_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram579_run box17503_5_gram579_left_eq box17503_5_gram579_right_eq box17503_5_gram580_checked box17503_5_gram601_checked

def box17503_5_gram578 : Tree 11 := .split 1 0x8431 1 10 (120189499548353) box17503_5_gram579 box17503_5_gram628
private theorem box17503_5_gram578_checked : box17503_5_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram496_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram578_run box17503_5_gram578_left_eq box17503_5_gram578_right_eq box17503_5_gram579_checked box17503_5_gram628_checked

def box17503_5_gram496 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram497 box17503_5_gram578
private theorem box17503_5_gram496_checked : box17503_5_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram452_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram496_run box17503_5_gram496_left_eq box17503_5_gram496_right_eq box17503_5_gram497_checked box17503_5_gram578_checked

def box17503_5_gram452 : Tree 11 := .split 0 0x0 8 10 (-145725307807677) box17503_5_gram453 box17503_5_gram496
private theorem box17503_5_gram452_checked : box17503_5_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram451_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram452_run box17503_5_gram452_left_eq box17503_5_gram452_right_eq box17503_5_gram453_checked box17503_5_gram496_checked

def box17503_5_gram664 : Tree 11 := .split 1 0x8031 1 10 (171261116067000) box17503_5_gram665 box17503_5_gram706
private theorem box17503_5_gram664_checked : box17503_5_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram663_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram664_run box17503_5_gram664_left_eq box17503_5_gram664_right_eq box17503_5_gram665_checked box17503_5_gram706_checked

def box17503_5_gram663 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram664 box17503_5_gram719
private theorem box17503_5_gram663_checked : box17503_5_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram653_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram663_run box17503_5_gram663_left_eq box17503_5_gram663_right_eq box17503_5_gram664_checked box17503_5_gram719_checked

def box17503_5_gram653 : Tree 11 := .split 0 0x0 8 10 (-145725307807677) box17503_5_gram654 box17503_5_gram663
private theorem box17503_5_gram653_checked : box17503_5_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram451_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram653_run box17503_5_gram653_left_eq box17503_5_gram653_right_eq box17503_5_gram654_checked box17503_5_gram663_checked

def box17503_5_gram451 : Tree 11 := .split 0 0x0 1 10 (145725307807677) box17503_5_gram452 box17503_5_gram653
private theorem box17503_5_gram451_checked : box17503_5_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram451_run box17503_5_gram451_left_eq box17503_5_gram451_right_eq box17503_5_gram452_checked box17503_5_gram653_checked

def box17503_5_gram337 : Tree 11 := .split 2 0x82a5a285 1 8 (97887140219935) box17503_5_gram338 box17503_5_gram451
private theorem box17503_5_gram337_checked : box17503_5_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram336_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram337_run box17503_5_gram337_left_eq box17503_5_gram337_right_eq box17503_5_gram338_checked box17503_5_gram451_checked

def box17503_5_gram811 : Tree 11 := .split 0 0x0 8 10 (-69117883029707) box17503_5_gram812 box17503_5_gram839
private theorem box17503_5_gram811_checked : box17503_5_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram810_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram811_run box17503_5_gram811_left_eq box17503_5_gram811_right_eq box17503_5_gram812_checked box17503_5_gram839_checked

def box17503_5_gram858 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-69117883029707) box17503_5_gram859 box17503_5_gram884
private theorem box17503_5_gram858_checked : box17503_5_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram810_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram858_run box17503_5_gram858_left_eq box17503_5_gram858_right_eq box17503_5_gram859_checked box17503_5_gram884_checked

def box17503_5_gram810 : Tree 11 := .split 1 0x8431 1 10 (120189499548353) box17503_5_gram811 box17503_5_gram858
private theorem box17503_5_gram810_checked : box17503_5_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram770_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram810_run box17503_5_gram810_left_eq box17503_5_gram810_right_eq box17503_5_gram811_checked box17503_5_gram858_checked

def box17503_5_gram770 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram771 box17503_5_gram810
private theorem box17503_5_gram770_checked : box17503_5_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram769_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram770_run box17503_5_gram770_left_eq box17503_5_gram770_right_eq box17503_5_gram771_checked box17503_5_gram810_checked

def box17503_5_gram955 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-18046266511060) box17503_5_gram956 box17503_5_gram983
private theorem box17503_5_gram955_checked : box17503_5_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram933_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram955_run box17503_5_gram955_left_eq box17503_5_gram955_right_eq box17503_5_gram956_checked box17503_5_gram983_checked

def box17503_5_gram933 : Tree 11 := .split 1 0x8431 1 10 (120189499548353) box17503_5_gram934 box17503_5_gram955
private theorem box17503_5_gram933_checked : box17503_5_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram917_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram933_run box17503_5_gram933_left_eq box17503_5_gram933_right_eq box17503_5_gram934_checked box17503_5_gram955_checked

def box17503_5_gram917 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram918 box17503_5_gram933
private theorem box17503_5_gram917_checked : box17503_5_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram769_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram917_run box17503_5_gram917_left_eq box17503_5_gram917_right_eq box17503_5_gram918_checked box17503_5_gram933_checked

def box17503_5_gram769 : Tree 11 := .split 0 0x0 8 10 (-43582074770383) box17503_5_gram770 box17503_5_gram917
private theorem box17503_5_gram769_checked : box17503_5_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram768_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram769_run box17503_5_gram769_left_eq box17503_5_gram769_right_eq box17503_5_gram770_checked box17503_5_gram917_checked

def box17503_5_gram1048 : Tree 11 := .split 1 0xa041 8 10 (-69117883029707) box17503_5_gram1049 box17503_5_gram1072
private theorem box17503_5_gram1048_checked : box17503_5_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1004_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1048_run box17503_5_gram1048_left_eq box17503_5_gram1048_right_eq box17503_5_gram1049_checked box17503_5_gram1072_checked

def box17503_5_gram1004 : Tree 11 := .split 0 0x0 1 10 (171261116067000) box17503_5_gram1005 box17503_5_gram1048
private theorem box17503_5_gram1004_checked : box17503_5_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1003_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1004_run box17503_5_gram1004_left_eq box17503_5_gram1004_right_eq box17503_5_gram1005_checked box17503_5_gram1048_checked

def box17503_5_gram1095 : Tree 11 := .split 1 0x8431 1 10 (171261116067000) box17503_5_gram1096 box17503_5_gram1133
private theorem box17503_5_gram1095_checked : box17503_5_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1003_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1095_run box17503_5_gram1095_left_eq box17503_5_gram1095_right_eq box17503_5_gram1096_checked box17503_5_gram1133_checked

def box17503_5_gram1003 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram1004 box17503_5_gram1095
private theorem box17503_5_gram1003_checked : box17503_5_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1002_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1003_run box17503_5_gram1003_left_eq box17503_5_gram1003_right_eq box17503_5_gram1004_checked box17503_5_gram1095_checked

def box17503_5_gram1147 : Tree 11 := .split 0 0x0 1 10 (171261116067000) box17503_5_gram1148 box17503_5_gram1165
private theorem box17503_5_gram1147_checked : box17503_5_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1146_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1147_run box17503_5_gram1147_left_eq box17503_5_gram1147_right_eq box17503_5_gram1148_checked box17503_5_gram1165_checked

def box17503_5_gram1193 : Tree 11 := .split 1 0xa371 8 10 (-18046266511060) box17503_5_gram1194 box17503_5_gram1225
private theorem box17503_5_gram1193_checked : box17503_5_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1192_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1193_run box17503_5_gram1193_left_eq box17503_5_gram1193_right_eq box17503_5_gram1194_checked box17503_5_gram1225_checked

def box17503_5_gram1192 : Tree 11 := .split 0 0x0 1 10 (171261116067000) box17503_5_gram1193 box17503_5_gram1252
private theorem box17503_5_gram1192_checked : box17503_5_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1146_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1192_run box17503_5_gram1192_left_eq box17503_5_gram1192_right_eq box17503_5_gram1193_checked box17503_5_gram1252_checked

def box17503_5_gram1146 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram1147 box17503_5_gram1192
private theorem box17503_5_gram1146_checked : box17503_5_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1002_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1146_run box17503_5_gram1146_left_eq box17503_5_gram1146_right_eq box17503_5_gram1147_checked box17503_5_gram1192_checked

def box17503_5_gram1002 : Tree 11 := .split 1 0xa041 8 10 (-43582074770383) box17503_5_gram1003 box17503_5_gram1146
private theorem box17503_5_gram1002_checked : box17503_5_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram768_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1002_run box17503_5_gram1002_left_eq box17503_5_gram1002_right_eq box17503_5_gram1003_checked box17503_5_gram1146_checked

def box17503_5_gram768 : Tree 11 := .split 0 0x0 1 10 (145725307807677) box17503_5_gram769 box17503_5_gram1002
private theorem box17503_5_gram768_checked : box17503_5_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram728_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram768_run box17503_5_gram768_left_eq box17503_5_gram768_right_eq box17503_5_gram769_checked box17503_5_gram1002_checked

def box17503_5_gram728 : Tree 11 := .split 0 0x0 1 8 (97887140219935) box17503_5_gram729 box17503_5_gram768
private theorem box17503_5_gram728_checked : box17503_5_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram336_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram728_run box17503_5_gram728_left_eq box17503_5_gram728_right_eq box17503_5_gram729_checked box17503_5_gram768_checked

def box17503_5_gram336 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-94653691289030) box17503_5_gram337 box17503_5_gram728
private theorem box17503_5_gram336_checked : box17503_5_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram336_run box17503_5_gram336_left_eq box17503_5_gram336_right_eq box17503_5_gram337_checked box17503_5_gram728_checked

def box17503_5_gram0 : Tree 11 := .split 12 0x612021303210213032102130321021303210403121303210 1 10 (94653691289030) box17503_5_gram1 box17503_5_gram336
private theorem box17503_5_gram0_checked : box17503_5_gram0.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_start = true :=
  Tree.checkToFrom_split_eq box17503_5_gram0_run box17503_5_gram0_left_eq box17503_5_gram0_right_eq box17503_5_gram1_checked box17503_5_gram336_checked

def box17503_5 : CoherenceTree 11 := .box box17503_5_gram0

theorem box17503_5_checked : box17503_5.withAngles row17503Pattern row17503Orientation.signs row17503Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17503Pattern) (s := row17503Orientation.signs) (cuts := row17503Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box17503_5_gram0)
    box17503_5_start_eq box17503_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
