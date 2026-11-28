module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram182
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram218
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram235
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram246
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram265
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram280
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram296
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram306
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram319
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram349
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram360
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram390
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram398
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram409
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram417
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram433
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram442
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram450
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram459
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram472
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram479
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram492
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram499
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram552
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram566
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram585
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram602
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram603
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.box30328_25_gram614

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_25_gram44 : Tree 12 := .split 1 0x7230 5 7 (-188082736438698) box30328_25_gram45 box30328_25_gram62
private theorem box30328_25_gram44_checked : box30328_25_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram32_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram44_run box30328_25_gram44_left_eq box30328_25_gram44_right_eq box30328_25_gram45_checked box30328_25_gram62_checked

def box30328_25_gram32 : Tree 12 := .split 1 0x2150 0 7 (95180821442663) box30328_25_gram33 box30328_25_gram44
private theorem box30328_25_gram32_checked : box30328_25_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram14_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram32_run box30328_25_gram32_left_eq box30328_25_gram32_right_eq box30328_25_gram33_checked box30328_25_gram44_checked

def box30328_25_gram14 : Tree 12 := .split 2 0xa1b5ba75 0 5 (95180821442663) box30328_25_gram15 box30328_25_gram32
private theorem box30328_25_gram14_checked : box30328_25_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram14_run box30328_25_gram14_left_eq box30328_25_gram14_right_eq box30328_25_gram15_checked box30328_25_gram32_checked

def box30328_25_gram13 : Tree 12 := .split 1 0x7230 5 7 (-167574922948755) box30328_25_gram14 box30328_25_gram69
private theorem box30328_25_gram13_checked : box30328_25_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram13_run box30328_25_gram13_left_eq box30328_25_gram13_right_eq box30328_25_gram14_checked box30328_25_gram69_checked

def box30328_25_gram5 : Tree 12 := .split 1 0x2150 0 7 (72498875745468) box30328_25_gram6 box30328_25_gram13
private theorem box30328_25_gram5_checked : box30328_25_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram5_run box30328_25_gram5_left_eq box30328_25_gram5_right_eq box30328_25_gram6_checked box30328_25_gram13_checked

def box30328_25_gram3 : Tree 12 := .split 0 0x0 0 5 (72498875745468) box30328_25_gram4 box30328_25_gram5
private theorem box30328_25_gram3_checked : box30328_25_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram3_run box30328_25_gram3_left_eq box30328_25_gram3_right_eq box30328_25_gram4_checked box30328_25_gram5_checked

def box30328_25_gram2 : Tree 12 := .split 0 0x0 5 7 (-126559295968870) box30328_25_gram3 box30328_25_gram86
private theorem box30328_25_gram2_checked : box30328_25_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram2_run box30328_25_gram2_left_eq box30328_25_gram2_right_eq box30328_25_gram3_checked box30328_25_gram86_checked

def box30328_25_gram97 : Tree 12 := .split 2 0x80733270 5 7 (-167574922948755) box30328_25_gram98 box30328_25_gram121
private theorem box30328_25_gram97_checked : box30328_25_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram97_run box30328_25_gram97_left_eq box30328_25_gram97_right_eq box30328_25_gram98_checked box30328_25_gram121_checked

def box30328_25_gram96 : Tree 12 := .split 0 0x0 0 7 (163226658534249) box30328_25_gram97 box30328_25_gram150
private theorem box30328_25_gram96_checked : box30328_25_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram94_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram96_run box30328_25_gram96_left_eq box30328_25_gram96_right_eq box30328_25_gram97_checked box30328_25_gram150_checked

def box30328_25_gram94 : Tree 12 := .split 0 0x0 0 5 (72498875745468) box30328_25_gram95 box30328_25_gram96
private theorem box30328_25_gram94_checked : box30328_25_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram94_run box30328_25_gram94_left_eq box30328_25_gram94_right_eq box30328_25_gram95_checked box30328_25_gram96_checked

def box30328_25_gram93 : Tree 12 := .split 9 0x72a6a67272a6a67272a6a67272a6a0737230 5 7 (-126559295968870) box30328_25_gram94 box30328_25_gram151
private theorem box30328_25_gram93_checked : box30328_25_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram93_run box30328_25_gram93_left_eq box30328_25_gram93_right_eq box30328_25_gram94_checked box30328_25_gram151_checked

def box30328_25_gram1 : Tree 12 := .split 0 0x0 0 7 (117862767139859) box30328_25_gram2 box30328_25_gram93
private theorem box30328_25_gram1_checked : box30328_25_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram1_run box30328_25_gram1_left_eq box30328_25_gram1_right_eq box30328_25_gram2_checked box30328_25_gram93_checked

def box30328_25_gram166 : Tree 12 := .split 0 0x0 5 7 (-167574922948755) box30328_25_gram167 box30328_25_gram182
private theorem box30328_25_gram166_checked : box30328_25_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram166_run box30328_25_gram166_left_eq box30328_25_gram166_right_eq box30328_25_gram167_checked box30328_25_gram182_checked

def box30328_25_gram199 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (129203739988456) box30328_25_gram200 box30328_25_gram211
private theorem box30328_25_gram199_checked : box30328_25_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram199_run box30328_25_gram199_left_eq box30328_25_gram199_right_eq box30328_25_gram200_checked box30328_25_gram211_checked

def box30328_25_gram198 : Tree 12 := .split 1 0x2150 5 7 (-188082736438698) box30328_25_gram199 box30328_25_gram218
private theorem box30328_25_gram198_checked : box30328_25_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram197_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram198_run box30328_25_gram198_left_eq box30328_25_gram198_right_eq box30328_25_gram199_checked box30328_25_gram218_checked

def box30328_25_gram223 : Tree 12 := .split 3 0x615240512150 5 7 (-188082736438698) box30328_25_gram224 box30328_25_gram235
private theorem box30328_25_gram223_checked : box30328_25_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram223_run box30328_25_gram223_left_eq box30328_25_gram223_right_eq box30328_25_gram224_checked box30328_25_gram235_checked

def box30328_25_gram197 : Tree 12 := .split 0 0x0 0 5 (140544712837054) box30328_25_gram198 box30328_25_gram223
private theorem box30328_25_gram197_checked : box30328_25_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram197_run box30328_25_gram197_left_eq box30328_25_gram197_right_eq box30328_25_gram198_checked box30328_25_gram223_checked

def box30328_25_gram245 : Tree 12 := .split 0 0x0 5 7 (-188082736438698) box30328_25_gram246 box30328_25_gram265
private theorem box30328_25_gram245_checked : box30328_25_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram245_run box30328_25_gram245_left_eq box30328_25_gram245_right_eq box30328_25_gram246_checked box30328_25_gram265_checked

def box30328_25_gram244 : Tree 12 := .split 1 0x7230 0 5 (140544712837054) box30328_25_gram245 box30328_25_gram280
private theorem box30328_25_gram244_checked : box30328_25_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram244_run box30328_25_gram244_left_eq box30328_25_gram244_right_eq box30328_25_gram245_checked box30328_25_gram280_checked

def box30328_25_gram196 : Tree 12 := .split 0 0x0 0 7 (95180821442663) box30328_25_gram197 box30328_25_gram244
private theorem box30328_25_gram196_checked : box30328_25_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram196_run box30328_25_gram196_left_eq box30328_25_gram196_right_eq box30328_25_gram197_checked box30328_25_gram244_checked

def box30328_25_gram305 : Tree 12 := .split 9 0x72a6a67272a6a67272a6a67272a6a0737230 0 5 (140544712837054) box30328_25_gram306 box30328_25_gram319
private theorem box30328_25_gram305_checked : box30328_25_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram295_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram305_run box30328_25_gram305_left_eq box30328_25_gram305_right_eq box30328_25_gram306_checked box30328_25_gram319_checked

def box30328_25_gram295 : Tree 12 := .split 1 0x65a7 0 7 (95180821442663) box30328_25_gram296 box30328_25_gram305
private theorem box30328_25_gram295_checked : box30328_25_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram295_run box30328_25_gram295_left_eq box30328_25_gram295_right_eq box30328_25_gram296_checked box30328_25_gram305_checked

def box30328_25_gram195 : Tree 12 := .split 0 0x0 5 7 (-167574922948755) box30328_25_gram196 box30328_25_gram295
private theorem box30328_25_gram195_checked : box30328_25_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram165_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram195_run box30328_25_gram195_left_eq box30328_25_gram195_right_eq box30328_25_gram196_checked box30328_25_gram295_checked

def box30328_25_gram165 : Tree 12 := .split 0 0x0 0 7 (72498875745468) box30328_25_gram166 box30328_25_gram195
private theorem box30328_25_gram165_checked : box30328_25_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram164_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram165_run box30328_25_gram165_left_eq box30328_25_gram165_right_eq box30328_25_gram166_checked box30328_25_gram195_checked

def box30328_25_gram345 : Tree 12 := .split 3 0x6120a0512150 0 7 (49816930048273) box30328_25_gram346 box30328_25_gram349
private theorem box30328_25_gram345_checked : box30328_25_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram344_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram345_run box30328_25_gram345_left_eq box30328_25_gram345_right_eq box30328_25_gram346_checked box30328_25_gram349_checked

def box30328_25_gram344 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (185908604231444) box30328_25_gram345 box30328_25_gram360
private theorem box30328_25_gram344_checked : box30328_25_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram343_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram344_run box30328_25_gram344_left_eq box30328_25_gram344_right_eq box30328_25_gram345_checked box30328_25_gram360_checked

def box30328_25_gram397 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram398 box30328_25_gram409
private theorem box30328_25_gram397_checked : box30328_25_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram389_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram397_run box30328_25_gram397_left_eq box30328_25_gram397_right_eq box30328_25_gram398_checked box30328_25_gram409_checked

def box30328_25_gram389 : Tree 12 := .split 2 0xa1522150 0 7 (49816930048273) box30328_25_gram390 box30328_25_gram397
private theorem box30328_25_gram389_checked : box30328_25_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram379_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram389_run box30328_25_gram389_left_eq box30328_25_gram389_right_eq box30328_25_gram390_checked box30328_25_gram397_checked

def box30328_25_gram379 : Tree 12 := .split 0 0x0 0 5 (185908604231444) box30328_25_gram380 box30328_25_gram389
private theorem box30328_25_gram379_checked : box30328_25_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram343_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram379_run box30328_25_gram379_left_eq box30328_25_gram379_right_eq box30328_25_gram380_checked box30328_25_gram389_checked

def box30328_25_gram343 : Tree 12 := .split 0 0x0 5 7 (-167574922948755) box30328_25_gram344 box30328_25_gram379
private theorem box30328_25_gram343_checked : box30328_25_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram342_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram343_run box30328_25_gram343_left_eq box30328_25_gram343_right_eq box30328_25_gram344_checked box30328_25_gram379_checked

def box30328_25_gram432 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram433 box30328_25_gram442
private theorem box30328_25_gram432_checked : box30328_25_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram431_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram432_run box30328_25_gram432_left_eq box30328_25_gram432_right_eq box30328_25_gram433_checked box30328_25_gram442_checked

def box30328_25_gram449 : Tree 12 := .split 1 0xa073 5 7 (-147067109458813) box30328_25_gram450 box30328_25_gram459
private theorem box30328_25_gram449_checked : box30328_25_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram431_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram449_run box30328_25_gram449_left_eq box30328_25_gram449_right_eq box30328_25_gram450_checked box30328_25_gram459_checked

def box30328_25_gram431 : Tree 12 := .split 2 0x61202150 0 7 (95180821442663) box30328_25_gram432 box30328_25_gram449
private theorem box30328_25_gram431_checked : box30328_25_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram430_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram431_run box30328_25_gram431_left_eq box30328_25_gram431_right_eq box30328_25_gram432_checked box30328_25_gram449_checked

def box30328_25_gram471 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram472 box30328_25_gram479
private theorem box30328_25_gram471_checked : box30328_25_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram470_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram471_run box30328_25_gram471_left_eq box30328_25_gram471_right_eq box30328_25_gram472_checked box30328_25_gram479_checked

def box30328_25_gram470 : Tree 12 := .split 0 0x0 0 7 (95180821442663) box30328_25_gram471 box30328_25_gram492
private theorem box30328_25_gram470_checked : box30328_25_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram430_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram470_run box30328_25_gram470_left_eq box30328_25_gram470_right_eq box30328_25_gram471_checked box30328_25_gram492_checked

def box30328_25_gram430 : Tree 12 := .split 0 0x0 0 5 (185908604231444) box30328_25_gram431 box30328_25_gram470
private theorem box30328_25_gram430_checked : box30328_25_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram416_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram430_run box30328_25_gram430_left_eq box30328_25_gram430_right_eq box30328_25_gram431_checked box30328_25_gram470_checked

def box30328_25_gram416 : Tree 12 := .split 1 0xa073 5 7 (-167574922948755) box30328_25_gram417 box30328_25_gram430
private theorem box30328_25_gram416_checked : box30328_25_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram342_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram416_run box30328_25_gram416_left_eq box30328_25_gram416_right_eq box30328_25_gram417_checked box30328_25_gram430_checked

def box30328_25_gram342 : Tree 12 := .split 0 0x0 0 7 (72498875745468) box30328_25_gram343 box30328_25_gram416
private theorem box30328_25_gram342_checked : box30328_25_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram164_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram342_run box30328_25_gram342_left_eq box30328_25_gram342_right_eq box30328_25_gram343_checked box30328_25_gram416_checked

def box30328_25_gram164 : Tree 12 := .split 0 0x0 0 5 (163226658534249) box30328_25_gram165 box30328_25_gram342
private theorem box30328_25_gram164_checked : box30328_25_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram164_run box30328_25_gram164_left_eq box30328_25_gram164_right_eq box30328_25_gram165_checked box30328_25_gram342_checked

def box30328_25_gram163 : Tree 12 := .split 0 0x0 5 7 (-126559295968870) box30328_25_gram164 box30328_25_gram499
private theorem box30328_25_gram163_checked : box30328_25_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram162_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram163_run box30328_25_gram163_left_eq box30328_25_gram163_right_eq box30328_25_gram164_checked box30328_25_gram499_checked

def box30328_25_gram565 : Tree 12 := .split 1 0x65a7 0 5 (140544712837054) box30328_25_gram566 box30328_25_gram585
private theorem box30328_25_gram565_checked : box30328_25_gram565.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram551_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram565_run box30328_25_gram565_left_eq box30328_25_gram565_right_eq box30328_25_gram566_checked box30328_25_gram585_checked

def box30328_25_gram551 : Tree 12 := .split 0 0x0 5 7 (-167574922948755) box30328_25_gram552 box30328_25_gram565
private theorem box30328_25_gram551_checked : box30328_25_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram550_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram551_run box30328_25_gram551_left_eq box30328_25_gram551_right_eq box30328_25_gram552_checked box30328_25_gram565_checked

def box30328_25_gram550 : Tree 12 := .split 0 0x0 0 7 (163226658534249) box30328_25_gram551 box30328_25_gram602
private theorem box30328_25_gram550_checked : box30328_25_gram550.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram549_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram550_run box30328_25_gram550_left_eq box30328_25_gram550_right_eq box30328_25_gram551_checked box30328_25_gram602_checked

def box30328_25_gram549 : Tree 12 := .split 0 0x0 0 5 (163226658534249) box30328_25_gram550 box30328_25_gram603
private theorem box30328_25_gram549_checked : box30328_25_gram549.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram548_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram549_run box30328_25_gram549_left_eq box30328_25_gram549_right_eq box30328_25_gram550_checked box30328_25_gram603_checked

def box30328_25_gram548 : Tree 12 := .split 10 0xa67272a6a67272a6a67272a6a67272a6a0737230 5 7 (-126559295968870) box30328_25_gram549 box30328_25_gram614
private theorem box30328_25_gram548_checked : box30328_25_gram548.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram162_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram548_run box30328_25_gram548_left_eq box30328_25_gram548_right_eq box30328_25_gram549_checked box30328_25_gram614_checked

def box30328_25_gram162 : Tree 12 := .split 0 0x0 0 7 (117862767139859) box30328_25_gram163 box30328_25_gram548
private theorem box30328_25_gram162_checked : box30328_25_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram162_run box30328_25_gram162_left_eq box30328_25_gram162_right_eq box30328_25_gram163_checked box30328_25_gram548_checked

def box30328_25_gram0 : Tree 12 := .split 3 0x65a263a254b1 0 5 (117862767139859) box30328_25_gram1 box30328_25_gram162
private theorem box30328_25_gram0_checked : box30328_25_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_start = true :=
  Tree.checkToFrom_split_eq box30328_25_gram0_run box30328_25_gram0_left_eq box30328_25_gram0_right_eq box30328_25_gram1_checked box30328_25_gram162_checked

def box30328_25 : CoherenceTree 12 := .box box30328_25_gram0

theorem box30328_25_checked : box30328_25.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (208405831975173, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (208405831975173, 208590549928640)) (t := box30328_25_gram0)
    box30328_25_start_eq box30328_25_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
