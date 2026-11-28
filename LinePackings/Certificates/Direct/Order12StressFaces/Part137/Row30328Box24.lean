module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram231
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram264
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram280
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram294
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram299
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram324
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram338
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram354
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram364
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram372
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram391
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram406
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram424
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram433
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram446
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram454
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram461
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram466
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram474
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram485
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram524
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram538
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram557
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram574
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram575
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.box30328_24_gram586

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_24_gram30 : Tree 12 := .split 1 0x2150 0 7 (94769787918475) box30328_24_gram31 box30328_24_gram42
private theorem box30328_24_gram30_checked : box30328_24_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram14_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram30_run box30328_24_gram30_left_eq box30328_24_gram30_right_eq box30328_24_gram31_checked box30328_24_gram42_checked

def box30328_24_gram14 : Tree 12 := .split 2 0xa1b5ba75 0 5 (94769787918475) box30328_24_gram15 box30328_24_gram30
private theorem box30328_24_gram14_checked : box30328_24_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram14_run box30328_24_gram14_left_eq box30328_24_gram14_right_eq box30328_24_gram15_checked box30328_24_gram30_checked

def box30328_24_gram13 : Tree 12 := .split 1 0x7230 5 7 (-167131380693633) box30328_24_gram14 box30328_24_gram63
private theorem box30328_24_gram13_checked : box30328_24_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram13_run box30328_24_gram13_left_eq box30328_24_gram13_right_eq box30328_24_gram14_checked box30328_24_gram63_checked

def box30328_24_gram5 : Tree 12 := .split 1 0x2150 0 7 (72042579107136) box30328_24_gram6 box30328_24_gram13
private theorem box30328_24_gram5_checked : box30328_24_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram5_run box30328_24_gram5_left_eq box30328_24_gram5_right_eq box30328_24_gram6_checked box30328_24_gram13_checked

def box30328_24_gram3 : Tree 12 := .split 0 0x0 0 5 (72042579107136) box30328_24_gram4 box30328_24_gram5
private theorem box30328_24_gram3_checked : box30328_24_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram3_run box30328_24_gram3_left_eq box30328_24_gram3_right_eq box30328_24_gram4_checked box30328_24_gram5_checked

def box30328_24_gram2 : Tree 12 := .split 0 0x0 5 7 (-125856929412092) box30328_24_gram3 box30328_24_gram78
private theorem box30328_24_gram2_checked : box30328_24_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram2_run box30328_24_gram2_left_eq box30328_24_gram2_right_eq box30328_24_gram3_checked box30328_24_gram78_checked

def box30328_24_gram89 : Tree 12 := .split 0 0x0 5 7 (-167131380693633) box30328_24_gram90 box30328_24_gram113
private theorem box30328_24_gram89_checked : box30328_24_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram89_run box30328_24_gram89_left_eq box30328_24_gram89_right_eq box30328_24_gram90_checked box30328_24_gram113_checked

def box30328_24_gram87 : Tree 12 := .split 1 0x8073 0 5 (72042579107136) box30328_24_gram88 box30328_24_gram89
private theorem box30328_24_gram87_checked : box30328_24_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram86_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram87_run box30328_24_gram87_left_eq box30328_24_gram87_right_eq box30328_24_gram88_checked box30328_24_gram89_checked

def box30328_24_gram86 : Tree 12 := .split 0 0x0 0 7 (162951414352494) box30328_24_gram87 box30328_24_gram140
private theorem box30328_24_gram86_checked : box30328_24_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram86_run box30328_24_gram86_left_eq box30328_24_gram86_right_eq box30328_24_gram87_checked box30328_24_gram140_checked

def box30328_24_gram85 : Tree 12 := .split 9 0x72a6a67272a6a67272a6a67272a6a0737230 5 7 (-125856929412092) box30328_24_gram86 box30328_24_gram141
private theorem box30328_24_gram85_checked : box30328_24_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram85_run box30328_24_gram85_left_eq box30328_24_gram85_right_eq box30328_24_gram86_checked box30328_24_gram141_checked

def box30328_24_gram1 : Tree 12 := .split 0 0x0 0 7 (117496996729815) box30328_24_gram2 box30328_24_gram85
private theorem box30328_24_gram1_checked : box30328_24_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram1_run box30328_24_gram1_left_eq box30328_24_gram1_right_eq box30328_24_gram2_checked box30328_24_gram85_checked

def box30328_24_gram189 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (128860601135484) box30328_24_gram190 box30328_24_gram199
private theorem box30328_24_gram189_checked : box30328_24_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram188_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram189_run box30328_24_gram189_left_eq box30328_24_gram189_right_eq box30328_24_gram190_checked box30328_24_gram199_checked

def box30328_24_gram188 : Tree 12 := .split 0 0x0 5 7 (-187768606334403) box30328_24_gram189 box30328_24_gram206
private theorem box30328_24_gram188_checked : box30328_24_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram187_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram188_run box30328_24_gram188_left_eq box30328_24_gram188_right_eq box30328_24_gram189_checked box30328_24_gram206_checked

def box30328_24_gram211 : Tree 12 := .split 1 0x7230 5 7 (-187768606334403) box30328_24_gram212 box30328_24_gram231
private theorem box30328_24_gram211_checked : box30328_24_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram211_run box30328_24_gram211_left_eq box30328_24_gram211_right_eq box30328_24_gram212_checked box30328_24_gram231_checked

def box30328_24_gram187 : Tree 12 := .split 3 0xb052a0512150 0 7 (94769787918475) box30328_24_gram188 box30328_24_gram211
private theorem box30328_24_gram187_checked : box30328_24_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram186_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram187_run box30328_24_gram187_left_eq box30328_24_gram187_right_eq box30328_24_gram188_checked box30328_24_gram211_checked

def box30328_24_gram244 : Tree 12 := .split 2 0x61206052 0 7 (94769787918475) box30328_24_gram245 box30328_24_gram264
private theorem box30328_24_gram244_checked : box30328_24_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram186_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram244_run box30328_24_gram244_left_eq box30328_24_gram244_right_eq box30328_24_gram245_checked box30328_24_gram264_checked

def box30328_24_gram186 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (140224205541154) box30328_24_gram187 box30328_24_gram244
private theorem box30328_24_gram186_checked : box30328_24_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram185_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram186_run box30328_24_gram186_left_eq box30328_24_gram186_right_eq box30328_24_gram187_checked box30328_24_gram244_checked

def box30328_24_gram293 : Tree 12 := .split 1 0x2150 0 7 (94769787918475) box30328_24_gram294 box30328_24_gram299
private theorem box30328_24_gram293_checked : box30328_24_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram279_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram293_run box30328_24_gram293_left_eq box30328_24_gram293_right_eq box30328_24_gram294_checked box30328_24_gram299_checked

def box30328_24_gram279 : Tree 12 := .split 3 0x65a7b2a5ba75 0 5 (140224205541154) box30328_24_gram280 box30328_24_gram293
private theorem box30328_24_gram279_checked : box30328_24_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram185_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram279_run box30328_24_gram279_left_eq box30328_24_gram279_right_eq box30328_24_gram280_checked box30328_24_gram293_checked

def box30328_24_gram185 : Tree 12 := .split 0 0x0 5 7 (-167131380693633) box30328_24_gram186 box30328_24_gram279
private theorem box30328_24_gram185_checked : box30328_24_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram185_run box30328_24_gram185_left_eq box30328_24_gram185_right_eq box30328_24_gram186_checked box30328_24_gram279_checked

def box30328_24_gram155 : Tree 12 := .split 0 0x0 0 7 (72042579107136) box30328_24_gram156 box30328_24_gram185
private theorem box30328_24_gram155_checked : box30328_24_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram154_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram155_run box30328_24_gram155_left_eq box30328_24_gram155_right_eq box30328_24_gram156_checked box30328_24_gram185_checked

def box30328_24_gram323 : Tree 12 := .split 4 0x6120b052a0512150 0 7 (49315370295797) box30328_24_gram324 box30328_24_gram327
private theorem box30328_24_gram323_checked : box30328_24_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram323_run box30328_24_gram323_left_eq box30328_24_gram323_right_eq box30328_24_gram324_checked box30328_24_gram327_checked

def box30328_24_gram322 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (185678623163833) box30328_24_gram323 box30328_24_gram338
private theorem box30328_24_gram322_checked : box30328_24_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram321_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram322_run box30328_24_gram322_left_eq box30328_24_gram322_right_eq box30328_24_gram323_checked box30328_24_gram338_checked

def box30328_24_gram371 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram372 box30328_24_gram383
private theorem box30328_24_gram371_checked : box30328_24_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram363_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram371_run box30328_24_gram371_left_eq box30328_24_gram371_right_eq box30328_24_gram372_checked box30328_24_gram383_checked

def box30328_24_gram363 : Tree 12 := .split 2 0xa1522150 0 7 (49315370295797) box30328_24_gram364 box30328_24_gram371
private theorem box30328_24_gram363_checked : box30328_24_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram353_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram363_run box30328_24_gram363_left_eq box30328_24_gram363_right_eq box30328_24_gram364_checked box30328_24_gram371_checked

def box30328_24_gram353 : Tree 12 := .split 0 0x0 0 5 (185678623163833) box30328_24_gram354 box30328_24_gram363
private theorem box30328_24_gram353_checked : box30328_24_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram321_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram353_run box30328_24_gram353_left_eq box30328_24_gram353_right_eq box30328_24_gram354_checked box30328_24_gram363_checked

def box30328_24_gram321 : Tree 12 := .split 0 0x0 5 7 (-167131380693633) box30328_24_gram322 box30328_24_gram353
private theorem box30328_24_gram321_checked : box30328_24_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram320_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram321_run box30328_24_gram321_left_eq box30328_24_gram321_right_eq box30328_24_gram322_checked box30328_24_gram353_checked

def box30328_24_gram423 : Tree 12 := .split 1 0xa073 5 7 (-146494155052863) box30328_24_gram424 box30328_24_gram433
private theorem box30328_24_gram423_checked : box30328_24_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram405_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram423_run box30328_24_gram423_left_eq box30328_24_gram423_right_eq box30328_24_gram424_checked box30328_24_gram433_checked

def box30328_24_gram405 : Tree 12 := .split 1 0x2150 0 7 (94769787918475) box30328_24_gram406 box30328_24_gram423
private theorem box30328_24_gram405_checked : box30328_24_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram404_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram405_run box30328_24_gram405_left_eq box30328_24_gram405_right_eq box30328_24_gram406_checked box30328_24_gram423_checked

def box30328_24_gram453 : Tree 12 := .split 1 0xba75 0 5 (197042227569503) box30328_24_gram454 box30328_24_gram461
private theorem box30328_24_gram453_checked : box30328_24_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram445_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram453_run box30328_24_gram453_left_eq box30328_24_gram453_right_eq box30328_24_gram454_checked box30328_24_gram461_checked

def box30328_24_gram445 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram446 box30328_24_gram453
private theorem box30328_24_gram445_checked : box30328_24_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram444_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram445_run box30328_24_gram445_left_eq box30328_24_gram445_right_eq box30328_24_gram446_checked box30328_24_gram453_checked

def box30328_24_gram444 : Tree 12 := .split 0 0x0 0 7 (94769787918475) box30328_24_gram445 box30328_24_gram466
private theorem box30328_24_gram444_checked : box30328_24_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram404_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram444_run box30328_24_gram444_left_eq box30328_24_gram444_right_eq box30328_24_gram445_checked box30328_24_gram466_checked

def box30328_24_gram404 : Tree 12 := .split 0 0x0 0 5 (185678623163833) box30328_24_gram405 box30328_24_gram444
private theorem box30328_24_gram404_checked : box30328_24_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram390_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram404_run box30328_24_gram404_left_eq box30328_24_gram404_right_eq box30328_24_gram405_checked box30328_24_gram444_checked

def box30328_24_gram390 : Tree 12 := .split 1 0xa073 5 7 (-167131380693633) box30328_24_gram391 box30328_24_gram404
private theorem box30328_24_gram390_checked : box30328_24_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram320_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram390_run box30328_24_gram390_left_eq box30328_24_gram390_right_eq box30328_24_gram391_checked box30328_24_gram404_checked

def box30328_24_gram320 : Tree 12 := .split 0 0x0 0 7 (72042579107136) box30328_24_gram321 box30328_24_gram390
private theorem box30328_24_gram320_checked : box30328_24_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram154_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram320_run box30328_24_gram320_left_eq box30328_24_gram320_right_eq box30328_24_gram321_checked box30328_24_gram390_checked

def box30328_24_gram154 : Tree 12 := .split 0 0x0 0 5 (162951414352494) box30328_24_gram155 box30328_24_gram320
private theorem box30328_24_gram154_checked : box30328_24_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram153_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram154_run box30328_24_gram154_left_eq box30328_24_gram154_right_eq box30328_24_gram155_checked box30328_24_gram320_checked

def box30328_24_gram473 : Tree 12 := .split 3 0x65b775a665a7 0 5 (162951414352494) box30328_24_gram474 box30328_24_gram485
private theorem box30328_24_gram473_checked : box30328_24_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram473_run box30328_24_gram473_left_eq box30328_24_gram473_right_eq box30328_24_gram474_checked box30328_24_gram485_checked

def box30328_24_gram153 : Tree 12 := .split 0 0x0 5 7 (-125856929412092) box30328_24_gram154 box30328_24_gram473
private theorem box30328_24_gram153_checked : box30328_24_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram153_run box30328_24_gram153_left_eq box30328_24_gram153_right_eq box30328_24_gram154_checked box30328_24_gram473_checked

def box30328_24_gram537 : Tree 12 := .split 1 0x65a7 0 5 (140224205541154) box30328_24_gram538 box30328_24_gram557
private theorem box30328_24_gram537_checked : box30328_24_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram523_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram537_run box30328_24_gram537_left_eq box30328_24_gram537_right_eq box30328_24_gram538_checked box30328_24_gram557_checked

def box30328_24_gram523 : Tree 12 := .split 1 0x8073 5 7 (-167131380693633) box30328_24_gram524 box30328_24_gram537
private theorem box30328_24_gram523_checked : box30328_24_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram522_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram523_run box30328_24_gram523_left_eq box30328_24_gram523_right_eq box30328_24_gram524_checked box30328_24_gram537_checked

def box30328_24_gram522 : Tree 12 := .split 0 0x0 0 7 (162951414352494) box30328_24_gram523 box30328_24_gram574
private theorem box30328_24_gram522_checked : box30328_24_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram521_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram522_run box30328_24_gram522_left_eq box30328_24_gram522_right_eq box30328_24_gram523_checked box30328_24_gram574_checked

def box30328_24_gram521 : Tree 12 := .split 0 0x0 0 5 (162951414352494) box30328_24_gram522 box30328_24_gram575
private theorem box30328_24_gram521_checked : box30328_24_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram520_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram521_run box30328_24_gram521_left_eq box30328_24_gram521_right_eq box30328_24_gram522_checked box30328_24_gram575_checked

def box30328_24_gram520 : Tree 12 := .split 7 0x72a6a67272a6a67272a6a0737230 5 7 (-125856929412092) box30328_24_gram521 box30328_24_gram586
private theorem box30328_24_gram520_checked : box30328_24_gram520.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram520_run box30328_24_gram520_left_eq box30328_24_gram520_right_eq box30328_24_gram521_checked box30328_24_gram586_checked

def box30328_24_gram152 : Tree 12 := .split 1 0x4051 0 7 (117496996729815) box30328_24_gram153 box30328_24_gram520
private theorem box30328_24_gram152_checked : box30328_24_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram152_run box30328_24_gram152_left_eq box30328_24_gram152_right_eq box30328_24_gram153_checked box30328_24_gram520_checked

def box30328_24_gram0 : Tree 12 := .split 3 0x65a263a254b1 0 5 (117496996729815) box30328_24_gram1 box30328_24_gram152
private theorem box30328_24_gram0_checked : box30328_24_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_start = true :=
  Tree.checkToFrom_split_eq box30328_24_gram0_run box30328_24_gram0_left_eq box30328_24_gram0_right_eq box30328_24_gram1_checked box30328_24_gram152_checked

def box30328_24 : CoherenceTree 12 := .box box30328_24_gram0

theorem box30328_24_checked : box30328_24.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (208221114021707, 208405831975173) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208405831975173)) (t := box30328_24_gram0)
    box30328_24_start_eq box30328_24_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
