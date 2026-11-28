module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram220
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram270
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram282
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram290
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram309
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram324
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram333
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram354
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram361
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram372
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram379
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram422
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram440
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram457
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram474
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram475
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.box30328_20_gram486

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_20_gram10 : Tree 12 := .split 2 0xa1b5ba75 0 5 (93128684350646) box30328_20_gram11 box30328_20_gram30
private theorem box30328_20_gram10_checked : box30328_20_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram9_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram10_run box30328_20_gram10_left_eq box30328_20_gram10_right_eq box30328_20_gram11_checked box30328_20_gram30_checked

def box30328_20_gram9 : Tree 12 := .split 1 0x7230 5 7 (-165395113538820) box30328_20_gram10 box30328_20_gram55
private theorem box30328_20_gram9_checked : box30328_20_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram9_run box30328_20_gram9_left_eq box30328_20_gram9_right_eq box30328_20_gram10_checked box30328_20_gram55_checked

def box30328_20_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (70221029188514) box30328_20_gram6 box30328_20_gram9
private theorem box30328_20_gram5_checked : box30328_20_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram5_run box30328_20_gram5_left_eq box30328_20_gram5_right_eq box30328_20_gram6_checked box30328_20_gram9_checked

def box30328_20_gram3 : Tree 12 := .split 0 0x0 0 5 (70221029188514) box30328_20_gram4 box30328_20_gram5
private theorem box30328_20_gram3_checked : box30328_20_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram3_run box30328_20_gram3_left_eq box30328_20_gram3_right_eq box30328_20_gram4_checked box30328_20_gram5_checked

def box30328_20_gram2 : Tree 12 := .split 0 0x0 5 7 (-123123266916333) box30328_20_gram3 box30328_20_gram68
private theorem box30328_20_gram2_checked : box30328_20_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram2_run box30328_20_gram2_left_eq box30328_20_gram2_right_eq box30328_20_gram3_checked box30328_20_gram68_checked

def box30328_20_gram77 : Tree 12 := .split 0 0x0 5 7 (-165395113538820) box30328_20_gram78 box30328_20_gram101
private theorem box30328_20_gram77_checked : box30328_20_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram75_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram77_run box30328_20_gram77_left_eq box30328_20_gram77_right_eq box30328_20_gram78_checked box30328_20_gram101_checked

def box30328_20_gram75 : Tree 12 := .split 1 0x8073 0 5 (70221029188514) box30328_20_gram76 box30328_20_gram77
private theorem box30328_20_gram75_checked : box30328_20_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram74_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram75_run box30328_20_gram75_left_eq box30328_20_gram75_right_eq box30328_20_gram76_checked box30328_20_gram77_checked

def box30328_20_gram74 : Tree 12 := .split 0 0x0 0 7 (161851649837042) box30328_20_gram75 box30328_20_gram120
private theorem box30328_20_gram74_checked : box30328_20_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram73_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram74_run box30328_20_gram74_left_eq box30328_20_gram74_right_eq box30328_20_gram75_checked box30328_20_gram120_checked

def box30328_20_gram73 : Tree 12 := .split 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230 5 7 (-123123266916333) box30328_20_gram74 box30328_20_gram121
private theorem box30328_20_gram73_checked : box30328_20_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram73_run box30328_20_gram73_left_eq box30328_20_gram73_right_eq box30328_20_gram74_checked box30328_20_gram121_checked

def box30328_20_gram1 : Tree 12 := .split 1 0xb051 0 7 (116036339512778) box30328_20_gram2 box30328_20_gram73
private theorem box30328_20_gram1_checked : box30328_20_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram1_run box30328_20_gram1_left_eq box30328_20_gram1_right_eq box30328_20_gram2_checked box30328_20_gram73_checked

def box30328_20_gram153 : Tree 12 := .split 1 0x2150 0 7 (93128684350646) box30328_20_gram154 box30328_20_gram167
private theorem box30328_20_gram153_checked : box30328_20_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram153_run box30328_20_gram153_left_eq box30328_20_gram153_right_eq box30328_20_gram154_checked box30328_20_gram167_checked

def box30328_20_gram152 : Tree 12 := .split 2 0xa1b5ba75 0 5 (138943994674910) box30328_20_gram153 box30328_20_gram192
private theorem box30328_20_gram152_checked : box30328_20_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram152_run box30328_20_gram152_left_eq box30328_20_gram152_right_eq box30328_20_gram153_checked box30328_20_gram192_checked

def box30328_20_gram219 : Tree 12 := .split 0 0x0 0 5 (138943994674910) box30328_20_gram220 box30328_20_gram233
private theorem box30328_20_gram219_checked : box30328_20_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram219_run box30328_20_gram219_left_eq box30328_20_gram219_right_eq box30328_20_gram220_checked box30328_20_gram233_checked

def box30328_20_gram151 : Tree 12 := .split 0 0x0 5 7 (-165395113538820) box30328_20_gram152 box30328_20_gram219
private theorem box30328_20_gram151_checked : box30328_20_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram151_run box30328_20_gram151_left_eq box30328_20_gram151_right_eq box30328_20_gram152_checked box30328_20_gram219_checked

def box30328_20_gram135 : Tree 12 := .split 0 0x0 0 7 (70221029188514) box30328_20_gram136 box30328_20_gram151
private theorem box30328_20_gram135_checked : box30328_20_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram135_run box30328_20_gram135_left_eq box30328_20_gram135_right_eq box30328_20_gram136_checked box30328_20_gram151_checked

def box30328_20_gram254 : Tree 12 := .split 4 0xa051a1b5b2a5ba75 0 5 (184759304999174) box30328_20_gram255 box30328_20_gram270
private theorem box30328_20_gram254_checked : box30328_20_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram253_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram254_run box30328_20_gram254_left_eq box30328_20_gram254_right_eq box30328_20_gram255_checked box30328_20_gram270_checked

def box30328_20_gram289 : Tree 12 := .split 4 0x6120a152b2512150 0 7 (47313374026382) box30328_20_gram290 box30328_20_gram295
private theorem box30328_20_gram289_checked : box30328_20_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram281_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram289_run box30328_20_gram289_left_eq box30328_20_gram289_right_eq box30328_20_gram290_checked box30328_20_gram295_checked

def box30328_20_gram281 : Tree 12 := .split 0 0x0 0 5 (184759304999174) box30328_20_gram282 box30328_20_gram289
private theorem box30328_20_gram281_checked : box30328_20_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram253_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram281_run box30328_20_gram281_left_eq box30328_20_gram281_right_eq box30328_20_gram282_checked box30328_20_gram289_checked

def box30328_20_gram253 : Tree 12 := .split 0 0x0 5 7 (-165395113538820) box30328_20_gram254 box30328_20_gram281
private theorem box30328_20_gram253_checked : box30328_20_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram252_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram253_run box30328_20_gram253_left_eq box30328_20_gram253_right_eq box30328_20_gram254_checked box30328_20_gram281_checked

def box30328_20_gram323 : Tree 12 := .split 0 0x0 0 7 (93128684350646) box30328_20_gram324 box30328_20_gram333
private theorem box30328_20_gram323_checked : box30328_20_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram323_run box30328_20_gram323_left_eq box30328_20_gram323_right_eq box30328_20_gram324_checked box30328_20_gram333_checked

def box30328_20_gram353 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram354 box30328_20_gram361
private theorem box30328_20_gram353_checked : box30328_20_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram352_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram353_run box30328_20_gram353_left_eq box30328_20_gram353_right_eq box30328_20_gram354_checked box30328_20_gram361_checked

def box30328_20_gram352 : Tree 12 := .split 0 0x0 0 7 (93128684350646) box30328_20_gram353 box30328_20_gram372
private theorem box30328_20_gram352_checked : box30328_20_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram322_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram352_run box30328_20_gram352_left_eq box30328_20_gram352_right_eq box30328_20_gram353_checked box30328_20_gram372_checked

def box30328_20_gram322 : Tree 12 := .split 0 0x0 0 5 (184759304999174) box30328_20_gram323 box30328_20_gram352
private theorem box30328_20_gram322_checked : box30328_20_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram308_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram322_run box30328_20_gram322_left_eq box30328_20_gram322_right_eq box30328_20_gram323_checked box30328_20_gram352_checked

def box30328_20_gram308 : Tree 12 := .split 1 0xa073 5 7 (-165395113538820) box30328_20_gram309 box30328_20_gram322
private theorem box30328_20_gram308_checked : box30328_20_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram308_run box30328_20_gram308_left_eq box30328_20_gram308_right_eq box30328_20_gram309_checked box30328_20_gram322_checked

def box30328_20_gram252 : Tree 12 := .split 0 0x0 0 7 (70221029188514) box30328_20_gram253 box30328_20_gram308
private theorem box30328_20_gram252_checked : box30328_20_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram252_run box30328_20_gram252_left_eq box30328_20_gram252_right_eq box30328_20_gram253_checked box30328_20_gram308_checked

def box30328_20_gram134 : Tree 12 := .split 0 0x0 0 5 (161851649837042) box30328_20_gram135 box30328_20_gram252
private theorem box30328_20_gram134_checked : box30328_20_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram134_run box30328_20_gram134_left_eq box30328_20_gram134_right_eq box30328_20_gram135_checked box30328_20_gram252_checked

def box30328_20_gram133 : Tree 12 := .split 0 0x0 5 7 (-123123266916333) box30328_20_gram134 box30328_20_gram379
private theorem box30328_20_gram133_checked : box30328_20_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram133_run box30328_20_gram133_left_eq box30328_20_gram133_right_eq box30328_20_gram134_checked box30328_20_gram379_checked

def box30328_20_gram439 : Tree 12 := .split 1 0x65a7 0 5 (138943994674910) box30328_20_gram440 box30328_20_gram457
private theorem box30328_20_gram439_checked : box30328_20_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram421_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram439_run box30328_20_gram439_left_eq box30328_20_gram439_right_eq box30328_20_gram440_checked box30328_20_gram457_checked

def box30328_20_gram421 : Tree 12 := .split 1 0x8073 5 7 (-165395113538820) box30328_20_gram422 box30328_20_gram439
private theorem box30328_20_gram421_checked : box30328_20_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram420_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram421_run box30328_20_gram421_left_eq box30328_20_gram421_right_eq box30328_20_gram422_checked box30328_20_gram439_checked

def box30328_20_gram420 : Tree 12 := .split 0 0x0 0 7 (161851649837042) box30328_20_gram421 box30328_20_gram474
private theorem box30328_20_gram420_checked : box30328_20_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram419_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram420_run box30328_20_gram420_left_eq box30328_20_gram420_right_eq box30328_20_gram421_checked box30328_20_gram474_checked

def box30328_20_gram419 : Tree 12 := .split 0 0x0 0 5 (161851649837042) box30328_20_gram420 box30328_20_gram475
private theorem box30328_20_gram419_checked : box30328_20_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram418_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram419_run box30328_20_gram419_left_eq box30328_20_gram419_right_eq box30328_20_gram420_checked box30328_20_gram475_checked

def box30328_20_gram418 : Tree 12 := .split 15 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230 5 7 (-123123266916333) box30328_20_gram419 box30328_20_gram486
private theorem box30328_20_gram418_checked : box30328_20_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram418_run box30328_20_gram418_left_eq box30328_20_gram418_right_eq box30328_20_gram419_checked box30328_20_gram486_checked

def box30328_20_gram132 : Tree 12 := .split 1 0xa052 0 7 (116036339512778) box30328_20_gram133 box30328_20_gram418
private theorem box30328_20_gram132_checked : box30328_20_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram132_run box30328_20_gram132_left_eq box30328_20_gram132_right_eq box30328_20_gram133_checked box30328_20_gram418_checked

def box30328_20_gram0 : Tree 12 := .split 3 0x65a254b16320 0 5 (116036339512778) box30328_20_gram1 box30328_20_gram132
private theorem box30328_20_gram0_checked : box30328_20_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_start = true :=
  Tree.checkToFrom_split_eq box30328_20_gram0_run box30328_20_gram0_left_eq box30328_20_gram0_right_eq box30328_20_gram1_checked box30328_20_gram132_checked

def box30328_20 : CoherenceTree 12 := .box box30328_20_gram0

theorem box30328_20_checked : box30328_20.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (207482242207841, 207666960161307) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207666960161307)) (t := box30328_20_gram0)
    box30328_20_start_eq box30328_20_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
