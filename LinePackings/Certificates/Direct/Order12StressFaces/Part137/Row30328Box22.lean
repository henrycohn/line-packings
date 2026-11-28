module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram182
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram213
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram256
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram266
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram294
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram297
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram308
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram322
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram332
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram340
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram347
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram355
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram370
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram385
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram406
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram413
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram424
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram431
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram476
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram490
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram509
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram526
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram527
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.box30328_22_gram538

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_22_gram34 : Tree 12 := .split 1 0x2150 0 7 (93948630028776) box30328_22_gram35 box30328_22_gram44
private theorem box30328_22_gram34_checked : box30328_22_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram12_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram34_run box30328_22_gram34_left_eq box30328_22_gram34_right_eq box30328_22_gram35_checked box30328_22_gram44_checked

def box30328_22_gram12 : Tree 12 := .split 2 0xa1b5ba75 0 5 (93948630028776) box30328_22_gram13 box30328_22_gram34
private theorem box30328_22_gram12_checked : box30328_22_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram12_run box30328_22_gram12_left_eq box30328_22_gram12_right_eq box30328_22_gram13_checked box30328_22_gram34_checked

def box30328_22_gram11 : Tree 12 := .split 1 0x7230 5 7 (-166255716338878) box30328_22_gram12 box30328_22_gram65
private theorem box30328_22_gram11_checked : box30328_22_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram11_run box30328_22_gram11_left_eq box30328_22_gram11_right_eq box30328_22_gram12_checked box30328_22_gram65_checked

def box30328_22_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (71131076820883) box30328_22_gram6 box30328_22_gram11
private theorem box30328_22_gram5_checked : box30328_22_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram5_run box30328_22_gram5_left_eq box30328_22_gram5_right_eq box30328_22_gram6_checked box30328_22_gram11_checked

def box30328_22_gram3 : Tree 12 := .split 0 0x0 0 5 (71131076820883) box30328_22_gram4 box30328_22_gram5
private theorem box30328_22_gram3_checked : box30328_22_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram3_run box30328_22_gram3_left_eq box30328_22_gram3_right_eq box30328_22_gram4_checked box30328_22_gram5_checked

def box30328_22_gram2 : Tree 12 := .split 0 0x0 5 7 (-124475036609516) box30328_22_gram3 box30328_22_gram80
private theorem box30328_22_gram2_checked : box30328_22_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram2_run box30328_22_gram2_left_eq box30328_22_gram2_right_eq box30328_22_gram3_checked box30328_22_gram80_checked

def box30328_22_gram91 : Tree 12 := .split 1 0x8073 5 7 (-166255716338878) box30328_22_gram92 box30328_22_gram113
private theorem box30328_22_gram91_checked : box30328_22_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram90_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram91_run box30328_22_gram91_left_eq box30328_22_gram91_right_eq box30328_22_gram92_checked box30328_22_gram113_checked

def box30328_22_gram90 : Tree 12 := .split 0 0x0 0 7 (162401289652454) box30328_22_gram91 box30328_22_gram140
private theorem box30328_22_gram90_checked : box30328_22_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram90_run box30328_22_gram90_left_eq box30328_22_gram90_right_eq box30328_22_gram91_checked box30328_22_gram140_checked

def box30328_22_gram88 : Tree 12 := .split 0 0x0 0 5 (71131076820883) box30328_22_gram89 box30328_22_gram90
private theorem box30328_22_gram88_checked : box30328_22_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram88_run box30328_22_gram88_left_eq box30328_22_gram88_right_eq box30328_22_gram89_checked box30328_22_gram90_checked

def box30328_22_gram87 : Tree 12 := .split 9 0x72a6a67272a6a67272a6a67272a6a0737230 5 7 (-124475036609516) box30328_22_gram88 box30328_22_gram141
private theorem box30328_22_gram87_checked : box30328_22_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram87_run box30328_22_gram87_left_eq box30328_22_gram87_right_eq box30328_22_gram88_checked box30328_22_gram141_checked

def box30328_22_gram1 : Tree 12 := .split 1 0xb051 0 7 (116766183236669) box30328_22_gram2 box30328_22_gram87
private theorem box30328_22_gram1_checked : box30328_22_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram1_run box30328_22_gram1_left_eq box30328_22_gram1_right_eq box30328_22_gram2_checked box30328_22_gram87_checked

def box30328_22_gram181 : Tree 12 := .split 0 0x0 0 5 (139583736444561) box30328_22_gram182 box30328_22_gram195
private theorem box30328_22_gram181_checked : box30328_22_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram181_run box30328_22_gram181_left_eq box30328_22_gram181_right_eq box30328_22_gram182_checked box30328_22_gram195_checked

def box30328_22_gram212 : Tree 12 := .split 1 0x7230 0 5 (139583736444561) box30328_22_gram213 box30328_22_gram242
private theorem box30328_22_gram212_checked : box30328_22_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram212_run box30328_22_gram212_left_eq box30328_22_gram212_right_eq box30328_22_gram213_checked box30328_22_gram242_checked

def box30328_22_gram180 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 7 (93948630028776) box30328_22_gram181 box30328_22_gram212
private theorem box30328_22_gram180_checked : box30328_22_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram180_run box30328_22_gram180_left_eq box30328_22_gram180_right_eq box30328_22_gram181_checked box30328_22_gram212_checked

def box30328_22_gram265 : Tree 12 := .split 2 0xa0737230 0 5 (139583736444561) box30328_22_gram266 box30328_22_gram273
private theorem box30328_22_gram265_checked : box30328_22_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram265_run box30328_22_gram265_left_eq box30328_22_gram265_right_eq box30328_22_gram266_checked box30328_22_gram273_checked

def box30328_22_gram255 : Tree 12 := .split 2 0x65a7ba75 0 7 (93948630028776) box30328_22_gram256 box30328_22_gram265
private theorem box30328_22_gram255_checked : box30328_22_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram255_run box30328_22_gram255_left_eq box30328_22_gram255_right_eq box30328_22_gram256_checked box30328_22_gram265_checked

def box30328_22_gram179 : Tree 12 := .split 0 0x0 5 7 (-166255716338878) box30328_22_gram180 box30328_22_gram255
private theorem box30328_22_gram179_checked : box30328_22_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram179_run box30328_22_gram179_left_eq box30328_22_gram179_right_eq box30328_22_gram180_checked box30328_22_gram255_checked

def box30328_22_gram155 : Tree 12 := .split 0 0x0 0 7 (71131076820883) box30328_22_gram156 box30328_22_gram179
private theorem box30328_22_gram155_checked : box30328_22_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram154_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram155_run box30328_22_gram155_left_eq box30328_22_gram155_right_eq box30328_22_gram156_checked box30328_22_gram179_checked

def box30328_22_gram293 : Tree 12 := .split 5 0x6120a0b5b052a0512150 0 7 (48313523612990) box30328_22_gram294 box30328_22_gram297
private theorem box30328_22_gram293_checked : box30328_22_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram293_run box30328_22_gram293_left_eq box30328_22_gram293_right_eq box30328_22_gram294_checked box30328_22_gram297_checked

def box30328_22_gram292 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (185218842860347) box30328_22_gram293 box30328_22_gram308
private theorem box30328_22_gram292_checked : box30328_22_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram291_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram292_run box30328_22_gram292_left_eq box30328_22_gram292_right_eq box30328_22_gram293_checked box30328_22_gram308_checked

def box30328_22_gram339 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram340 box30328_22_gram347
private theorem box30328_22_gram339_checked : box30328_22_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram331_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram339_run box30328_22_gram339_left_eq box30328_22_gram339_right_eq box30328_22_gram340_checked box30328_22_gram347_checked

def box30328_22_gram331 : Tree 12 := .split 3 0x6120a1522150 0 7 (48313523612990) box30328_22_gram332 box30328_22_gram339
private theorem box30328_22_gram331_checked : box30328_22_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram321_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram331_run box30328_22_gram331_left_eq box30328_22_gram331_right_eq box30328_22_gram332_checked box30328_22_gram339_checked

def box30328_22_gram321 : Tree 12 := .split 0 0x0 0 5 (185218842860347) box30328_22_gram322 box30328_22_gram331
private theorem box30328_22_gram321_checked : box30328_22_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram291_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram321_run box30328_22_gram321_left_eq box30328_22_gram321_right_eq box30328_22_gram322_checked box30328_22_gram331_checked

def box30328_22_gram291 : Tree 12 := .split 0 0x0 5 7 (-166255716338878) box30328_22_gram292 box30328_22_gram321
private theorem box30328_22_gram291_checked : box30328_22_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram290_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram291_run box30328_22_gram291_left_eq box30328_22_gram291_right_eq box30328_22_gram292_checked box30328_22_gram321_checked

def box30328_22_gram369 : Tree 12 := .split 0 0x0 0 7 (93948630028776) box30328_22_gram370 box30328_22_gram385
private theorem box30328_22_gram369_checked : box30328_22_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram368_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram369_run box30328_22_gram369_left_eq box30328_22_gram369_right_eq box30328_22_gram370_checked box30328_22_gram385_checked

def box30328_22_gram405 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram406 box30328_22_gram413
private theorem box30328_22_gram405_checked : box30328_22_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram404_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram405_run box30328_22_gram405_left_eq box30328_22_gram405_right_eq box30328_22_gram406_checked box30328_22_gram413_checked

def box30328_22_gram404 : Tree 12 := .split 0 0x0 0 7 (93948630028776) box30328_22_gram405 box30328_22_gram424
private theorem box30328_22_gram404_checked : box30328_22_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram368_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram404_run box30328_22_gram404_left_eq box30328_22_gram404_right_eq box30328_22_gram405_checked box30328_22_gram424_checked

def box30328_22_gram368 : Tree 12 := .split 0 0x0 0 5 (185218842860347) box30328_22_gram369 box30328_22_gram404
private theorem box30328_22_gram368_checked : box30328_22_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram354_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram368_run box30328_22_gram368_left_eq box30328_22_gram368_right_eq box30328_22_gram369_checked box30328_22_gram404_checked

def box30328_22_gram354 : Tree 12 := .split 1 0xa073 5 7 (-166255716338878) box30328_22_gram355 box30328_22_gram368
private theorem box30328_22_gram354_checked : box30328_22_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram290_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram354_run box30328_22_gram354_left_eq box30328_22_gram354_right_eq box30328_22_gram355_checked box30328_22_gram368_checked

def box30328_22_gram290 : Tree 12 := .split 0 0x0 0 7 (71131076820883) box30328_22_gram291 box30328_22_gram354
private theorem box30328_22_gram290_checked : box30328_22_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram154_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram290_run box30328_22_gram290_left_eq box30328_22_gram290_right_eq box30328_22_gram291_checked box30328_22_gram354_checked

def box30328_22_gram154 : Tree 12 := .split 0 0x0 0 5 (162401289652454) box30328_22_gram155 box30328_22_gram290
private theorem box30328_22_gram154_checked : box30328_22_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram153_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram154_run box30328_22_gram154_left_eq box30328_22_gram154_right_eq box30328_22_gram155_checked box30328_22_gram290_checked

def box30328_22_gram153 : Tree 12 := .split 0 0x0 5 7 (-124475036609516) box30328_22_gram154 box30328_22_gram431
private theorem box30328_22_gram153_checked : box30328_22_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram153_run box30328_22_gram153_left_eq box30328_22_gram153_right_eq box30328_22_gram154_checked box30328_22_gram431_checked

def box30328_22_gram489 : Tree 12 := .split 1 0x65a7 0 5 (139583736444561) box30328_22_gram490 box30328_22_gram509
private theorem box30328_22_gram489_checked : box30328_22_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram475_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram489_run box30328_22_gram489_left_eq box30328_22_gram489_right_eq box30328_22_gram490_checked box30328_22_gram509_checked

def box30328_22_gram475 : Tree 12 := .split 1 0x8073 5 7 (-166255716338878) box30328_22_gram476 box30328_22_gram489
private theorem box30328_22_gram475_checked : box30328_22_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram474_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram475_run box30328_22_gram475_left_eq box30328_22_gram475_right_eq box30328_22_gram476_checked box30328_22_gram489_checked

def box30328_22_gram474 : Tree 12 := .split 0 0x0 0 7 (162401289652454) box30328_22_gram475 box30328_22_gram526
private theorem box30328_22_gram474_checked : box30328_22_gram474.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram473_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram474_run box30328_22_gram474_left_eq box30328_22_gram474_right_eq box30328_22_gram475_checked box30328_22_gram526_checked

def box30328_22_gram473 : Tree 12 := .split 0 0x0 0 5 (162401289652454) box30328_22_gram474 box30328_22_gram527
private theorem box30328_22_gram473_checked : box30328_22_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram472_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram473_run box30328_22_gram473_left_eq box30328_22_gram473_right_eq box30328_22_gram474_checked box30328_22_gram527_checked

def box30328_22_gram472 : Tree 12 := .split 9 0x72a6a67272a6a67272a6a67272a6a0737230 5 7 (-124475036609516) box30328_22_gram473 box30328_22_gram538
private theorem box30328_22_gram472_checked : box30328_22_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram472_run box30328_22_gram472_left_eq box30328_22_gram472_right_eq box30328_22_gram473_checked box30328_22_gram538_checked

def box30328_22_gram152 : Tree 12 := .split 0 0x0 0 7 (116766183236669) box30328_22_gram153 box30328_22_gram472
private theorem box30328_22_gram152_checked : box30328_22_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram152_run box30328_22_gram152_left_eq box30328_22_gram152_right_eq box30328_22_gram153_checked box30328_22_gram472_checked

def box30328_22_gram0 : Tree 12 := .split 2 0x65a263a2 0 5 (116766183236669) box30328_22_gram1 box30328_22_gram152
private theorem box30328_22_gram0_checked : box30328_22_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_start = true :=
  Tree.checkToFrom_split_eq box30328_22_gram0_run box30328_22_gram0_left_eq box30328_22_gram0_right_eq box30328_22_gram1_checked box30328_22_gram152_checked

def box30328_22 : CoherenceTree 12 := .box box30328_22_gram0

theorem box30328_22_checked : box30328_22.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (207851678114774, 208036396068240) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208036396068240)) (t := box30328_22_gram0)
    box30328_22_start_eq box30328_22_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
