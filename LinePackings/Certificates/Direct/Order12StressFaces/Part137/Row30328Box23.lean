module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram202
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram234
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram282
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram287
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram310
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram313
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram326
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram342
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram352
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram360
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram371
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram379
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram394
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram411
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram434
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram441
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram452
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram460
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram469
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram508
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram522
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram541
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram558
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram559
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.box30328_23_gram570

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_23_gram28 : Tree 12 := .split 1 0x2150 0 7 (94359057447178) box30328_23_gram29 box30328_23_gram40
private theorem box30328_23_gram28_checked : box30328_23_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram12_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram28_run box30328_23_gram28_left_eq box30328_23_gram28_right_eq box30328_23_gram29_checked box30328_23_gram40_checked

def box30328_23_gram12 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (94359057447178) box30328_23_gram13 box30328_23_gram28
private theorem box30328_23_gram12_checked : box30328_23_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram12_run box30328_23_gram12_left_eq box30328_23_gram12_right_eq box30328_23_gram13_checked box30328_23_gram28_checked

def box30328_23_gram11 : Tree 12 := .split 1 0x7230 5 7 (-166691653488424) box30328_23_gram12 box30328_23_gram61
private theorem box30328_23_gram11_checked : box30328_23_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram11_run box30328_23_gram11_left_eq box30328_23_gram11_right_eq box30328_23_gram12_checked box30328_23_gram61_checked

def box30328_23_gram5 : Tree 12 := .split 1 0x2150 0 7 (71586646132273) box30328_23_gram6 box30328_23_gram11
private theorem box30328_23_gram5_checked : box30328_23_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram5_run box30328_23_gram5_left_eq box30328_23_gram5_right_eq box30328_23_gram6_checked box30328_23_gram11_checked

def box30328_23_gram3 : Tree 12 := .split 0 0x0 0 5 (71586646132273) box30328_23_gram4 box30328_23_gram5
private theorem box30328_23_gram3_checked : box30328_23_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram3_run box30328_23_gram3_left_eq box30328_23_gram3_right_eq box30328_23_gram4_checked box30328_23_gram5_checked

def box30328_23_gram2 : Tree 12 := .split 0 0x0 5 7 (-125162192955141) box30328_23_gram3 box30328_23_gram76
private theorem box30328_23_gram2_checked : box30328_23_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram2_run box30328_23_gram2_left_eq box30328_23_gram2_right_eq box30328_23_gram3_checked box30328_23_gram76_checked

def box30328_23_gram87 : Tree 12 := .split 0 0x0 5 7 (-166691653488424) box30328_23_gram88 box30328_23_gram111
private theorem box30328_23_gram87_checked : box30328_23_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram87_run box30328_23_gram87_left_eq box30328_23_gram87_right_eq box30328_23_gram88_checked box30328_23_gram111_checked

def box30328_23_gram85 : Tree 12 := .split 1 0x8073 0 5 (71586646132273) box30328_23_gram86 box30328_23_gram87
private theorem box30328_23_gram85_checked : box30328_23_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram84_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram85_run box30328_23_gram85_left_eq box30328_23_gram85_right_eq box30328_23_gram86_checked box30328_23_gram87_checked

def box30328_23_gram84 : Tree 12 := .split 0 0x0 0 7 (162676291391895) box30328_23_gram85 box30328_23_gram138
private theorem box30328_23_gram84_checked : box30328_23_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram84_run box30328_23_gram84_left_eq box30328_23_gram84_right_eq box30328_23_gram85_checked box30328_23_gram138_checked

def box30328_23_gram83 : Tree 12 := .split 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230 5 7 (-125162192955141) box30328_23_gram84 box30328_23_gram139
private theorem box30328_23_gram83_checked : box30328_23_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram83_run box30328_23_gram83_left_eq box30328_23_gram83_right_eq box30328_23_gram84_checked box30328_23_gram139_checked

def box30328_23_gram1 : Tree 12 := .split 0 0x0 0 7 (117131468762084) box30328_23_gram2 box30328_23_gram83
private theorem box30328_23_gram1_checked : box30328_23_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram1_run box30328_23_gram1_left_eq box30328_23_gram1_right_eq box30328_23_gram2_checked box30328_23_gram83_checked

def box30328_23_gram186 : Tree 12 := .split 0 0x0 5 7 (-187456383755066) box30328_23_gram187 box30328_23_gram202
private theorem box30328_23_gram186_checked : box30328_23_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram185_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram186_run box30328_23_gram186_left_eq box30328_23_gram186_right_eq box30328_23_gram187_checked box30328_23_gram202_checked

def box30328_23_gram205 : Tree 12 := .split 1 0x7230 5 7 (-187456383755066) box30328_23_gram206 box30328_23_gram221
private theorem box30328_23_gram205_checked : box30328_23_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram185_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram205_run box30328_23_gram205_left_eq box30328_23_gram205_right_eq box30328_23_gram206_checked box30328_23_gram221_checked

def box30328_23_gram185 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (94359057447178) box30328_23_gram186 box30328_23_gram205
private theorem box30328_23_gram185_checked : box30328_23_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram185_run box30328_23_gram185_left_eq box30328_23_gram185_right_eq box30328_23_gram186_checked box30328_23_gram205_checked

def box30328_23_gram184 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (139903880076989) box30328_23_gram185 box30328_23_gram234
private theorem box30328_23_gram184_checked : box30328_23_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram184_run box30328_23_gram184_left_eq box30328_23_gram184_right_eq box30328_23_gram185_checked box30328_23_gram234_checked

def box30328_23_gram281 : Tree 12 := .split 1 0x2150 0 7 (94359057447178) box30328_23_gram282 box30328_23_gram287
private theorem box30328_23_gram281_checked : box30328_23_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram281_run box30328_23_gram281_left_eq box30328_23_gram281_right_eq box30328_23_gram282_checked box30328_23_gram287_checked

def box30328_23_gram267 : Tree 12 := .split 1 0x65a7 0 5 (139903880076989) box30328_23_gram268 box30328_23_gram281
private theorem box30328_23_gram267_checked : box30328_23_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram267_run box30328_23_gram267_left_eq box30328_23_gram267_right_eq box30328_23_gram268_checked box30328_23_gram281_checked

def box30328_23_gram183 : Tree 12 := .split 0 0x0 5 7 (-166691653488424) box30328_23_gram184 box30328_23_gram267
private theorem box30328_23_gram183_checked : box30328_23_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram183_run box30328_23_gram183_left_eq box30328_23_gram183_right_eq box30328_23_gram184_checked box30328_23_gram267_checked

def box30328_23_gram153 : Tree 12 := .split 0 0x0 0 7 (71586646132273) box30328_23_gram154 box30328_23_gram183
private theorem box30328_23_gram153_checked : box30328_23_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram153_run box30328_23_gram153_left_eq box30328_23_gram153_right_eq box30328_23_gram154_checked box30328_23_gram183_checked

def box30328_23_gram309 : Tree 12 := .split 5 0x6120a0b5b052a0512150 0 7 (48814234817367) box30328_23_gram310 box30328_23_gram313
private theorem box30328_23_gram309_checked : box30328_23_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram308_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram309_run box30328_23_gram309_left_eq box30328_23_gram309_right_eq box30328_23_gram310_checked box30328_23_gram313_checked

def box30328_23_gram308 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (185448702706801) box30328_23_gram309 box30328_23_gram326
private theorem box30328_23_gram308_checked : box30328_23_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram307_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram308_run box30328_23_gram308_left_eq box30328_23_gram308_right_eq box30328_23_gram309_checked box30328_23_gram326_checked

def box30328_23_gram359 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram360 box30328_23_gram371
private theorem box30328_23_gram359_checked : box30328_23_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram351_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram359_run box30328_23_gram359_left_eq box30328_23_gram359_right_eq box30328_23_gram360_checked box30328_23_gram371_checked

def box30328_23_gram351 : Tree 12 := .split 2 0xa1522150 0 7 (48814234817367) box30328_23_gram352 box30328_23_gram359
private theorem box30328_23_gram351_checked : box30328_23_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram341_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram351_run box30328_23_gram351_left_eq box30328_23_gram351_right_eq box30328_23_gram352_checked box30328_23_gram359_checked

def box30328_23_gram341 : Tree 12 := .split 0 0x0 0 5 (185448702706801) box30328_23_gram342 box30328_23_gram351
private theorem box30328_23_gram341_checked : box30328_23_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram307_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram341_run box30328_23_gram341_left_eq box30328_23_gram341_right_eq box30328_23_gram342_checked box30328_23_gram351_checked

def box30328_23_gram307 : Tree 12 := .split 0 0x0 5 7 (-166691653488424) box30328_23_gram308 box30328_23_gram341
private theorem box30328_23_gram307_checked : box30328_23_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram306_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram307_run box30328_23_gram307_left_eq box30328_23_gram307_right_eq box30328_23_gram308_checked box30328_23_gram341_checked

def box30328_23_gram393 : Tree 12 := .split 0 0x0 0 7 (94359057447178) box30328_23_gram394 box30328_23_gram411
private theorem box30328_23_gram393_checked : box30328_23_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram392_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram393_run box30328_23_gram393_left_eq box30328_23_gram393_right_eq box30328_23_gram394_checked box30328_23_gram411_checked

def box30328_23_gram433 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram434 box30328_23_gram441
private theorem box30328_23_gram433_checked : box30328_23_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram432_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram433_run box30328_23_gram433_left_eq box30328_23_gram433_right_eq box30328_23_gram434_checked box30328_23_gram441_checked

def box30328_23_gram432 : Tree 12 := .split 0 0x0 0 7 (94359057447178) box30328_23_gram433 box30328_23_gram452
private theorem box30328_23_gram432_checked : box30328_23_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram392_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram432_run box30328_23_gram432_left_eq box30328_23_gram432_right_eq box30328_23_gram433_checked box30328_23_gram452_checked

def box30328_23_gram392 : Tree 12 := .split 0 0x0 0 5 (185448702706801) box30328_23_gram393 box30328_23_gram432
private theorem box30328_23_gram392_checked : box30328_23_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram378_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram392_run box30328_23_gram392_left_eq box30328_23_gram392_right_eq box30328_23_gram393_checked box30328_23_gram432_checked

def box30328_23_gram378 : Tree 12 := .split 1 0xa073 5 7 (-166691653488424) box30328_23_gram379 box30328_23_gram392
private theorem box30328_23_gram378_checked : box30328_23_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram306_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram378_run box30328_23_gram378_left_eq box30328_23_gram378_right_eq box30328_23_gram379_checked box30328_23_gram392_checked

def box30328_23_gram306 : Tree 12 := .split 0 0x0 0 7 (71586646132273) box30328_23_gram307 box30328_23_gram378
private theorem box30328_23_gram306_checked : box30328_23_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram306_run box30328_23_gram306_left_eq box30328_23_gram306_right_eq box30328_23_gram307_checked box30328_23_gram378_checked

def box30328_23_gram152 : Tree 12 := .split 0 0x0 0 5 (162676291391895) box30328_23_gram153 box30328_23_gram306
private theorem box30328_23_gram152_checked : box30328_23_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram152_run box30328_23_gram152_left_eq box30328_23_gram152_right_eq box30328_23_gram153_checked box30328_23_gram306_checked

def box30328_23_gram459 : Tree 12 := .split 2 0x65b765a7 0 5 (162676291391895) box30328_23_gram460 box30328_23_gram469
private theorem box30328_23_gram459_checked : box30328_23_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram459_run box30328_23_gram459_left_eq box30328_23_gram459_right_eq box30328_23_gram460_checked box30328_23_gram469_checked

def box30328_23_gram151 : Tree 12 := .split 0 0x0 5 7 (-125162192955141) box30328_23_gram152 box30328_23_gram459
private theorem box30328_23_gram151_checked : box30328_23_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram151_run box30328_23_gram151_left_eq box30328_23_gram151_right_eq box30328_23_gram152_checked box30328_23_gram459_checked

def box30328_23_gram521 : Tree 12 := .split 1 0x65a7 0 5 (139903880076989) box30328_23_gram522 box30328_23_gram541
private theorem box30328_23_gram521_checked : box30328_23_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram507_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram521_run box30328_23_gram521_left_eq box30328_23_gram521_right_eq box30328_23_gram522_checked box30328_23_gram541_checked

def box30328_23_gram507 : Tree 12 := .split 1 0x8073 5 7 (-166691653488424) box30328_23_gram508 box30328_23_gram521
private theorem box30328_23_gram507_checked : box30328_23_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram506_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram507_run box30328_23_gram507_left_eq box30328_23_gram507_right_eq box30328_23_gram508_checked box30328_23_gram521_checked

def box30328_23_gram506 : Tree 12 := .split 0 0x0 0 7 (162676291391895) box30328_23_gram507 box30328_23_gram558
private theorem box30328_23_gram506_checked : box30328_23_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram505_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram506_run box30328_23_gram506_left_eq box30328_23_gram506_right_eq box30328_23_gram507_checked box30328_23_gram558_checked

def box30328_23_gram505 : Tree 12 := .split 0 0x0 0 5 (162676291391895) box30328_23_gram506 box30328_23_gram559
private theorem box30328_23_gram505_checked : box30328_23_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram504_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram505_run box30328_23_gram505_left_eq box30328_23_gram505_right_eq box30328_23_gram506_checked box30328_23_gram559_checked

def box30328_23_gram504 : Tree 12 := .split 7 0x72a6a67272a6a67272a6a0737230 5 7 (-125162192955141) box30328_23_gram505 box30328_23_gram570
private theorem box30328_23_gram504_checked : box30328_23_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram504_run box30328_23_gram504_left_eq box30328_23_gram504_right_eq box30328_23_gram505_checked box30328_23_gram570_checked

def box30328_23_gram150 : Tree 12 := .split 1 0x4051 0 7 (117131468762084) box30328_23_gram151 box30328_23_gram504
private theorem box30328_23_gram150_checked : box30328_23_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram150_run box30328_23_gram150_left_eq box30328_23_gram150_right_eq box30328_23_gram151_checked box30328_23_gram504_checked

def box30328_23_gram0 : Tree 12 := .split 3 0x65a263a254b1 0 5 (117131468762084) box30328_23_gram1 box30328_23_gram150
private theorem box30328_23_gram0_checked : box30328_23_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_start = true :=
  Tree.checkToFrom_split_eq box30328_23_gram0_run box30328_23_gram0_left_eq box30328_23_gram0_right_eq box30328_23_gram1_checked box30328_23_gram150_checked

def box30328_23 : CoherenceTree 12 := .box box30328_23_gram0

theorem box30328_23_checked : box30328_23.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (208036396068240, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (208036396068240, 208221114021707)) (t := box30328_23_gram0)
    box30328_23_start_eq box30328_23_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
