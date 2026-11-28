module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram6
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram21
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram34
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram56
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram69
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram92
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram121
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram138
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram157
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram177
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram198
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram219
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram229
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram248
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram275
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram294
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram315
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram325
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram348
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram363
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram387
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram412
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram421
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram473
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram492
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram511
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram519
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram530
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram539
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram542
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram549
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram566
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram595
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram637
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram650
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram667
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram687
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram710
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram721
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram742
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram747
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram766
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram781
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram794
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram801
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram804
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram821
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.box36647_11_gram838

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_11_gram20 : Tree 11 := .split 7 0x21a6615221a661949154a2659564 4 5 (24707699522148) box36647_11_gram21 box36647_11_gram34
private theorem box36647_11_gram20_checked : box36647_11_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram20_run box36647_11_gram20_left_eq box36647_11_gram20_right_eq box36647_11_gram21_checked box36647_11_gram34_checked

def box36647_11_gram55 : Tree 11 := .split 2 0x42a6a265 4 5 (24707699522148) box36647_11_gram56 box36647_11_gram69
private theorem box36647_11_gram55_checked : box36647_11_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram55_run box36647_11_gram55_left_eq box36647_11_gram55_right_eq box36647_11_gram56_checked box36647_11_gram69_checked

def box36647_11_gram19 : Tree 11 := .split 0 0x0 5 6 (74612961007904) box36647_11_gram20 box36647_11_gram55
private theorem box36647_11_gram19_checked : box36647_11_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram19_run box36647_11_gram19_left_eq box36647_11_gram19_right_eq box36647_11_gram20_checked box36647_11_gram55_checked

def box36647_11_gram5 : Tree 11 := .split 2 0xa4968694 5 6 (49660330265026) box36647_11_gram6 box36647_11_gram19
private theorem box36647_11_gram5_checked : box36647_11_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram5_run box36647_11_gram5_left_eq box36647_11_gram5_right_eq box36647_11_gram6_checked box36647_11_gram19_checked

def box36647_11_gram4 : Tree 11 := .split 1 0x4251 4 6 (-149470853236540) box36647_11_gram5 box36647_11_gram92
private theorem box36647_11_gram4_checked : box36647_11_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram4_run box36647_11_gram4_left_eq box36647_11_gram4_right_eq box36647_11_gram5_checked box36647_11_gram92_checked

def box36647_11_gram137 : Tree 11 := .split 0 0x0 5 6 (74612961007904) box36647_11_gram138 box36647_11_gram157
private theorem box36647_11_gram137_checked : box36647_11_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram136_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram137_run box36647_11_gram137_left_eq box36647_11_gram137_right_eq box36647_11_gram138_checked box36647_11_gram157_checked

def box36647_11_gram176 : Tree 11 := .split 0 0x0 5 6 (74612961007904) box36647_11_gram177 box36647_11_gram198
private theorem box36647_11_gram176_checked : box36647_11_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram136_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram176_run box36647_11_gram176_left_eq box36647_11_gram176_right_eq box36647_11_gram177_checked box36647_11_gram198_checked

def box36647_11_gram136 : Tree 11 := .split 0 0x0 4 5 (74612961007904) box36647_11_gram137 box36647_11_gram176
private theorem box36647_11_gram136_checked : box36647_11_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram136_run box36647_11_gram136_left_eq box36647_11_gram136_right_eq box36647_11_gram137_checked box36647_11_gram176_checked

def box36647_11_gram120 : Tree 11 := .split 1 0x8694 5 6 (49660330265026) box36647_11_gram121 box36647_11_gram136
private theorem box36647_11_gram120_checked : box36647_11_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram120_run box36647_11_gram120_left_eq box36647_11_gram120_right_eq box36647_11_gram121_checked box36647_11_gram136_checked

def box36647_11_gram119 : Tree 11 := .split 0 0x0 4 6 (-149470853236540) box36647_11_gram120 box36647_11_gram219
private theorem box36647_11_gram119_checked : box36647_11_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram119_run box36647_11_gram119_left_eq box36647_11_gram119_right_eq box36647_11_gram120_checked box36647_11_gram219_checked

def box36647_11_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (49660330265026) box36647_11_gram4 box36647_11_gram119
private theorem box36647_11_gram3_checked : box36647_11_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram3_run box36647_11_gram3_left_eq box36647_11_gram3_right_eq box36647_11_gram4_checked box36647_11_gram119_checked

def box36647_11_gram228 : Tree 11 := .split 2 0x9154a451 4 6 (-174423483979418) box36647_11_gram229 box36647_11_gram248
private theorem box36647_11_gram228_checked : box36647_11_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram228_run box36647_11_gram228_left_eq box36647_11_gram228_right_eq box36647_11_gram229_checked box36647_11_gram248_checked

def box36647_11_gram274 : Tree 11 := .split 2 0xa4968694 5 6 (124518222493661) box36647_11_gram275 box36647_11_gram294
private theorem box36647_11_gram274_checked : box36647_11_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram273_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram274_run box36647_11_gram274_left_eq box36647_11_gram274_right_eq box36647_11_gram275_checked box36647_11_gram294_checked

def box36647_11_gram273 : Tree 11 := .split 0 0x0 4 6 (-174423483979418) box36647_11_gram274 box36647_11_gram315
private theorem box36647_11_gram273_checked : box36647_11_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram227_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram273_run box36647_11_gram273_left_eq box36647_11_gram273_right_eq box36647_11_gram274_checked box36647_11_gram315_checked

def box36647_11_gram227 : Tree 11 := .split 1 0xa265 4 5 (24707699522148) box36647_11_gram228 box36647_11_gram273
private theorem box36647_11_gram227_checked : box36647_11_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram226_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram227_run box36647_11_gram227_left_eq box36647_11_gram227_right_eq box36647_11_gram228_checked box36647_11_gram273_checked

def box36647_11_gram324 : Tree 11 := .split 1 0xa451 4 6 (-174423483979418) box36647_11_gram325 box36647_11_gram348
private theorem box36647_11_gram324_checked : box36647_11_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram323_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram324_run box36647_11_gram324_left_eq box36647_11_gram324_right_eq box36647_11_gram325_checked box36647_11_gram348_checked

def box36647_11_gram323 : Tree 11 := .split 2 0x21a5a265 4 5 (24707699522148) box36647_11_gram324 box36647_11_gram363
private theorem box36647_11_gram323_checked : box36647_11_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram322_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram323_run box36647_11_gram323_left_eq box36647_11_gram323_right_eq box36647_11_gram324_checked box36647_11_gram363_checked

def box36647_11_gram386 : Tree 11 := .split 4 0x76a5a75221a5a265 4 5 (24707699522148) box36647_11_gram387 box36647_11_gram412
private theorem box36647_11_gram386_checked : box36647_11_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram322_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram386_run box36647_11_gram386_left_eq box36647_11_gram386_right_eq box36647_11_gram387_checked box36647_11_gram412_checked

def box36647_11_gram322 : Tree 11 := .split 3 0x927650627652 5 6 (174423483979417) box36647_11_gram323 box36647_11_gram386
private theorem box36647_11_gram322_checked : box36647_11_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram226_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram322_run box36647_11_gram322_left_eq box36647_11_gram322_right_eq box36647_11_gram323_checked box36647_11_gram386_checked

def box36647_11_gram226 : Tree 11 := .split 2 0xa4968694 5 6 (149470853236539) box36647_11_gram227 box36647_11_gram322
private theorem box36647_11_gram226_checked : box36647_11_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram225_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram226_run box36647_11_gram226_left_eq box36647_11_gram226_right_eq box36647_11_gram227_checked box36647_11_gram322_checked

def box36647_11_gram225 : Tree 11 := .split 0 0x0 4 6 (-149470853236540) box36647_11_gram226 box36647_11_gram421
private theorem box36647_11_gram225_checked : box36647_11_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram224_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram225_run box36647_11_gram225_left_eq box36647_11_gram225_right_eq box36647_11_gram226_checked box36647_11_gram421_checked

def box36647_11_gram472 : Tree 11 := .split 2 0xa4968694 5 6 (124518222493661) box36647_11_gram473 box36647_11_gram492
private theorem box36647_11_gram472_checked : box36647_11_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram471_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram472_run box36647_11_gram472_left_eq box36647_11_gram472_right_eq box36647_11_gram473_checked box36647_11_gram492_checked

def box36647_11_gram471 : Tree 11 := .split 0 0x0 4 6 (-174423483979418) box36647_11_gram472 box36647_11_gram511
private theorem box36647_11_gram471_checked : box36647_11_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram470_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram471_run box36647_11_gram471_left_eq box36647_11_gram471_right_eq box36647_11_gram472_checked box36647_11_gram511_checked

def box36647_11_gram518 : Tree 11 := .split 2 0x82a6a265 4 5 (87089276379343) box36647_11_gram519 box36647_11_gram530
private theorem box36647_11_gram518_checked : box36647_11_gram518.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram517_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram518_run box36647_11_gram518_left_eq box36647_11_gram518_right_eq box36647_11_gram519_checked box36647_11_gram530_checked

def box36647_11_gram517 : Tree 11 := .split 1 0xa496 5 6 (124518222493661) box36647_11_gram518 box36647_11_gram539
private theorem box36647_11_gram517_checked : box36647_11_gram517.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram516_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram517_run box36647_11_gram517_left_eq box36647_11_gram517_right_eq box36647_11_gram518_checked box36647_11_gram539_checked

def box36647_11_gram516 : Tree 11 := .split 0 0x0 4 6 (-174423483979418) box36647_11_gram517 box36647_11_gram542
private theorem box36647_11_gram516_checked : box36647_11_gram516.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram470_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram516_run box36647_11_gram516_left_eq box36647_11_gram516_right_eq box36647_11_gram517_checked box36647_11_gram542_checked

def box36647_11_gram470 : Tree 11 := .split 0 0x0 4 5 (74612961007904) box36647_11_gram471 box36647_11_gram516
private theorem box36647_11_gram470_checked : box36647_11_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram469_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram470_run box36647_11_gram470_left_eq box36647_11_gram470_right_eq box36647_11_gram471_checked box36647_11_gram516_checked

def box36647_11_gram469 : Tree 11 := .split 1 0xa496 5 6 (149470853236539) box36647_11_gram470 box36647_11_gram549
private theorem box36647_11_gram469_checked : box36647_11_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram468_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram469_run box36647_11_gram469_left_eq box36647_11_gram469_right_eq box36647_11_gram470_checked box36647_11_gram549_checked

def box36647_11_gram468 : Tree 11 := .split 0 0x0 4 6 (-149470853236540) box36647_11_gram469 box36647_11_gram566
private theorem box36647_11_gram468_checked : box36647_11_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram224_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram468_run box36647_11_gram468_left_eq box36647_11_gram468_right_eq box36647_11_gram469_checked box36647_11_gram566_checked

def box36647_11_gram224 : Tree 11 := .split 1 0x5062 4 5 (49660330265026) box36647_11_gram225 box36647_11_gram468
private theorem box36647_11_gram224_checked : box36647_11_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram224_run box36647_11_gram224_left_eq box36647_11_gram224_right_eq box36647_11_gram225_checked box36647_11_gram468_checked

def box36647_11_gram2 : Tree 11 := .split 0 0x0 5 6 (99565591750783) box36647_11_gram3 box36647_11_gram224
private theorem box36647_11_gram2_checked : box36647_11_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram2_run box36647_11_gram2_left_eq box36647_11_gram2_right_eq box36647_11_gram3_checked box36647_11_gram224_checked

def box36647_11_gram1 : Tree 11 := .split 0 0x0 4 6 (-99565591750783) box36647_11_gram2 box36647_11_gram595
private theorem box36647_11_gram1_checked : box36647_11_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram1_run box36647_11_gram1_left_eq box36647_11_gram1_right_eq box36647_11_gram2_checked box36647_11_gram595_checked

def box36647_11_gram649 : Tree 11 := .split 2 0x61a5a265 4 5 (124518222493661) box36647_11_gram650 box36647_11_gram667
private theorem box36647_11_gram649_checked : box36647_11_gram649.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram648_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram649_run box36647_11_gram649_left_eq box36647_11_gram649_right_eq box36647_11_gram650_checked box36647_11_gram667_checked

def box36647_11_gram686 : Tree 11 := .split 1 0xa265 4 5 (124518222493661) box36647_11_gram687 box36647_11_gram710
private theorem box36647_11_gram686_checked : box36647_11_gram686.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram648_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram686_run box36647_11_gram686_left_eq box36647_11_gram686_right_eq box36647_11_gram687_checked box36647_11_gram710_checked

def box36647_11_gram648 : Tree 11 := .split 0 0x0 5 6 (74612961007904) box36647_11_gram649 box36647_11_gram686
private theorem box36647_11_gram648_checked : box36647_11_gram648.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram636_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram648_run box36647_11_gram648_left_eq box36647_11_gram648_right_eq box36647_11_gram649_checked box36647_11_gram686_checked

def box36647_11_gram636 : Tree 11 := .split 1 0xa496 5 6 (49660330265026) box36647_11_gram637 box36647_11_gram648
private theorem box36647_11_gram636_checked : box36647_11_gram636.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram635_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram636_run box36647_11_gram636_left_eq box36647_11_gram636_right_eq box36647_11_gram637_checked box36647_11_gram648_checked

def box36647_11_gram635 : Tree 11 := .split 1 0x9154 4 6 (-149470853236540) box36647_11_gram636 box36647_11_gram721
private theorem box36647_11_gram635_checked : box36647_11_gram635.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram634_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram635_run box36647_11_gram635_left_eq box36647_11_gram635_right_eq box36647_11_gram636_checked box36647_11_gram721_checked

def box36647_11_gram741 : Tree 11 := .split 3 0x9864a49686a4 5 6 (49660330265026) box36647_11_gram742 box36647_11_gram747
private theorem box36647_11_gram741_checked : box36647_11_gram741.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram740_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram741_run box36647_11_gram741_left_eq box36647_11_gram741_right_eq box36647_11_gram742_checked box36647_11_gram747_checked

def box36647_11_gram740 : Tree 11 := .split 8 0x2150954150419154a451405195415041 4 6 (-149470853236540) box36647_11_gram741 box36647_11_gram766
private theorem box36647_11_gram740_checked : box36647_11_gram740.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram634_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram740_run box36647_11_gram740_left_eq box36647_11_gram740_right_eq box36647_11_gram741_checked box36647_11_gram766_checked

def box36647_11_gram634 : Tree 11 := .split 1 0x61a5 4 5 (149470853236539) box36647_11_gram635 box36647_11_gram740
private theorem box36647_11_gram634_checked : box36647_11_gram634.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram633_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram634_run box36647_11_gram634_left_eq box36647_11_gram634_right_eq box36647_11_gram635_checked box36647_11_gram740_checked

def box36647_11_gram780 : Tree 11 := .split 1 0xa265 4 5 (124518222493661) box36647_11_gram781 box36647_11_gram794
private theorem box36647_11_gram780_checked : box36647_11_gram780.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram779_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram780_run box36647_11_gram780_left_eq box36647_11_gram780_right_eq box36647_11_gram781_checked box36647_11_gram794_checked

def box36647_11_gram779 : Tree 11 := .split 1 0xa496 5 6 (149470853236539) box36647_11_gram780 box36647_11_gram801
private theorem box36647_11_gram779_checked : box36647_11_gram779.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram778_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram779_run box36647_11_gram779_left_eq box36647_11_gram779_right_eq box36647_11_gram780_checked box36647_11_gram801_checked

def box36647_11_gram778 : Tree 11 := .split 0 0x0 4 6 (-149470853236540) box36647_11_gram779 box36647_11_gram804
private theorem box36647_11_gram778_checked : box36647_11_gram778.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram777_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram778_run box36647_11_gram778_left_eq box36647_11_gram778_right_eq box36647_11_gram779_checked box36647_11_gram804_checked

def box36647_11_gram777 : Tree 11 := .split 0 0x0 4 5 (149470853236539) box36647_11_gram778 box36647_11_gram821
private theorem box36647_11_gram777_checked : box36647_11_gram777.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram633_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram777_run box36647_11_gram777_left_eq box36647_11_gram777_right_eq box36647_11_gram778_checked box36647_11_gram821_checked

def box36647_11_gram633 : Tree 11 := .split 0 0x0 5 6 (99565591750783) box36647_11_gram634 box36647_11_gram777
private theorem box36647_11_gram633_checked : box36647_11_gram633.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram632_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram633_run box36647_11_gram633_left_eq box36647_11_gram633_right_eq box36647_11_gram634_checked box36647_11_gram777_checked

def box36647_11_gram632 : Tree 11 := .split 1 0xa451 4 6 (-99565591750783) box36647_11_gram633 box36647_11_gram838
private theorem box36647_11_gram632_checked : box36647_11_gram632.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram632_run box36647_11_gram632_left_eq box36647_11_gram632_right_eq box36647_11_gram633_checked box36647_11_gram838_checked

def box36647_11_gram0 : Tree 11 := .split 2 0x92763270 4 5 (99565591750783) box36647_11_gram1 box36647_11_gram632
private theorem box36647_11_gram0_checked : box36647_11_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_start = true :=
  Tree.checkToFrom_split_eq box36647_11_gram0_run box36647_11_gram0_left_eq box36647_11_gram0_right_eq box36647_11_gram1_checked box36647_11_gram632_checked

def box36647_11 : CoherenceTree 11 := .box box36647_11_gram0

theorem box36647_11_checked : box36647_11.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (198946249656300, 199376114722296)) (t := box36647_11_gram0)
    box36647_11_start_eq box36647_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
