module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram290
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram297
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram330
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram365
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram382
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.box30328_14_gram398

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_14_gram18 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (90676120585678) box30328_14_gram19 box30328_14_gram30
private theorem box30328_14_gram18_checked : box30328_14_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram18_run box30328_14_gram18_left_eq box30328_14_gram18_right_eq box30328_14_gram19_checked box30328_14_gram30_checked

def box30328_14_gram17 : Tree 12 := .split 0 0x0 5 7 (-162901746980322) box30328_14_gram18 box30328_14_gram45
private theorem box30328_14_gram17_checked : box30328_14_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram17_run box30328_14_gram17_left_eq box30328_14_gram17_right_eq box30328_14_gram18_checked box30328_14_gram45_checked

def box30328_14_gram13 : Tree 12 := .split 2 0xa0522150 0 7 (67499614214712) box30328_14_gram14 box30328_14_gram17
private theorem box30328_14_gram13_checked : box30328_14_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram13_run box30328_14_gram13_left_eq box30328_14_gram13_right_eq box30328_14_gram14_checked box30328_14_gram17_checked

def box30328_14_gram3 : Tree 12 := .split 0 0x0 0 5 (67499614214712) box30328_14_gram4 box30328_14_gram13
private theorem box30328_14_gram3_checked : box30328_14_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram3_run box30328_14_gram3_left_eq box30328_14_gram3_right_eq box30328_14_gram4_checked box30328_14_gram13_checked

def box30328_14_gram2 : Tree 12 := .split 0 0x0 5 7 (-119244841520135) box30328_14_gram3 box30328_14_gram56
private theorem box30328_14_gram2_checked : box30328_14_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram2_run box30328_14_gram2_left_eq box30328_14_gram2_right_eq box30328_14_gram3_checked box30328_14_gram56_checked

def box30328_14_gram69 : Tree 12 := .split 0 0x0 5 7 (-162901746980322) box30328_14_gram70 box30328_14_gram85
private theorem box30328_14_gram69_checked : box30328_14_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram69_run box30328_14_gram69_left_eq box30328_14_gram69_right_eq box30328_14_gram70_checked box30328_14_gram85_checked

def box30328_14_gram61 : Tree 12 := .split 1 0x8073 0 5 (67499614214712) box30328_14_gram62 box30328_14_gram69
private theorem box30328_14_gram61_checked : box30328_14_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram61_run box30328_14_gram61_left_eq box30328_14_gram61_right_eq box30328_14_gram62_checked box30328_14_gram69_checked

def box30328_14_gram60 : Tree 12 := .split 7 0x72a6a67272a6a67272a6a67272a5 0 7 (160205639698576) box30328_14_gram61 box30328_14_gram100
private theorem box30328_14_gram60_checked : box30328_14_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram60_run box30328_14_gram60_left_eq box30328_14_gram60_right_eq box30328_14_gram61_checked box30328_14_gram100_checked

def box30328_14_gram59 : Tree 12 := .split 2 0xa0737230 5 7 (-119244841520135) box30328_14_gram60 box30328_14_gram101
private theorem box30328_14_gram59_checked : box30328_14_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram59_run box30328_14_gram59_left_eq box30328_14_gram59_right_eq box30328_14_gram60_checked box30328_14_gram101_checked

def box30328_14_gram1 : Tree 12 := .split 0 0x0 0 7 (113852626956644) box30328_14_gram2 box30328_14_gram59
private theorem box30328_14_gram1_checked : box30328_14_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram1_run box30328_14_gram1_left_eq box30328_14_gram1_right_eq box30328_14_gram2_checked box30328_14_gram59_checked

def box30328_14_gram124 : Tree 12 := .split 2 0xa1b5ba75 0 5 (137029133327610) box30328_14_gram125 box30328_14_gram150
private theorem box30328_14_gram124_checked : box30328_14_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram123_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram124_run box30328_14_gram124_left_eq box30328_14_gram124_right_eq box30328_14_gram125_checked box30328_14_gram150_checked

def box30328_14_gram123 : Tree 12 := .split 0 0x0 5 7 (-162901746980322) box30328_14_gram124 box30328_14_gram173
private theorem box30328_14_gram123_checked : box30328_14_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram123_run box30328_14_gram123_left_eq box30328_14_gram123_right_eq box30328_14_gram124_checked box30328_14_gram173_checked

def box30328_14_gram111 : Tree 12 := .split 0 0x0 0 7 (67499614214712) box30328_14_gram112 box30328_14_gram123
private theorem box30328_14_gram111_checked : box30328_14_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram110_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram111_run box30328_14_gram111_left_eq box30328_14_gram111_right_eq box30328_14_gram112_checked box30328_14_gram123_checked

def box30328_14_gram197 : Tree 12 := .split 0 0x0 5 7 (-162901746980322) box30328_14_gram198 box30328_14_gram215
private theorem box30328_14_gram197_checked : box30328_14_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram197_run box30328_14_gram197_left_eq box30328_14_gram197_right_eq box30328_14_gram198_checked box30328_14_gram215_checked

def box30328_14_gram276 : Tree 12 := .split 2 0xb2512150 0 7 (90676120585678) box30328_14_gram277 box30328_14_gram290
private theorem box30328_14_gram276_checked : box30328_14_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram276_run box30328_14_gram276_left_eq box30328_14_gram276_right_eq box30328_14_gram277_checked box30328_14_gram290_checked

def box30328_14_gram254 : Tree 12 := .split 0 0x0 0 5 (183382146069542) box30328_14_gram255 box30328_14_gram276
private theorem box30328_14_gram254_checked : box30328_14_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram254_run box30328_14_gram254_left_eq box30328_14_gram254_right_eq box30328_14_gram255_checked box30328_14_gram276_checked

def box30328_14_gram232 : Tree 12 := .split 1 0xa073 5 7 (-162901746980322) box30328_14_gram233 box30328_14_gram254
private theorem box30328_14_gram232_checked : box30328_14_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram232_run box30328_14_gram232_left_eq box30328_14_gram232_right_eq box30328_14_gram233_checked box30328_14_gram254_checked

def box30328_14_gram196 : Tree 12 := .split 0 0x0 0 7 (67499614214712) box30328_14_gram197 box30328_14_gram232
private theorem box30328_14_gram196_checked : box30328_14_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram196_run box30328_14_gram196_left_eq box30328_14_gram196_right_eq box30328_14_gram197_checked box30328_14_gram232_checked

def box30328_14_gram110 : Tree 12 := .split 0 0x0 0 5 (160205639698576) box30328_14_gram111 box30328_14_gram196
private theorem box30328_14_gram110_checked : box30328_14_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram110_run box30328_14_gram110_left_eq box30328_14_gram110_right_eq box30328_14_gram111_checked box30328_14_gram196_checked

def box30328_14_gram109 : Tree 12 := .split 0 0x0 5 7 (-119244841520135) box30328_14_gram110 box30328_14_gram297
private theorem box30328_14_gram109_checked : box30328_14_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram109_run box30328_14_gram109_left_eq box30328_14_gram109_right_eq box30328_14_gram110_checked box30328_14_gram297_checked

def box30328_14_gram347 : Tree 12 := .split 1 0x65a7 0 5 (137029133327610) box30328_14_gram348 box30328_14_gram365
private theorem box30328_14_gram347_checked : box30328_14_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram329_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram347_run box30328_14_gram347_left_eq box30328_14_gram347_right_eq box30328_14_gram348_checked box30328_14_gram365_checked

def box30328_14_gram329 : Tree 12 := .split 1 0x8073 5 7 (-162901746980322) box30328_14_gram330 box30328_14_gram347
private theorem box30328_14_gram329_checked : box30328_14_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram329_run box30328_14_gram329_left_eq box30328_14_gram329_right_eq box30328_14_gram330_checked box30328_14_gram347_checked

def box30328_14_gram328 : Tree 12 := .split 0 0x0 0 7 (160205639698576) box30328_14_gram329 box30328_14_gram382
private theorem box30328_14_gram328_checked : box30328_14_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram327_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram328_run box30328_14_gram328_left_eq box30328_14_gram328_right_eq box30328_14_gram329_checked box30328_14_gram382_checked

def box30328_14_gram327 : Tree 12 := .split 1 0x72a5 0 5 (160205639698576) box30328_14_gram328 box30328_14_gram383
private theorem box30328_14_gram327_checked : box30328_14_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram326_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram327_run box30328_14_gram327_left_eq box30328_14_gram327_right_eq box30328_14_gram328_checked box30328_14_gram383_checked

def box30328_14_gram326 : Tree 12 := .split 2 0xa0737230 5 7 (-119244841520135) box30328_14_gram327 box30328_14_gram398
private theorem box30328_14_gram326_checked : box30328_14_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram326_run box30328_14_gram326_left_eq box30328_14_gram326_right_eq box30328_14_gram327_checked box30328_14_gram398_checked

def box30328_14_gram108 : Tree 12 := .split 0 0x0 0 7 (113852626956644) box30328_14_gram109 box30328_14_gram326
private theorem box30328_14_gram108_checked : box30328_14_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram108_run box30328_14_gram108_left_eq box30328_14_gram108_right_eq box30328_14_gram109_checked box30328_14_gram326_checked

def box30328_14_gram0 : Tree 12 := .split 1 0x6320 0 5 (113852626956644) box30328_14_gram1 box30328_14_gram108
private theorem box30328_14_gram0_checked : box30328_14_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_start = true :=
  Tree.checkToFrom_split_eq box30328_14_gram0_run box30328_14_gram0_left_eq box30328_14_gram0_right_eq box30328_14_gram1_checked box30328_14_gram108_checked

def box30328_14 : CoherenceTree 12 := .box box30328_14_gram0

theorem box30328_14_checked : box30328_14.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (206373934487043, 206558652440509) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206558652440509)) (t := box30328_14_gram0)
    box30328_14_start_eq box30328_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
