module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27660_12_start : Option (Grid 12) := box27660_12_startRows.map Grid.ofRows
private theorem box27660_12_start_eq : (some (angleStart row27660Pattern row27660Cuts (208221114021707, 208590549928640))) = box27660_12_start := by decide +kernel

private def box27660_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531))).map Grid.toRows)
private def box27660_12_gram0_run0 : Option (Grid 12) := box27660_12_gram0_run0Rows.map Grid.ofRows
private theorem box27660_12_gram0_run0_eq : (box27660_12_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531)) = box27660_12_gram0_run0 := by decide +kernel

private theorem box27660_12_gram0_run : box27660_12_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531) = box27660_12_gram0_run0 :=
  box27660_12_gram0_run0_eq

private def box27660_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram0_run0 0 0 1 7 (-117589355706549) false).map Grid.toRows)
private def box27660_12_gram0_left : Option (Grid 12) := box27660_12_gram0_leftRows.map Grid.ofRows
private theorem box27660_12_gram0_left_eq : splitChild? row27660Orientation.signs box27660_12_gram0_run0 0 0 1 7 (-117589355706549) false = box27660_12_gram0_left := by decide +kernel

private def box27660_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram0_run0 0 0 1 7 (-117589355706549) true).map Grid.toRows)
private def box27660_12_gram0_right : Option (Grid 12) := box27660_12_gram0_rightRows.map Grid.ofRows
private theorem box27660_12_gram0_right_eq : splitChild? row27660Orientation.signs box27660_12_gram0_run0 0 0 1 7 (-117589355706549) true = box27660_12_gram0_right := by decide +kernel

private def box27660_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_12_gram1_run0 : Option (Grid 12) := box27660_12_gram1_run0Rows.map Grid.ofRows
private theorem box27660_12_gram1_run0_eq : (box27660_12_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_12_gram1_run0 := by decide +kernel

private theorem box27660_12_gram1_run : box27660_12_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_12_gram1_run0 :=
  box27660_12_gram1_run0_eq

private def box27660_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram1_run0 0 0 3 4 (131919912123289) false).map Grid.toRows)
private def box27660_12_gram1_left : Option (Grid 12) := box27660_12_gram1_leftRows.map Grid.ofRows
private theorem box27660_12_gram1_left_eq : splitChild? row27660Orientation.signs box27660_12_gram1_run0 0 0 3 4 (131919912123289) false = box27660_12_gram1_left := by decide +kernel

private def box27660_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram1_run0 0 0 3 4 (131919912123289) true).map Grid.toRows)
private def box27660_12_gram1_right : Option (Grid 12) := box27660_12_gram1_rightRows.map Grid.ofRows
private theorem box27660_12_gram1_right_eq : splitChild? row27660Orientation.signs box27660_12_gram1_run0 0 0 3 4 (131919912123289) true = box27660_12_gram1_right := by decide +kernel

private def box27660_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram1_left.bind (run row27660Orientation.signs 17 0x50212180215082b77194819391438043504343818741849082907194819391438043))).map Grid.toRows)
private def box27660_12_gram2_run0 : Option (Grid 12) := box27660_12_gram2_run0Rows.map Grid.ofRows
private theorem box27660_12_gram2_run0_eq : (box27660_12_gram1_left.bind (run row27660Orientation.signs 17 0x50212180215082b77194819391438043504343818741849082907194819391438043)) = box27660_12_gram2_run0 := by decide +kernel

private theorem box27660_12_gram2_run : box27660_12_gram1_left.bind (run row27660Orientation.signs 17 0x50212180215082b77194819391438043504343818741849082907194819391438043) = box27660_12_gram2_run0 :=
  box27660_12_gram2_run0_eq

private def box27660_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram2_run0 0 0 1 7 (-157477761752792) false).map Grid.toRows)
private def box27660_12_gram2_left : Option (Grid 12) := box27660_12_gram2_leftRows.map Grid.ofRows
private theorem box27660_12_gram2_left_eq : splitChild? row27660Orientation.signs box27660_12_gram2_run0 0 0 1 7 (-157477761752792) false = box27660_12_gram2_left := by decide +kernel

private def box27660_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram2_run0 0 0 1 7 (-157477761752792) true).map Grid.toRows)
private def box27660_12_gram2_right : Option (Grid 12) := box27660_12_gram2_rightRows.map Grid.ofRows
private theorem box27660_12_gram2_right_eq : splitChild? row27660Orientation.signs box27660_12_gram2_run0 0 0 1 7 (-157477761752792) true = box27660_12_gram2_right := by decide +kernel

private def box27660_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430))).map Grid.toRows)
private def box27660_12_gram3_run0 : Option (Grid 12) := box27660_12_gram3_run0Rows.map Grid.ofRows
private theorem box27660_12_gram3_run0_eq : (box27660_12_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430)) = box27660_12_gram3_run0 := by decide +kernel

private theorem box27660_12_gram3_run : box27660_12_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430) = box27660_12_gram3_run0 :=
  box27660_12_gram3_run0_eq

def box27660_12_gram3 : Tree 12 := .close 4 0x5174715454715430
private theorem box27660_12_gram3_checked : box27660_12_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram3_run (by decide +kernel)

private def box27660_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram2_right.bind (run row27660Orientation.signs 29 0xb398b984504350218490218082303210403121804350823032108193914380435021218043508230321050212180823032105043547182718741))).map Grid.toRows)
private def box27660_12_gram4_run0 : Option (Grid 12) := box27660_12_gram4_run0Rows.map Grid.ofRows
private theorem box27660_12_gram4_run0_eq : (box27660_12_gram2_right.bind (run row27660Orientation.signs 29 0xb398b984504350218490218082303210403121804350823032108193914380435021218043508230321050212180823032105043547182718741)) = box27660_12_gram4_run0 := by decide +kernel

private theorem box27660_12_gram4_run : box27660_12_gram2_right.bind (run row27660Orientation.signs 29 0xb398b984504350218490218082303210403121804350823032108193914380435021218043508230321050212180823032105043547182718741) = box27660_12_gram4_run0 :=
  box27660_12_gram4_run0_eq

private def box27660_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram4_run0 0 0 3 4 (106103987402349) false).map Grid.toRows)
private def box27660_12_gram4_left : Option (Grid 12) := box27660_12_gram4_leftRows.map Grid.ofRows
private theorem box27660_12_gram4_left_eq : splitChild? row27660Orientation.signs box27660_12_gram4_run0 0 0 3 4 (106103987402349) false = box27660_12_gram4_left := by decide +kernel

private def box27660_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram4_run0 0 0 3 4 (106103987402349) true).map Grid.toRows)
private def box27660_12_gram4_right : Option (Grid 12) := box27660_12_gram4_rightRows.map Grid.ofRows
private theorem box27660_12_gram4_right_eq : splitChild? row27660Orientation.signs box27660_12_gram4_run0 0 0 3 4 (106103987402349) true = box27660_12_gram4_right := by decide +kernel

private def box27660_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram4_left.bind (run row27660Orientation.signs 2 0x75415430))).map Grid.toRows)
private def box27660_12_gram5_run0 : Option (Grid 12) := box27660_12_gram5_run0Rows.map Grid.ofRows
private theorem box27660_12_gram5_run0_eq : (box27660_12_gram4_left.bind (run row27660Orientation.signs 2 0x75415430)) = box27660_12_gram5_run0 := by decide +kernel

private theorem box27660_12_gram5_run : box27660_12_gram4_left.bind (run row27660Orientation.signs 2 0x75415430) = box27660_12_gram5_run0 :=
  box27660_12_gram5_run0_eq

def box27660_12_gram5 : Tree 12 := .close 2 0x75415430
private theorem box27660_12_gram5_checked : box27660_12_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram5_run (by decide +kernel)

private def box27660_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram4_right.bind (run row27660Orientation.signs 9 0x53b7b375b384b3548493b543734153415430))).map Grid.toRows)
private def box27660_12_gram6_run0 : Option (Grid 12) := box27660_12_gram6_run0Rows.map Grid.ofRows
private theorem box27660_12_gram6_run0_eq : (box27660_12_gram4_right.bind (run row27660Orientation.signs 9 0x53b7b375b384b3548493b543734153415430)) = box27660_12_gram6_run0 := by decide +kernel

private theorem box27660_12_gram6_run : box27660_12_gram4_right.bind (run row27660Orientation.signs 9 0x53b7b375b384b3548493b543734153415430) = box27660_12_gram6_run0 :=
  box27660_12_gram6_run0_eq

def box27660_12_gram6 : Tree 12 := .close 9 0x53b7b375b384b3548493b543734153415430
private theorem box27660_12_gram6_checked : box27660_12_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram6_run (by decide +kernel)

def box27660_12_gram4 : Tree 12 := .split 29 0xb398b984504350218490218082303210403121804350823032108193914380435021218043508230321050212180823032105043547182718741 3 4 (106103987402349) box27660_12_gram5 box27660_12_gram6
private theorem box27660_12_gram4_checked : box27660_12_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram4_run box27660_12_gram4_left_eq box27660_12_gram4_right_eq box27660_12_gram5_checked box27660_12_gram6_checked

def box27660_12_gram2 : Tree 12 := .split 17 0x50212180215082b77194819391438043504343818741849082907194819391438043 1 7 (-157477761752792) box27660_12_gram3 box27660_12_gram4
private theorem box27660_12_gram2_checked : box27660_12_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram2_run box27660_12_gram2_left_eq box27660_12_gram2_right_eq box27660_12_gram3_checked box27660_12_gram4_checked

private theorem box27660_12_gram7_run : box27660_12_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_12_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_12_gram1_right

private def box27660_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram1_right 0 0 1 7 (-163089952817595) false).map Grid.toRows)
private def box27660_12_gram7_left : Option (Grid 12) := box27660_12_gram7_leftRows.map Grid.ofRows
private theorem box27660_12_gram7_left_eq : splitChild? row27660Orientation.signs box27660_12_gram1_right 0 0 1 7 (-163089952817595) false = box27660_12_gram7_left := by decide +kernel

private def box27660_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram1_right 0 0 1 7 (-163089952817595) true).map Grid.toRows)
private def box27660_12_gram7_right : Option (Grid 12) := box27660_12_gram7_rightRows.map Grid.ofRows
private theorem box27660_12_gram7_right_eq : splitChild? row27660Orientation.signs box27660_12_gram1_right 0 0 1 7 (-163089952817595) true = box27660_12_gram7_right := by decide +kernel

private def box27660_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram7_left.bind (run row27660Orientation.signs 10 0x9174b172b071502121709740b1a5a17554717041))).map Grid.toRows)
private def box27660_12_gram8_run0 : Option (Grid 12) := box27660_12_gram8_run0Rows.map Grid.ofRows
private theorem box27660_12_gram8_run0_eq : (box27660_12_gram7_left.bind (run row27660Orientation.signs 10 0x9174b172b071502121709740b1a5a17554717041)) = box27660_12_gram8_run0 := by decide +kernel

private theorem box27660_12_gram8_run : box27660_12_gram7_left.bind (run row27660Orientation.signs 10 0x9174b172b071502121709740b1a5a17554717041) = box27660_12_gram8_run0 :=
  box27660_12_gram8_run0_eq

private def box27660_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram8_run0 0 0 3 4 (170255231025964) false).map Grid.toRows)
private def box27660_12_gram8_left : Option (Grid 12) := box27660_12_gram8_leftRows.map Grid.ofRows
private theorem box27660_12_gram8_left_eq : splitChild? row27660Orientation.signs box27660_12_gram8_run0 0 0 3 4 (170255231025964) false = box27660_12_gram8_left := by decide +kernel

private def box27660_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram8_run0 0 0 3 4 (170255231025964) true).map Grid.toRows)
private def box27660_12_gram8_right : Option (Grid 12) := box27660_12_gram8_rightRows.map Grid.ofRows
private theorem box27660_12_gram8_right_eq : splitChild? row27660Orientation.signs box27660_12_gram8_run0 0 0 3 4 (170255231025964) true = box27660_12_gram8_right := by decide +kernel

private def box27660_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram8_left.bind (run row27660Orientation.signs 9 0x10b4b184b084b05484938193914380434031))).map Grid.toRows)
private def box27660_12_gram9_run0 : Option (Grid 12) := box27660_12_gram9_run0Rows.map Grid.ofRows
private theorem box27660_12_gram9_run0_eq : (box27660_12_gram8_left.bind (run row27660Orientation.signs 9 0x10b4b184b084b05484938193914380434031)) = box27660_12_gram9_run0 := by decide +kernel

private theorem box27660_12_gram9_run : box27660_12_gram8_left.bind (run row27660Orientation.signs 9 0x10b4b184b084b05484938193914380434031) = box27660_12_gram9_run0 :=
  box27660_12_gram9_run0_eq

def box27660_12_gram9 : Tree 12 := .close 9 0x10b4b184b084b05484938193914380434031
private theorem box27660_12_gram9_checked : box27660_12_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram9_run (by decide +kernel)

private def box27660_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram8_right.bind (run row27660Orientation.signs 32 0xb1a5a175b5a2b271a721b1a5a175b5a2b271a721b1a5a175b5a2b172b2715041a7217321502132102197b1a5a175b5a25471b27187417341a721217097407140a1759184914370414031a721))).map Grid.toRows)
private def box27660_12_gram10_run0 : Option (Grid 12) := box27660_12_gram10_run0Rows.map Grid.ofRows
private theorem box27660_12_gram10_run0_eq : (box27660_12_gram8_right.bind (run row27660Orientation.signs 32 0xb1a5a175b5a2b271a721b1a5a175b5a2b271a721b1a5a175b5a2b172b2715041a7217321502132102197b1a5a175b5a25471b27187417341a721217097407140a1759184914370414031a721)) = box27660_12_gram10_run0 := by decide +kernel

private def box27660_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram10_run0.bind (run row27660Orientation.signs 6 0xb1a5a175b5a2b271a721b1a5))).map Grid.toRows)
private def box27660_12_gram10_run32 : Option (Grid 12) := box27660_12_gram10_run32Rows.map Grid.ofRows
private theorem box27660_12_gram10_run32_eq : (box27660_12_gram10_run0.bind (run row27660Orientation.signs 6 0xb1a5a175b5a2b271a721b1a5)) = box27660_12_gram10_run32 := by decide +kernel

private theorem box27660_12_gram10_run : box27660_12_gram8_right.bind (run row27660Orientation.signs 38 0xb1a5a175b5a2b271a721b1a5a175b5a2b271a721b1a5a175b5a2b172b2715041a7217321502132102197b1a5a175b5a25471b27187417341a721217097407140a1759184914370414031a721) = box27660_12_gram10_run32 :=
  run_from_eq row27660Orientation.signs 32 6 0xb1a5a175b5a2b271a721b1a5a175b5a2b271a721b1a5a175b5a2b172b2715041a7217321502132102197b1a5a175b5a25471b27187417341a721217097407140a1759184914370414031a721 box27660_12_gram10_run0_eq (box27660_12_gram10_run32_eq)

private def box27660_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram10_run32 0 0 3 4 (189422890477302) false).map Grid.toRows)
private def box27660_12_gram10_left : Option (Grid 12) := box27660_12_gram10_leftRows.map Grid.ofRows
private theorem box27660_12_gram10_left_eq : splitChild? row27660Orientation.signs box27660_12_gram10_run32 0 0 3 4 (189422890477302) false = box27660_12_gram10_left := by decide +kernel

private def box27660_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram10_run32 0 0 3 4 (189422890477302) true).map Grid.toRows)
private def box27660_12_gram10_right : Option (Grid 12) := box27660_12_gram10_rightRows.map Grid.ofRows
private theorem box27660_12_gram10_right_eq : splitChild? row27660Orientation.signs box27660_12_gram10_run32 0 0 3 4 (189422890477302) true = box27660_12_gram10_right := by decide +kernel

private def box27660_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram10_left.bind (run row27660Orientation.signs 21 0xb751b54171305410731073b8b1a5a175b1848793849381939143b5a2b271b341704150414031a7217340))).map Grid.toRows)
private def box27660_12_gram11_run0 : Option (Grid 12) := box27660_12_gram11_run0Rows.map Grid.ofRows
private theorem box27660_12_gram11_run0_eq : (box27660_12_gram10_left.bind (run row27660Orientation.signs 21 0xb751b54171305410731073b8b1a5a175b1848793849381939143b5a2b271b341704150414031a7217340)) = box27660_12_gram11_run0 := by decide +kernel

private theorem box27660_12_gram11_run : box27660_12_gram10_left.bind (run row27660Orientation.signs 21 0xb751b54171305410731073b8b1a5a175b1848793849381939143b5a2b271b341704150414031a7217340) = box27660_12_gram11_run0 :=
  box27660_12_gram11_run0_eq

def box27660_12_gram11 : Tree 12 := .close 21 0xb751b54171305410731073b8b1a5a175b1848793849381939143b5a2b271b341704150414031a7217340
private theorem box27660_12_gram11_checked : box27660_12_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram11_run (by decide +kernel)

private def box27660_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram10_right.bind (run row27660Orientation.signs 18 0x85b4b584b5425481854142315470427085b78793849381939143b5a2b271734170414031))).map Grid.toRows)
private def box27660_12_gram12_run0 : Option (Grid 12) := box27660_12_gram12_run0Rows.map Grid.ofRows
private theorem box27660_12_gram12_run0_eq : (box27660_12_gram10_right.bind (run row27660Orientation.signs 18 0x85b4b584b5425481854142315470427085b78793849381939143b5a2b271734170414031)) = box27660_12_gram12_run0 := by decide +kernel

private theorem box27660_12_gram12_run : box27660_12_gram10_right.bind (run row27660Orientation.signs 18 0x85b4b584b5425481854142315470427085b78793849381939143b5a2b271734170414031) = box27660_12_gram12_run0 :=
  box27660_12_gram12_run0_eq

def box27660_12_gram12 : Tree 12 := .close 18 0x85b4b584b5425481854142315470427085b78793849381939143b5a2b271734170414031
private theorem box27660_12_gram12_checked : box27660_12_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram12_run (by decide +kernel)

def box27660_12_gram10 : Tree 12 := .split 38 0xb1a5a175b5a2b271a721b1a5a175b5a2b271a721b1a5a175b5a2b172b2715041a7217321502132102197b1a5a175b5a25471b27187417341a721217097407140a1759184914370414031a721 3 4 (189422890477302) box27660_12_gram11 box27660_12_gram12
private theorem box27660_12_gram10_checked : box27660_12_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram10_run box27660_12_gram10_left_eq box27660_12_gram10_right_eq box27660_12_gram11_checked box27660_12_gram12_checked

def box27660_12_gram8 : Tree 12 := .split 10 0x9174b172b071502121709740b1a5a17554717041 3 4 (170255231025964) box27660_12_gram9 box27660_12_gram10
private theorem box27660_12_gram8_checked : box27660_12_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram8_run box27660_12_gram8_left_eq box27660_12_gram8_right_eq box27660_12_gram9_checked box27660_12_gram10_checked

private def box27660_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram7_right.bind (run row27660Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27660_12_gram13_run0 : Option (Grid 12) := box27660_12_gram13_run0Rows.map Grid.ofRows
private theorem box27660_12_gram13_run0_eq : (box27660_12_gram7_right.bind (run row27660Orientation.signs 2 0x95415471)) = box27660_12_gram13_run0 := by decide +kernel

private theorem box27660_12_gram13_run : box27660_12_gram7_right.bind (run row27660Orientation.signs 2 0x95415471) = box27660_12_gram13_run0 :=
  box27660_12_gram13_run0_eq

private def box27660_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram13_run0 0 0 3 4 (170255231025964) false).map Grid.toRows)
private def box27660_12_gram13_left : Option (Grid 12) := box27660_12_gram13_leftRows.map Grid.ofRows
private theorem box27660_12_gram13_left_eq : splitChild? row27660Orientation.signs box27660_12_gram13_run0 0 0 3 4 (170255231025964) false = box27660_12_gram13_left := by decide +kernel

private def box27660_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram13_run0 0 0 3 4 (170255231025964) true).map Grid.toRows)
private def box27660_12_gram13_right : Option (Grid 12) := box27660_12_gram13_rightRows.map Grid.ofRows
private theorem box27660_12_gram13_right_eq : splitChild? row27660Orientation.signs box27660_12_gram13_run0 0 0 3 4 (170255231025964) true = box27660_12_gram13_right := by decide +kernel

private def box27660_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram13_left.bind (run row27660Orientation.signs 9 0x50212150b398b984b0748493804350414031))).map Grid.toRows)
private def box27660_12_gram14_run0 : Option (Grid 12) := box27660_12_gram14_run0Rows.map Grid.ofRows
private theorem box27660_12_gram14_run0_eq : (box27660_12_gram13_left.bind (run row27660Orientation.signs 9 0x50212150b398b984b0748493804350414031)) = box27660_12_gram14_run0 := by decide +kernel

private theorem box27660_12_gram14_run : box27660_12_gram13_left.bind (run row27660Orientation.signs 9 0x50212150b398b984b0748493804350414031) = box27660_12_gram14_run0 :=
  box27660_12_gram14_run0_eq

private def box27660_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram14_run0 0 0 1 7 (-140339654262072) false).map Grid.toRows)
private def box27660_12_gram14_left : Option (Grid 12) := box27660_12_gram14_leftRows.map Grid.ofRows
private theorem box27660_12_gram14_left_eq : splitChild? row27660Orientation.signs box27660_12_gram14_run0 0 0 1 7 (-140339654262072) false = box27660_12_gram14_left := by decide +kernel

private def box27660_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram14_run0 0 0 1 7 (-140339654262072) true).map Grid.toRows)
private def box27660_12_gram14_right : Option (Grid 12) := box27660_12_gram14_rightRows.map Grid.ofRows
private theorem box27660_12_gram14_right_eq : splitChild? row27660Orientation.signs box27660_12_gram14_run0 0 0 1 7 (-140339654262072) true = box27660_12_gram14_right := by decide +kernel

private def box27660_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram14_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b054b0735471874173417041))).map Grid.toRows)
private def box27660_12_gram15_run0 : Option (Grid 12) := box27660_12_gram15_run0Rows.map Grid.ofRows
private theorem box27660_12_gram15_run0_eq : (box27660_12_gram14_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b054b0735471874173417041)) = box27660_12_gram15_run0 := by decide +kernel

private theorem box27660_12_gram15_run : box27660_12_gram14_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b054b0735471874173417041) = box27660_12_gram15_run0 :=
  box27660_12_gram15_run0_eq

def box27660_12_gram15 : Tree 12 := .close 9 0x80b780b4b084b054b0735471874173417041
private theorem box27660_12_gram15_checked : box27660_12_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram15_run (by decide +kernel)

private def box27660_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram14_right.bind (run row27660Orientation.signs 24 0xb083b043b341b130431040b8b39880b4b054b983b07350212150b398b35453415041b940b175b054b073547173417041))).map Grid.toRows)
private def box27660_12_gram16_run0 : Option (Grid 12) := box27660_12_gram16_run0Rows.map Grid.ofRows
private theorem box27660_12_gram16_run0_eq : (box27660_12_gram14_right.bind (run row27660Orientation.signs 24 0xb083b043b341b130431040b8b39880b4b054b983b07350212150b398b35453415041b940b175b054b073547173417041)) = box27660_12_gram16_run0 := by decide +kernel

private theorem box27660_12_gram16_run : box27660_12_gram14_right.bind (run row27660Orientation.signs 24 0xb083b043b341b130431040b8b39880b4b054b983b07350212150b398b35453415041b940b175b054b073547173417041) = box27660_12_gram16_run0 :=
  box27660_12_gram16_run0_eq

def box27660_12_gram16 : Tree 12 := .close 24 0xb083b043b341b130431040b8b39880b4b054b983b07350212150b398b35453415041b940b175b054b073547173417041
private theorem box27660_12_gram16_checked : box27660_12_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram16_run (by decide +kernel)

def box27660_12_gram14 : Tree 12 := .split 9 0x50212150b398b984b0748493804350414031 1 7 (-140339654262072) box27660_12_gram15 box27660_12_gram16
private theorem box27660_12_gram14_checked : box27660_12_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram14_run box27660_12_gram14_left_eq box27660_12_gram14_right_eq box27660_12_gram15_checked box27660_12_gram16_checked

private def box27660_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram13_right.bind (run row27660Orientation.signs 3 0x918484934031))).map Grid.toRows)
private def box27660_12_gram17_run0 : Option (Grid 12) := box27660_12_gram17_run0Rows.map Grid.ofRows
private theorem box27660_12_gram17_run0_eq : (box27660_12_gram13_right.bind (run row27660Orientation.signs 3 0x918484934031)) = box27660_12_gram17_run0 := by decide +kernel

private theorem box27660_12_gram17_run : box27660_12_gram13_right.bind (run row27660Orientation.signs 3 0x918484934031) = box27660_12_gram17_run0 :=
  box27660_12_gram17_run0_eq

private def box27660_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram17_run0 0 0 1 7 (-140339654262072) false).map Grid.toRows)
private def box27660_12_gram17_left : Option (Grid 12) := box27660_12_gram17_leftRows.map Grid.ofRows
private theorem box27660_12_gram17_left_eq : splitChild? row27660Orientation.signs box27660_12_gram17_run0 0 0 1 7 (-140339654262072) false = box27660_12_gram17_left := by decide +kernel

private def box27660_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram17_run0 0 0 1 7 (-140339654262072) true).map Grid.toRows)
private def box27660_12_gram17_right : Option (Grid 12) := box27660_12_gram17_rightRows.map Grid.ofRows
private theorem box27660_12_gram17_right_eq : splitChild? row27660Orientation.signs box27660_12_gram17_run0 0 0 1 7 (-140339654262072) true = box27660_12_gram17_right := by decide +kernel

private def box27660_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram17_left.bind (run row27660Orientation.signs 13 0x85b7b175b5a29540b25442518541502121748793547187417341))).map Grid.toRows)
private def box27660_12_gram18_run0 : Option (Grid 12) := box27660_12_gram18_run0Rows.map Grid.ofRows
private theorem box27660_12_gram18_run0_eq : (box27660_12_gram17_left.bind (run row27660Orientation.signs 13 0x85b7b175b5a29540b25442518541502121748793547187417341)) = box27660_12_gram18_run0 := by decide +kernel

private theorem box27660_12_gram18_run : box27660_12_gram17_left.bind (run row27660Orientation.signs 13 0x85b7b175b5a29540b25442518541502121748793547187417341) = box27660_12_gram18_run0 :=
  box27660_12_gram18_run0_eq

private def box27660_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram18_run0 0 0 3 4 (189422890477302) false).map Grid.toRows)
private def box27660_12_gram18_left : Option (Grid 12) := box27660_12_gram18_leftRows.map Grid.ofRows
private theorem box27660_12_gram18_left_eq : splitChild? row27660Orientation.signs box27660_12_gram18_run0 0 0 3 4 (189422890477302) false = box27660_12_gram18_left := by decide +kernel

private def box27660_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram18_run0 0 0 3 4 (189422890477302) true).map Grid.toRows)
private def box27660_12_gram18_right : Option (Grid 12) := box27660_12_gram18_rightRows.map Grid.ofRows
private theorem box27660_12_gram18_right_eq : splitChild? row27660Orientation.signs box27660_12_gram18_run0 0 0 3 4 (189422890477302) true = box27660_12_gram18_right := by decide +kernel

private def box27660_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram18_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341))).map Grid.toRows)
private def box27660_12_gram19_run0 : Option (Grid 12) := box27660_12_gram19_run0Rows.map Grid.ofRows
private theorem box27660_12_gram19_run0_eq : (box27660_12_gram18_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341)) = box27660_12_gram19_run0 := by decide +kernel

private theorem box27660_12_gram19_run : box27660_12_gram18_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341) = box27660_12_gram19_run0 :=
  box27660_12_gram19_run0_eq

def box27660_12_gram19 : Tree 12 := .close 7 0x85b7879585939583957373415341
private theorem box27660_12_gram19_checked : box27660_12_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram19_run (by decide +kernel)

private def box27660_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram18_right.bind (run row27660Orientation.signs 15 0x51b4b584b184b574819354818451854185b7918487938493819391437341))).map Grid.toRows)
private def box27660_12_gram20_run0 : Option (Grid 12) := box27660_12_gram20_run0Rows.map Grid.ofRows
private theorem box27660_12_gram20_run0_eq : (box27660_12_gram18_right.bind (run row27660Orientation.signs 15 0x51b4b584b184b574819354818451854185b7918487938493819391437341)) = box27660_12_gram20_run0 := by decide +kernel

private theorem box27660_12_gram20_run : box27660_12_gram18_right.bind (run row27660Orientation.signs 15 0x51b4b584b184b574819354818451854185b7918487938493819391437341) = box27660_12_gram20_run0 :=
  box27660_12_gram20_run0_eq

def box27660_12_gram20 : Tree 12 := .close 15 0x51b4b584b184b574819354818451854185b7918487938493819391437341
private theorem box27660_12_gram20_checked : box27660_12_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram20_run (by decide +kernel)

def box27660_12_gram18 : Tree 12 := .split 13 0x85b7b175b5a29540b25442518541502121748793547187417341 3 4 (189422890477302) box27660_12_gram19 box27660_12_gram20
private theorem box27660_12_gram18_checked : box27660_12_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram18_run box27660_12_gram18_left_eq box27660_12_gram18_right_eq box27660_12_gram19_checked box27660_12_gram20_checked

private def box27660_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram17_right.bind (run row27660Orientation.signs 2 0x53415471))).map Grid.toRows)
private def box27660_12_gram21_run0 : Option (Grid 12) := box27660_12_gram21_run0Rows.map Grid.ofRows
private theorem box27660_12_gram21_run0_eq : (box27660_12_gram17_right.bind (run row27660Orientation.signs 2 0x53415471)) = box27660_12_gram21_run0 := by decide +kernel

private theorem box27660_12_gram21_run : box27660_12_gram17_right.bind (run row27660Orientation.signs 2 0x53415471) = box27660_12_gram21_run0 :=
  box27660_12_gram21_run0_eq

private def box27660_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram21_run0 0 0 3 4 (189422890477302) false).map Grid.toRows)
private def box27660_12_gram21_left : Option (Grid 12) := box27660_12_gram21_leftRows.map Grid.ofRows
private theorem box27660_12_gram21_left_eq : splitChild? row27660Orientation.signs box27660_12_gram21_run0 0 0 3 4 (189422890477302) false = box27660_12_gram21_left := by decide +kernel

private def box27660_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram21_run0 0 0 3 4 (189422890477302) true).map Grid.toRows)
private def box27660_12_gram21_right : Option (Grid 12) := box27660_12_gram21_rightRows.map Grid.ofRows
private theorem box27660_12_gram21_right_eq : splitChild? row27660Orientation.signs box27660_12_gram21_run0 0 0 3 4 (189422890477302) true = box27660_12_gram21_right := by decide +kernel

private def box27660_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram21_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341))).map Grid.toRows)
private def box27660_12_gram22_run0 : Option (Grid 12) := box27660_12_gram22_run0Rows.map Grid.ofRows
private theorem box27660_12_gram22_run0_eq : (box27660_12_gram21_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341)) = box27660_12_gram22_run0 := by decide +kernel

private theorem box27660_12_gram22_run : box27660_12_gram21_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341) = box27660_12_gram22_run0 :=
  box27660_12_gram22_run0_eq

def box27660_12_gram22 : Tree 12 := .close 8 0x73b8b375874184938193914373415341
private theorem box27660_12_gram22_checked : box27660_12_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram22_run (by decide +kernel)

private def box27660_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram21_right.bind (run row27660Orientation.signs 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031))).map Grid.toRows)
private def box27660_12_gram23_run0 : Option (Grid 12) := box27660_12_gram23_run0Rows.map Grid.ofRows
private theorem box27660_12_gram23_run0_eq : (box27660_12_gram21_right.bind (run row27660Orientation.signs 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031)) = box27660_12_gram23_run0 := by decide +kernel

private theorem box27660_12_gram23_run : box27660_12_gram21_right.bind (run row27660Orientation.signs 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031) = box27660_12_gram23_run0 :=
  box27660_12_gram23_run0_eq

def box27660_12_gram23 : Tree 12 := .close 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031
private theorem box27660_12_gram23_checked : box27660_12_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram23_run (by decide +kernel)

def box27660_12_gram21 : Tree 12 := .split 2 0x53415471 3 4 (189422890477302) box27660_12_gram22 box27660_12_gram23
private theorem box27660_12_gram21_checked : box27660_12_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram21_run box27660_12_gram21_left_eq box27660_12_gram21_right_eq box27660_12_gram22_checked box27660_12_gram23_checked

def box27660_12_gram17 : Tree 12 := .split 3 0x918484934031 1 7 (-140339654262072) box27660_12_gram18 box27660_12_gram21
private theorem box27660_12_gram17_checked : box27660_12_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram17_run box27660_12_gram17_left_eq box27660_12_gram17_right_eq box27660_12_gram18_checked box27660_12_gram21_checked

def box27660_12_gram13 : Tree 12 := .split 2 0x95415471 3 4 (170255231025964) box27660_12_gram14 box27660_12_gram17
private theorem box27660_12_gram13_checked : box27660_12_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram13_run box27660_12_gram13_left_eq box27660_12_gram13_right_eq box27660_12_gram14_checked box27660_12_gram17_checked

def box27660_12_gram7 : Tree 12 := .split 0 0x0 1 7 (-163089952817595) box27660_12_gram8 box27660_12_gram13
private theorem box27660_12_gram7_checked : box27660_12_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram7_run box27660_12_gram7_left_eq box27660_12_gram7_right_eq box27660_12_gram8_checked box27660_12_gram13_checked

def box27660_12_gram1 : Tree 12 := .split 1 0x9174 3 4 (131919912123289) box27660_12_gram2 box27660_12_gram7
private theorem box27660_12_gram1_checked : box27660_12_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram1_run box27660_12_gram1_left_eq box27660_12_gram1_right_eq box27660_12_gram2_checked box27660_12_gram7_checked

private theorem box27660_12_gram24_run : box27660_12_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_12_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_12_gram0_right

private def box27660_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram0_right 0 0 3 4 (131919912123289) false).map Grid.toRows)
private def box27660_12_gram24_left : Option (Grid 12) := box27660_12_gram24_leftRows.map Grid.ofRows
private theorem box27660_12_gram24_left_eq : splitChild? row27660Orientation.signs box27660_12_gram0_right 0 0 3 4 (131919912123289) false = box27660_12_gram24_left := by decide +kernel

private def box27660_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram0_right 0 0 3 4 (131919912123289) true).map Grid.toRows)
private def box27660_12_gram24_right : Option (Grid 12) := box27660_12_gram24_rightRows.map Grid.ofRows
private theorem box27660_12_gram24_right_eq : splitChild? row27660Orientation.signs box27660_12_gram0_right 0 0 3 4 (131919912123289) true = box27660_12_gram24_right := by decide +kernel

private def box27660_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram24_left.bind (run row27660Orientation.signs 12 0x849032104081502184902150408150218490215080435043))).map Grid.toRows)
private def box27660_12_gram25_run0 : Option (Grid 12) := box27660_12_gram25_run0Rows.map Grid.ofRows
private theorem box27660_12_gram25_run0_eq : (box27660_12_gram24_left.bind (run row27660Orientation.signs 12 0x849032104081502184902150408150218490215080435043)) = box27660_12_gram25_run0 := by decide +kernel

private theorem box27660_12_gram25_run : box27660_12_gram24_left.bind (run row27660Orientation.signs 12 0x849032104081502184902150408150218490215080435043) = box27660_12_gram25_run0 :=
  box27660_12_gram25_run0_eq

private def box27660_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram25_run0 0 0 1 7 (-72088758595504) false).map Grid.toRows)
private def box27660_12_gram25_left : Option (Grid 12) := box27660_12_gram25_leftRows.map Grid.ofRows
private theorem box27660_12_gram25_left_eq : splitChild? row27660Orientation.signs box27660_12_gram25_run0 0 0 1 7 (-72088758595504) false = box27660_12_gram25_left := by decide +kernel

private def box27660_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram25_run0 0 0 1 7 (-72088758595504) true).map Grid.toRows)
private def box27660_12_gram25_right : Option (Grid 12) := box27660_12_gram25_rightRows.map Grid.ofRows
private theorem box27660_12_gram25_right_eq : splitChild? row27660Orientation.signs box27660_12_gram25_run0 0 0 1 7 (-72088758595504) true = box27660_12_gram25_right := by decide +kernel

private theorem box27660_12_gram26_run : box27660_12_gram25_left.bind (run row27660Orientation.signs 0 0x0) = box27660_12_gram25_left :=
  run_from_zero row27660Orientation.signs 0 box27660_12_gram25_left

private def box27660_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram25_left 0 0 3 4 (93584593220613) false).map Grid.toRows)
private def box27660_12_gram26_left : Option (Grid 12) := box27660_12_gram26_leftRows.map Grid.ofRows
private theorem box27660_12_gram26_left_eq : splitChild? row27660Orientation.signs box27660_12_gram25_left 0 0 3 4 (93584593220613) false = box27660_12_gram26_left := by decide +kernel

private def box27660_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram25_left 0 0 3 4 (93584593220613) true).map Grid.toRows)
private def box27660_12_gram26_right : Option (Grid 12) := box27660_12_gram26_rightRows.map Grid.ofRows
private theorem box27660_12_gram26_right_eq : splitChild? row27660Orientation.signs box27660_12_gram25_left 0 0 3 4 (93584593220613) true = box27660_12_gram26_right := by decide +kernel

private def box27660_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram26_left.bind (run row27660Orientation.signs 30 0xb263b653b253b5434381b6316521b48021808250325054308230b13053105210b1756194b384b07464938193b083b543914380435043854140315430))).map Grid.toRows)
private def box27660_12_gram27_run0 : Option (Grid 12) := box27660_12_gram27_run0Rows.map Grid.ofRows
private theorem box27660_12_gram27_run0_eq : (box27660_12_gram26_left.bind (run row27660Orientation.signs 30 0xb263b653b253b5434381b6316521b48021808250325054308230b13053105210b1756194b384b07464938193b083b543914380435043854140315430)) = box27660_12_gram27_run0 := by decide +kernel

private theorem box27660_12_gram27_run : box27660_12_gram26_left.bind (run row27660Orientation.signs 30 0xb263b653b253b5434381b6316521b48021808250325054308230b13053105210b1756194b384b07464938193b083b543914380435043854140315430) = box27660_12_gram27_run0 :=
  box27660_12_gram27_run0_eq

def box27660_12_gram27 : Tree 12 := .close 30 0xb263b653b253b5434381b6316521b48021808250325054308230b13053105210b1756194b384b07464938193b083b543914380435043854140315430
private theorem box27660_12_gram27_checked : box27660_12_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram27_run (by decide +kernel)

private def box27660_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram26_right.bind (run row27660Orientation.signs 9 0xb175b184b193b983b183b543b38484939143))).map Grid.toRows)
private def box27660_12_gram28_run0 : Option (Grid 12) := box27660_12_gram28_run0Rows.map Grid.ofRows
private theorem box27660_12_gram28_run0_eq : (box27660_12_gram26_right.bind (run row27660Orientation.signs 9 0xb175b184b193b983b183b543b38484939143)) = box27660_12_gram28_run0 := by decide +kernel

private theorem box27660_12_gram28_run : box27660_12_gram26_right.bind (run row27660Orientation.signs 9 0xb175b184b193b983b183b543b38484939143) = box27660_12_gram28_run0 :=
  box27660_12_gram28_run0_eq

def box27660_12_gram28 : Tree 12 := .close 9 0xb175b184b193b983b183b543b38484939143
private theorem box27660_12_gram28_checked : box27660_12_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram28_run (by decide +kernel)

def box27660_12_gram26 : Tree 12 := .split 0 0x0 3 4 (93584593220613) box27660_12_gram27 box27660_12_gram28
private theorem box27660_12_gram26_checked : box27660_12_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram26_run box27660_12_gram26_left_eq box27660_12_gram26_right_eq box27660_12_gram27_checked box27660_12_gram28_checked

private def box27660_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram25_right.bind (run row27660Orientation.signs 10 0x43b8b398b983b380b084b071b184b17471545471))).map Grid.toRows)
private def box27660_12_gram29_run0 : Option (Grid 12) := box27660_12_gram29_run0Rows.map Grid.ofRows
private theorem box27660_12_gram29_run0_eq : (box27660_12_gram25_right.bind (run row27660Orientation.signs 10 0x43b8b398b983b380b084b071b184b17471545471)) = box27660_12_gram29_run0 := by decide +kernel

private theorem box27660_12_gram29_run : box27660_12_gram25_right.bind (run row27660Orientation.signs 10 0x43b8b398b983b380b084b071b184b17471545471) = box27660_12_gram29_run0 :=
  box27660_12_gram29_run0_eq

def box27660_12_gram29 : Tree 12 := .close 10 0x43b8b398b983b380b084b071b184b17471545471
private theorem box27660_12_gram29_checked : box27660_12_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram29_run (by decide +kernel)

def box27660_12_gram25 : Tree 12 := .split 12 0x849032104081502184902150408150218490215080435043 1 7 (-72088758595504) box27660_12_gram26 box27660_12_gram29
private theorem box27660_12_gram25_checked : box27660_12_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram25_run box27660_12_gram25_left_eq box27660_12_gram25_right_eq box27660_12_gram26_checked box27660_12_gram29_checked

private theorem box27660_12_gram30_run : box27660_12_gram24_right.bind (run row27660Orientation.signs 0 0x0) = box27660_12_gram24_right :=
  run_from_zero row27660Orientation.signs 0 box27660_12_gram24_right

private def box27660_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram24_right 0 0 1 7 (-72088758595504) false).map Grid.toRows)
private def box27660_12_gram30_left : Option (Grid 12) := box27660_12_gram30_leftRows.map Grid.ofRows
private theorem box27660_12_gram30_left_eq : splitChild? row27660Orientation.signs box27660_12_gram24_right 0 0 1 7 (-72088758595504) false = box27660_12_gram30_left := by decide +kernel

private def box27660_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram24_right 0 0 1 7 (-72088758595504) true).map Grid.toRows)
private def box27660_12_gram30_right : Option (Grid 12) := box27660_12_gram30_rightRows.map Grid.ofRows
private theorem box27660_12_gram30_right_eq : splitChild? row27660Orientation.signs box27660_12_gram24_right 0 0 1 7 (-72088758595504) true = box27660_12_gram30_right := by decide +kernel

private def box27660_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram30_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_12_gram31_run0 : Option (Grid 12) := box27660_12_gram31_run0Rows.map Grid.ofRows
private theorem box27660_12_gram31_run0_eq : (box27660_12_gram30_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_12_gram31_run0 := by decide +kernel

private theorem box27660_12_gram31_run : box27660_12_gram30_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_12_gram31_run0 :=
  box27660_12_gram31_run0_eq

private def box27660_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram31_run0 0 0 3 4 (170255231025964) false).map Grid.toRows)
private def box27660_12_gram31_left : Option (Grid 12) := box27660_12_gram31_leftRows.map Grid.ofRows
private theorem box27660_12_gram31_left_eq : splitChild? row27660Orientation.signs box27660_12_gram31_run0 0 0 3 4 (170255231025964) false = box27660_12_gram31_left := by decide +kernel

private def box27660_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram31_run0 0 0 3 4 (170255231025964) true).map Grid.toRows)
private def box27660_12_gram31_right : Option (Grid 12) := box27660_12_gram31_rightRows.map Grid.ofRows
private theorem box27660_12_gram31_right_eq : splitChild? row27660Orientation.signs box27660_12_gram31_run0 0 0 3 4 (170255231025964) true = box27660_12_gram31_right := by decide +kernel

private def box27660_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram31_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031))).map Grid.toRows)
private def box27660_12_gram32_run0 : Option (Grid 12) := box27660_12_gram32_run0Rows.map Grid.ofRows
private theorem box27660_12_gram32_run0_eq : (box27660_12_gram31_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031)) = box27660_12_gram32_run0 := by decide +kernel

private theorem box27660_12_gram32_run : box27660_12_gram31_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031) = box27660_12_gram32_run0 :=
  box27660_12_gram32_run0_eq

private def box27660_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram32_run0 0 0 1 7 (-94839057151027) false).map Grid.toRows)
private def box27660_12_gram32_left : Option (Grid 12) := box27660_12_gram32_leftRows.map Grid.ofRows
private theorem box27660_12_gram32_left_eq : splitChild? row27660Orientation.signs box27660_12_gram32_run0 0 0 1 7 (-94839057151027) false = box27660_12_gram32_left := by decide +kernel

private def box27660_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram32_run0 0 0 1 7 (-94839057151027) true).map Grid.toRows)
private def box27660_12_gram32_right : Option (Grid 12) := box27660_12_gram32_rightRows.map Grid.ofRows
private theorem box27660_12_gram32_right_eq : splitChild? row27660Orientation.signs box27660_12_gram32_run0 0 0 1 7 (-94839057151027) true = box27660_12_gram32_right := by decide +kernel

private def box27660_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram32_left.bind (run row27660Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27660_12_gram33_run0 : Option (Grid 12) := box27660_12_gram33_run0Rows.map Grid.ofRows
private theorem box27660_12_gram33_run0_eq : (box27660_12_gram32_left.bind (run row27660Orientation.signs 1 0xb175)) = box27660_12_gram33_run0 := by decide +kernel

private theorem box27660_12_gram33_run : box27660_12_gram32_left.bind (run row27660Orientation.signs 1 0xb175) = box27660_12_gram33_run0 :=
  box27660_12_gram33_run0_eq

private def box27660_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram33_run0 0 0 3 4 (151087571574626) false).map Grid.toRows)
private def box27660_12_gram33_left : Option (Grid 12) := box27660_12_gram33_leftRows.map Grid.ofRows
private theorem box27660_12_gram33_left_eq : splitChild? row27660Orientation.signs box27660_12_gram33_run0 0 0 3 4 (151087571574626) false = box27660_12_gram33_left := by decide +kernel

private def box27660_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram33_run0 0 0 3 4 (151087571574626) true).map Grid.toRows)
private def box27660_12_gram33_right : Option (Grid 12) := box27660_12_gram33_rightRows.map Grid.ofRows
private theorem box27660_12_gram33_right_eq : splitChild? row27660Orientation.signs box27660_12_gram33_run0 0 0 3 4 (151087571574626) true = box27660_12_gram33_right := by decide +kernel

private def box27660_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram33_left.bind (run row27660Orientation.signs 16 0xb193b981b381b940b398b984b184b07484938193b07391439043734170414031))).map Grid.toRows)
private def box27660_12_gram34_run0 : Option (Grid 12) := box27660_12_gram34_run0Rows.map Grid.ofRows
private theorem box27660_12_gram34_run0_eq : (box27660_12_gram33_left.bind (run row27660Orientation.signs 16 0xb193b981b381b940b398b984b184b07484938193b07391439043734170414031)) = box27660_12_gram34_run0 := by decide +kernel

private theorem box27660_12_gram34_run : box27660_12_gram33_left.bind (run row27660Orientation.signs 16 0xb193b981b381b940b398b984b184b07484938193b07391439043734170414031) = box27660_12_gram34_run0 :=
  box27660_12_gram34_run0_eq

def box27660_12_gram34 : Tree 12 := .close 16 0xb193b981b381b940b398b984b184b07484938193b07391439043734170414031
private theorem box27660_12_gram34_checked : box27660_12_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram34_run (by decide +kernel)

private def box27660_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram33_right.bind (run row27660Orientation.signs 12 0x80b780b4b084b0718741b184849381939143804370414031))).map Grid.toRows)
private def box27660_12_gram35_run0 : Option (Grid 12) := box27660_12_gram35_run0Rows.map Grid.ofRows
private theorem box27660_12_gram35_run0_eq : (box27660_12_gram33_right.bind (run row27660Orientation.signs 12 0x80b780b4b084b0718741b184849381939143804370414031)) = box27660_12_gram35_run0 := by decide +kernel

private theorem box27660_12_gram35_run : box27660_12_gram33_right.bind (run row27660Orientation.signs 12 0x80b780b4b084b0718741b184849381939143804370414031) = box27660_12_gram35_run0 :=
  box27660_12_gram35_run0_eq

def box27660_12_gram35 : Tree 12 := .close 12 0x80b780b4b084b0718741b184849381939143804370414031
private theorem box27660_12_gram35_checked : box27660_12_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram35_run (by decide +kernel)

def box27660_12_gram33 : Tree 12 := .split 1 0xb175 3 4 (151087571574626) box27660_12_gram34 box27660_12_gram35
private theorem box27660_12_gram33_checked : box27660_12_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram33_run box27660_12_gram33_left_eq box27660_12_gram33_right_eq box27660_12_gram34_checked box27660_12_gram35_checked

private def box27660_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram32_right.bind (run row27660Orientation.signs 15 0x704373b843b8b375b593b983b398b983b3819540b184b174547187417341))).map Grid.toRows)
private def box27660_12_gram36_run0 : Option (Grid 12) := box27660_12_gram36_run0Rows.map Grid.ofRows
private theorem box27660_12_gram36_run0_eq : (box27660_12_gram32_right.bind (run row27660Orientation.signs 15 0x704373b843b8b375b593b983b398b983b3819540b184b174547187417341)) = box27660_12_gram36_run0 := by decide +kernel

private theorem box27660_12_gram36_run : box27660_12_gram32_right.bind (run row27660Orientation.signs 15 0x704373b843b8b375b593b983b398b983b3819540b184b174547187417341) = box27660_12_gram36_run0 :=
  box27660_12_gram36_run0_eq

def box27660_12_gram36 : Tree 12 := .close 15 0x704373b843b8b375b593b983b398b983b3819540b184b174547187417341
private theorem box27660_12_gram36_checked : box27660_12_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram36_run (by decide +kernel)

def box27660_12_gram32 : Tree 12 := .split 7 0x8193954191408493914353414031 1 7 (-94839057151027) box27660_12_gram33 box27660_12_gram36
private theorem box27660_12_gram32_checked : box27660_12_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram32_run box27660_12_gram32_left_eq box27660_12_gram32_right_eq box27660_12_gram33_checked box27660_12_gram36_checked

private def box27660_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram31_right.bind (run row27660Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box27660_12_gram37_run0 : Option (Grid 12) := box27660_12_gram37_run0Rows.map Grid.ofRows
private theorem box27660_12_gram37_run0_eq : (box27660_12_gram31_right.bind (run row27660Orientation.signs 2 0x91848493)) = box27660_12_gram37_run0 := by decide +kernel

private theorem box27660_12_gram37_run : box27660_12_gram31_right.bind (run row27660Orientation.signs 2 0x91848493) = box27660_12_gram37_run0 :=
  box27660_12_gram37_run0_eq

private def box27660_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram37_run0 0 0 1 7 (-94839057151027) false).map Grid.toRows)
private def box27660_12_gram37_left : Option (Grid 12) := box27660_12_gram37_leftRows.map Grid.ofRows
private theorem box27660_12_gram37_left_eq : splitChild? row27660Orientation.signs box27660_12_gram37_run0 0 0 1 7 (-94839057151027) false = box27660_12_gram37_left := by decide +kernel

private def box27660_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram37_run0 0 0 1 7 (-94839057151027) true).map Grid.toRows)
private def box27660_12_gram37_right : Option (Grid 12) := box27660_12_gram37_rightRows.map Grid.ofRows
private theorem box27660_12_gram37_right_eq : splitChild? row27660Orientation.signs box27660_12_gram37_run0 0 0 1 7 (-94839057151027) true = box27660_12_gram37_right := by decide +kernel

private def box27660_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram37_left.bind (run row27660Orientation.signs 3 0x5341b1755471))).map Grid.toRows)
private def box27660_12_gram38_run0 : Option (Grid 12) := box27660_12_gram38_run0Rows.map Grid.ofRows
private theorem box27660_12_gram38_run0_eq : (box27660_12_gram37_left.bind (run row27660Orientation.signs 3 0x5341b1755471)) = box27660_12_gram38_run0 := by decide +kernel

private theorem box27660_12_gram38_run : box27660_12_gram37_left.bind (run row27660Orientation.signs 3 0x5341b1755471) = box27660_12_gram38_run0 :=
  box27660_12_gram38_run0_eq

private def box27660_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram38_run0 0 0 3 4 (189422890477302) false).map Grid.toRows)
private def box27660_12_gram38_left : Option (Grid 12) := box27660_12_gram38_leftRows.map Grid.ofRows
private theorem box27660_12_gram38_left_eq : splitChild? row27660Orientation.signs box27660_12_gram38_run0 0 0 3 4 (189422890477302) false = box27660_12_gram38_left := by decide +kernel

private def box27660_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram38_run0 0 0 3 4 (189422890477302) true).map Grid.toRows)
private def box27660_12_gram38_right : Option (Grid 12) := box27660_12_gram38_rightRows.map Grid.ofRows
private theorem box27660_12_gram38_right_eq : splitChild? row27660Orientation.signs box27660_12_gram38_run0 0 0 3 4 (189422890477302) true = box27660_12_gram38_right := by decide +kernel

private def box27660_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram38_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b07187418041b398b1848193b983b3759184849391437341534170414031))).map Grid.toRows)
private def box27660_12_gram39_run0 : Option (Grid 12) := box27660_12_gram39_run0Rows.map Grid.ofRows
private theorem box27660_12_gram39_run0_eq : (box27660_12_gram38_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b07187418041b398b1848193b983b3759184849391437341534170414031)) = box27660_12_gram39_run0 := by decide +kernel

private theorem box27660_12_gram39_run : box27660_12_gram38_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b07187418041b398b1848193b983b3759184849391437341534170414031) = box27660_12_gram39_run0 :=
  box27660_12_gram39_run0_eq

def box27660_12_gram39 : Tree 12 := .close 19 0x80b780b4b084b073b07187418041b398b1848193b983b3759184849391437341534170414031
private theorem box27660_12_gram39_checked : box27660_12_gram39.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram39_run (by decide +kernel)

private def box27660_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram38_right.bind (run row27660Orientation.signs 26 0x80538043807287518451703170b885b782b7b084b5a2b091b981b271b071874185418041b1848193918484939143734150414031))).map Grid.toRows)
private def box27660_12_gram40_run0 : Option (Grid 12) := box27660_12_gram40_run0Rows.map Grid.ofRows
private theorem box27660_12_gram40_run0_eq : (box27660_12_gram38_right.bind (run row27660Orientation.signs 26 0x80538043807287518451703170b885b782b7b084b5a2b091b981b271b071874185418041b1848193918484939143734150414031)) = box27660_12_gram40_run0 := by decide +kernel

private theorem box27660_12_gram40_run : box27660_12_gram38_right.bind (run row27660Orientation.signs 26 0x80538043807287518451703170b885b782b7b084b5a2b091b981b271b071874185418041b1848193918484939143734150414031) = box27660_12_gram40_run0 :=
  box27660_12_gram40_run0_eq

def box27660_12_gram40 : Tree 12 := .close 26 0x80538043807287518451703170b885b782b7b084b5a2b091b981b271b071874185418041b1848193918484939143734150414031
private theorem box27660_12_gram40_checked : box27660_12_gram40.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram40_run (by decide +kernel)

def box27660_12_gram38 : Tree 12 := .split 3 0x5341b1755471 3 4 (189422890477302) box27660_12_gram39 box27660_12_gram40
private theorem box27660_12_gram38_checked : box27660_12_gram38.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram38_run box27660_12_gram38_left_eq box27660_12_gram38_right_eq box27660_12_gram39_checked box27660_12_gram40_checked

private def box27660_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram37_right.bind (run row27660Orientation.signs 4 0x7031b17454717341))).map Grid.toRows)
private def box27660_12_gram41_run0 : Option (Grid 12) := box27660_12_gram41_run0Rows.map Grid.ofRows
private theorem box27660_12_gram41_run0_eq : (box27660_12_gram37_right.bind (run row27660Orientation.signs 4 0x7031b17454717341)) = box27660_12_gram41_run0 := by decide +kernel

private theorem box27660_12_gram41_run : box27660_12_gram37_right.bind (run row27660Orientation.signs 4 0x7031b17454717341) = box27660_12_gram41_run0 :=
  box27660_12_gram41_run0_eq

private def box27660_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram41_run0 0 0 3 4 (189422890477302) false).map Grid.toRows)
private def box27660_12_gram41_left : Option (Grid 12) := box27660_12_gram41_leftRows.map Grid.ofRows
private theorem box27660_12_gram41_left_eq : splitChild? row27660Orientation.signs box27660_12_gram41_run0 0 0 3 4 (189422890477302) false = box27660_12_gram41_left := by decide +kernel

private def box27660_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_12_gram41_run0 0 0 3 4 (189422890477302) true).map Grid.toRows)
private def box27660_12_gram41_right : Option (Grid 12) := box27660_12_gram41_rightRows.map Grid.ofRows
private theorem box27660_12_gram41_right_eq : splitChild? row27660Orientation.signs box27660_12_gram41_run0 0 0 3 4 (189422890477302) true = box27660_12_gram41_right := by decide +kernel

private def box27660_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram41_left.bind (run row27660Orientation.signs 32 0xb0737082b07287b182b1b281b1802180b270827082508230b130813073b870b8b39885b782b780b7b37580b4b0848043b5a2b981b271b0718741854180413250b984b18484938193914373415341704150414031))).map Grid.toRows)
private def box27660_12_gram42_run0 : Option (Grid 12) := box27660_12_gram42_run0Rows.map Grid.ofRows
private theorem box27660_12_gram42_run0_eq : (box27660_12_gram41_left.bind (run row27660Orientation.signs 32 0xb0737082b07287b182b1b281b1802180b270827082508230b130813073b870b8b39885b782b780b7b37580b4b0848043b5a2b981b271b0718741854180413250b984b18484938193914373415341704150414031)) = box27660_12_gram42_run0 := by decide +kernel

private def box27660_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram42_run0.bind (run row27660Orientation.signs 10 0xb0737082b07287b182b1b281b1802180b2708270))).map Grid.toRows)
private def box27660_12_gram42_run32 : Option (Grid 12) := box27660_12_gram42_run32Rows.map Grid.ofRows
private theorem box27660_12_gram42_run32_eq : (box27660_12_gram42_run0.bind (run row27660Orientation.signs 10 0xb0737082b07287b182b1b281b1802180b2708270)) = box27660_12_gram42_run32 := by decide +kernel

private theorem box27660_12_gram42_run : box27660_12_gram41_left.bind (run row27660Orientation.signs 42 0xb0737082b07287b182b1b281b1802180b270827082508230b130813073b870b8b39885b782b780b7b37580b4b0848043b5a2b981b271b0718741854180413250b984b18484938193914373415341704150414031) = box27660_12_gram42_run32 :=
  run_from_eq row27660Orientation.signs 32 10 0xb0737082b07287b182b1b281b1802180b270827082508230b130813073b870b8b39885b782b780b7b37580b4b0848043b5a2b981b271b0718741854180413250b984b18484938193914373415341704150414031 box27660_12_gram42_run0_eq (box27660_12_gram42_run32_eq)

def box27660_12_gram42 : Tree 12 := .close 42 0xb0737082b07287b182b1b281b1802180b270827082508230b130813073b870b8b39885b782b780b7b37580b4b0848043b5a2b981b271b0718741854180413250b984b18484938193914373415341704150414031
private theorem box27660_12_gram42_checked : box27660_12_gram42.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box27660_12_gram42_run (by decide +kernel)

private def box27660_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram41_right.bind (run row27660Orientation.signs 32 0x21b882b7b193b273827387b1b231b190b398b981b3818741b1902130b084819390538043b091b981b071b941804132509540b1849184849381939143534150414031))).map Grid.toRows)
private def box27660_12_gram43_run0 : Option (Grid 12) := box27660_12_gram43_run0Rows.map Grid.ofRows
private theorem box27660_12_gram43_run0_eq : (box27660_12_gram41_right.bind (run row27660Orientation.signs 32 0x21b882b7b193b273827387b1b231b190b398b981b3818741b1902130b084819390538043b091b981b071b941804132509540b1849184849381939143534150414031)) = box27660_12_gram43_run0 := by decide +kernel

private def box27660_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram43_run0.bind (run row27660Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box27660_12_gram43_run32 : Option (Grid 12) := box27660_12_gram43_run32Rows.map Grid.ofRows
private theorem box27660_12_gram43_run32_eq : (box27660_12_gram43_run0.bind (run row27660Orientation.signs 1 0x21b8)) = box27660_12_gram43_run32 := by decide +kernel

private theorem box27660_12_gram43_run : box27660_12_gram41_right.bind (run row27660Orientation.signs 33 0x21b882b7b193b273827387b1b231b190b398b981b3818741b1902130b084819390538043b091b981b071b941804132509540b1849184849381939143534150414031) = box27660_12_gram43_run32 :=
  run_from_eq row27660Orientation.signs 32 1 0x21b882b7b193b273827387b1b231b190b398b981b3818741b1902130b084819390538043b091b981b071b941804132509540b1849184849381939143534150414031 box27660_12_gram43_run0_eq (box27660_12_gram43_run32_eq)

def box27660_12_gram43 : Tree 12 := .close 33 0x21b882b7b193b273827387b1b231b190b398b981b3818741b1902130b084819390538043b091b981b071b941804132509540b1849184849381939143534150414031
private theorem box27660_12_gram43_checked : box27660_12_gram43.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram43_run (by decide +kernel)

def box27660_12_gram41 : Tree 12 := .split 4 0x7031b17454717341 3 4 (189422890477302) box27660_12_gram42 box27660_12_gram43
private theorem box27660_12_gram41_checked : box27660_12_gram41.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram41_run box27660_12_gram41_left_eq box27660_12_gram41_right_eq box27660_12_gram42_checked box27660_12_gram43_checked

def box27660_12_gram37 : Tree 12 := .split 2 0x91848493 1 7 (-94839057151027) box27660_12_gram38 box27660_12_gram41
private theorem box27660_12_gram37_checked : box27660_12_gram37.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram37_run box27660_12_gram37_left_eq box27660_12_gram37_right_eq box27660_12_gram38_checked box27660_12_gram41_checked

def box27660_12_gram31 : Tree 12 := .split 1 0x5471 3 4 (170255231025964) box27660_12_gram32 box27660_12_gram37
private theorem box27660_12_gram31_checked : box27660_12_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27660_12_gram31_run box27660_12_gram31_left_eq box27660_12_gram31_right_eq box27660_12_gram32_checked box27660_12_gram37_checked

private def box27660_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_12_gram30_right.bind (run row27660Orientation.signs 11 0x54717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27660_12_gram44_run0 : Option (Grid 12) := box27660_12_gram44_run0Rows.map Grid.ofRows
private theorem box27660_12_gram44_run0_eq : (box27660_12_gram30_right.bind (run row27660Orientation.signs 11 0x54717154547171545471715454717154547171545471)) = box27660_12_gram44_run0 := by decide +kernel

private theorem box27660_12_gram44_run : box27660_12_gram30_right.bind (run row27660Orientation.signs 11 0x54717154547171545471715454717154547171545471) = box27660_12_gram44_run0 :=
  box27660_12_gram44_run0_eq

def box27660_12_gram44 : Tree 12 := .close 11 0x54717154547171545471715454717154547171545471
private theorem box27660_12_gram44_checked : box27660_12_gram44.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27660_12_gram44_run (by decide +kernel)

def box27660_12_gram30 : Tree 12 := .split 0 0x0 1 7 (-72088758595504) box27660_12_gram31 box27660_12_gram44
private theorem box27660_12_gram30_checked : box27660_12_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram30_run box27660_12_gram30_left_eq box27660_12_gram30_right_eq box27660_12_gram31_checked box27660_12_gram44_checked

def box27660_12_gram24 : Tree 12 := .split 0 0x0 3 4 (131919912123289) box27660_12_gram25 box27660_12_gram30
private theorem box27660_12_gram24_checked : box27660_12_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_12_gram24_run box27660_12_gram24_left_eq box27660_12_gram24_right_eq box27660_12_gram25_checked box27660_12_gram30_checked

def box27660_12_gram0 : Tree 12 := .split 6 0x5021b398b5a2a15243818531 1 7 (-117589355706549) box27660_12_gram1 box27660_12_gram24
private theorem box27660_12_gram0_checked : box27660_12_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_12_start = true :=
  Tree.checkToFrom_split_eq box27660_12_gram0_run box27660_12_gram0_left_eq box27660_12_gram0_right_eq box27660_12_gram1_checked box27660_12_gram24_checked

def box27660_12 : CoherenceTree 12 := .box box27660_12_gram0

theorem box27660_12_checked : box27660_12.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27660_12_gram0)
    box27660_12_start_eq box27660_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
