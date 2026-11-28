module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box02.Bounds

/-! # Gram checks for row 27785 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram0_left.bind (run row27785Orientation.signs 3 0xb083b3846481))).map Grid.toRows)
private def box27785_2_gram1_run0 : Option (Grid 12) := box27785_2_gram1_run0Rows.map Grid.ofRows
private theorem box27785_2_gram1_run0_eq : (box27785_2_gram0_left.bind (run row27785Orientation.signs 3 0xb083b3846481)) = box27785_2_gram1_run0 := by decide +kernel

private theorem box27785_2_gram1_run : box27785_2_gram0_left.bind (run row27785Orientation.signs 3 0xb083b3846481) = box27785_2_gram1_run0 :=
  box27785_2_gram1_run0_eq

private def box27785_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram1_run0 0 0 3 4 (92762087044372) false).map Grid.toRows)
private def box27785_2_gram1_left : Option (Grid 12) := box27785_2_gram1_leftRows.map Grid.ofRows
private theorem box27785_2_gram1_left_eq : splitChild? row27785Orientation.signs box27785_2_gram1_run0 0 0 3 4 (92762087044372) false = box27785_2_gram1_left := by decide +kernel

private def box27785_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram1_run0 0 0 3 4 (92762087044372) true).map Grid.toRows)
private def box27785_2_gram1_right : Option (Grid 12) := box27785_2_gram1_rightRows.map Grid.ofRows
private theorem box27785_2_gram1_right_eq : splitChild? row27785Orientation.signs box27785_2_gram1_run0 0 0 3 4 (92762087044372) true = box27785_2_gram1_right := by decide +kernel

private def box27785_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram1_left.bind (run row27785Orientation.signs 13 0xb1934287a095b3845043b48184514351954154a3b19391435431))).map Grid.toRows)
private def box27785_2_gram2_run0 : Option (Grid 12) := box27785_2_gram2_run0Rows.map Grid.ofRows
private theorem box27785_2_gram2_run0_eq : (box27785_2_gram1_left.bind (run row27785Orientation.signs 13 0xb1934287a095b3845043b48184514351954154a3b19391435431)) = box27785_2_gram2_run0 := by decide +kernel

private theorem box27785_2_gram2_run : box27785_2_gram1_left.bind (run row27785Orientation.signs 13 0xb1934287a095b3845043b48184514351954154a3b19391435431) = box27785_2_gram2_run0 :=
  box27785_2_gram2_run0_eq

private def box27785_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram2_run0 0 0 4 8 (-141008948008315) false).map Grid.toRows)
private def box27785_2_gram2_left : Option (Grid 12) := box27785_2_gram2_leftRows.map Grid.ofRows
private theorem box27785_2_gram2_left_eq : splitChild? row27785Orientation.signs box27785_2_gram2_run0 0 0 4 8 (-141008948008315) false = box27785_2_gram2_left := by decide +kernel

private def box27785_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram2_run0 0 0 4 8 (-141008948008315) true).map Grid.toRows)
private def box27785_2_gram2_right : Option (Grid 12) := box27785_2_gram2_rightRows.map Grid.ofRows
private theorem box27785_2_gram2_right_eq : splitChild? row27785Orientation.signs box27785_2_gram2_run0 0 0 4 8 (-141008948008315) true = box27785_2_gram2_right := by decide +kernel

private def box27785_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram2_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_2_gram3_run0 : Option (Grid 12) := box27785_2_gram3_run0Rows.map Grid.ofRows
private theorem box27785_2_gram3_run0_eq : (box27785_2_gram2_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_2_gram3_run0 := by decide +kernel

private theorem box27785_2_gram3_run : box27785_2_gram2_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_2_gram3_run0 :=
  box27785_2_gram3_run0_eq

def box27785_2_gram3 : Tree 12 := .close 1 0xb384
private theorem box27785_2_gram3_checked : box27785_2_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram3_run (by decide +kernel)

private def box27785_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram2_right.bind (run row27785Orientation.signs 2 0x85a4a784))).map Grid.toRows)
private def box27785_2_gram4_run0 : Option (Grid 12) := box27785_2_gram4_run0Rows.map Grid.ofRows
private theorem box27785_2_gram4_run0_eq : (box27785_2_gram2_right.bind (run row27785Orientation.signs 2 0x85a4a784)) = box27785_2_gram4_run0 := by decide +kernel

private theorem box27785_2_gram4_run : box27785_2_gram2_right.bind (run row27785Orientation.signs 2 0x85a4a784) = box27785_2_gram4_run0 :=
  box27785_2_gram4_run0_eq

private def box27785_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram4_run0 0 0 3 4 (74128297503493) false).map Grid.toRows)
private def box27785_2_gram4_left : Option (Grid 12) := box27785_2_gram4_leftRows.map Grid.ofRows
private theorem box27785_2_gram4_left_eq : splitChild? row27785Orientation.signs box27785_2_gram4_run0 0 0 3 4 (74128297503493) false = box27785_2_gram4_left := by decide +kernel

private def box27785_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram4_run0 0 0 3 4 (74128297503493) true).map Grid.toRows)
private def box27785_2_gram4_right : Option (Grid 12) := box27785_2_gram4_rightRows.map Grid.ofRows
private theorem box27785_2_gram4_right_eq : splitChild? row27785Orientation.signs box27785_2_gram4_run0 0 0 3 4 (74128297503493) true = box27785_2_gram4_right := by decide +kernel

private def box27785_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram4_left.bind (run row27785Orientation.signs 27 0x706276b160b9b7a8b09896a561a5ba85a68585a471a480a470a4a954a154a05454a3b59398539543b043a04390439541534154314031))).map Grid.toRows)
private def box27785_2_gram5_run0 : Option (Grid 12) := box27785_2_gram5_run0Rows.map Grid.ofRows
private theorem box27785_2_gram5_run0_eq : (box27785_2_gram4_left.bind (run row27785Orientation.signs 27 0x706276b160b9b7a8b09896a561a5ba85a68585a471a480a470a4a954a154a05454a3b59398539543b043a04390439541534154314031)) = box27785_2_gram5_run0 := by decide +kernel

private theorem box27785_2_gram5_run : box27785_2_gram4_left.bind (run row27785Orientation.signs 27 0x706276b160b9b7a8b09896a561a5ba85a68585a471a480a470a4a954a154a05454a3b59398539543b043a04390439541534154314031) = box27785_2_gram5_run0 :=
  box27785_2_gram5_run0_eq

def box27785_2_gram5 : Tree 12 := .close 27 0x706276b160b9b7a8b09896a561a5ba85a68585a471a480a470a4a954a154a05454a3b59398539543b043a04390439541534154314031
private theorem box27785_2_gram5_checked : box27785_2_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram5_run (by decide +kernel)

private def box27785_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram4_right.bind (run row27785Orientation.signs 32 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74a05454a3b59373515341ba40a3b8b7a875a4ba74a05454a3a043ba40a3b8b7a8b490ba40ba74b193b083b043b490b384b084a0549143b043a043904380434031))).map Grid.toRows)
private def box27785_2_gram6_run0 : Option (Grid 12) := box27785_2_gram6_run0Rows.map Grid.ofRows
private theorem box27785_2_gram6_run0_eq : (box27785_2_gram4_right.bind (run row27785Orientation.signs 32 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74a05454a3b59373515341ba40a3b8b7a875a4ba74a05454a3a043ba40a3b8b7a8b490ba40ba74b193b083b043b490b384b084a0549143b043a043904380434031)) = box27785_2_gram6_run0 := by decide +kernel

private def box27785_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram6_run0.bind (run row27785Orientation.signs 32 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74))).map Grid.toRows)
private def box27785_2_gram6_run32 : Option (Grid 12) := box27785_2_gram6_run32Rows.map Grid.ofRows
private theorem box27785_2_gram6_run32_eq : (box27785_2_gram6_run0.bind (run row27785Orientation.signs 32 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74)) = box27785_2_gram6_run32 := by decide +kernel

private def box27785_2_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram6_run32.bind (run row27785Orientation.signs 29 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b8))).map Grid.toRows)
private def box27785_2_gram6_run64 : Option (Grid 12) := box27785_2_gram6_run64Rows.map Grid.ofRows
private theorem box27785_2_gram6_run64_eq : (box27785_2_gram6_run32.bind (run row27785Orientation.signs 29 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b8)) = box27785_2_gram6_run64 := by decide +kernel

private theorem box27785_2_gram6_run : box27785_2_gram4_right.bind (run row27785Orientation.signs 93 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74a05454a3b59373515341ba40a3b8b7a875a4ba74a05454a3a043ba40a3b8b7a8b490ba40ba74b193b083b043b490b384b084a0549143b043a043904380434031) = box27785_2_gram6_run64 :=
  run_from_eq row27785Orientation.signs 32 61 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74a05454a3b59373515341ba40a3b8b7a875a4ba74a05454a3a043ba40a3b8b7a8b490ba40ba74b193b083b043b490b384b084a0549143b043a043904380434031 box27785_2_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 29 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74 box27785_2_gram6_run32_eq (box27785_2_gram6_run64_eq))

private def box27785_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram6_run64 0 0 4 8 (-123651213070318) false).map Grid.toRows)
private def box27785_2_gram6_left : Option (Grid 12) := box27785_2_gram6_leftRows.map Grid.ofRows
private theorem box27785_2_gram6_left_eq : splitChild? row27785Orientation.signs box27785_2_gram6_run64 0 0 4 8 (-123651213070318) false = box27785_2_gram6_left := by decide +kernel

private def box27785_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram6_run64 0 0 4 8 (-123651213070318) true).map Grid.toRows)
private def box27785_2_gram6_right : Option (Grid 12) := box27785_2_gram6_rightRows.map Grid.ofRows
private theorem box27785_2_gram6_right_eq : splitChild? row27785Orientation.signs box27785_2_gram6_run64 0 0 4 8 (-123651213070318) true = box27785_2_gram6_right := by decide +kernel

private def box27785_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram6_left.bind (run row27785Orientation.signs 19 0x706276b1b7818130617580b460b475a471a470a4a784b184b084b483a1438043753264813240))).map Grid.toRows)
private def box27785_2_gram7_run0 : Option (Grid 12) := box27785_2_gram7_run0Rows.map Grid.ofRows
private theorem box27785_2_gram7_run0_eq : (box27785_2_gram6_left.bind (run row27785Orientation.signs 19 0x706276b1b7818130617580b460b475a471a470a4a784b184b084b483a1438043753264813240)) = box27785_2_gram7_run0 := by decide +kernel

private theorem box27785_2_gram7_run : box27785_2_gram6_left.bind (run row27785Orientation.signs 19 0x706276b1b7818130617580b460b475a471a470a4a784b184b084b483a1438043753264813240) = box27785_2_gram7_run0 :=
  box27785_2_gram7_run0_eq

def box27785_2_gram7 : Tree 12 := .close 19 0x706276b1b7818130617580b460b475a471a470a4a784b184b084b483a1438043753264813240
private theorem box27785_2_gram7_checked : box27785_2_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram7_run (by decide +kernel)

private def box27785_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram6_right.bind (run row27785Orientation.signs 7 0x706276b1b7a8617575a471a4a784))).map Grid.toRows)
private def box27785_2_gram8_run0 : Option (Grid 12) := box27785_2_gram8_run0Rows.map Grid.ofRows
private theorem box27785_2_gram8_run0_eq : (box27785_2_gram6_right.bind (run row27785Orientation.signs 7 0x706276b1b7a8617575a471a4a784)) = box27785_2_gram8_run0 := by decide +kernel

private theorem box27785_2_gram8_run : box27785_2_gram6_right.bind (run row27785Orientation.signs 7 0x706276b1b7a8617575a471a4a784) = box27785_2_gram8_run0 :=
  box27785_2_gram8_run0_eq

def box27785_2_gram8 : Tree 12 := .close 7 0x706276b1b7a8617575a471a4a784
private theorem box27785_2_gram8_checked : box27785_2_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram8_run (by decide +kernel)

def box27785_2_gram6 : Tree 12 := .split 93 0x32a0a3b8ba74a274a154a05454a3a243a04342b0b490a3b8b276ba747620b7a860b470a4ba74a05454a3b08352736072b49064506150ba40a3b860b480a470a4ba74a05454a3b0835031b4906450a3b8b7a860b480a4ba74a05454a3b083a0436072534150313270ba40a3b8b7a864b775b473b480a470a4ba74a05454a3b59373515341ba40a3b8b7a875a4ba74a05454a3a043ba40a3b8b7a8b490ba40ba74b193b083b043b490b384b084a0549143b043a043904380434031 4 8 (-123651213070318) box27785_2_gram7 box27785_2_gram8
private theorem box27785_2_gram6_checked : box27785_2_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram6_run box27785_2_gram6_left_eq box27785_2_gram6_right_eq box27785_2_gram7_checked box27785_2_gram8_checked

def box27785_2_gram4 : Tree 12 := .split 2 0x85a4a784 3 4 (74128297503493) box27785_2_gram5 box27785_2_gram6
private theorem box27785_2_gram4_checked : box27785_2_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram4_run box27785_2_gram4_left_eq box27785_2_gram4_right_eq box27785_2_gram5_checked box27785_2_gram6_checked

def box27785_2_gram2 : Tree 12 := .split 13 0xb1934287a095b3845043b48184514351954154a3b19391435431 4 8 (-141008948008315) box27785_2_gram3 box27785_2_gram4
private theorem box27785_2_gram2_checked : box27785_2_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram2_run box27785_2_gram2_left_eq box27785_2_gram2_right_eq box27785_2_gram3_checked box27785_2_gram4_checked

private def box27785_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram1_right.bind (run row27785Orientation.signs 21 0xa784b4908430b193b083914380435431403143b9b49075a4a784b083804354314031843043b9b384b483))).map Grid.toRows)
private def box27785_2_gram9_run0 : Option (Grid 12) := box27785_2_gram9_run0Rows.map Grid.ofRows
private theorem box27785_2_gram9_run0_eq : (box27785_2_gram1_right.bind (run row27785Orientation.signs 21 0xa784b4908430b193b083914380435431403143b9b49075a4a784b083804354314031843043b9b384b483)) = box27785_2_gram9_run0 := by decide +kernel

private theorem box27785_2_gram9_run : box27785_2_gram1_right.bind (run row27785Orientation.signs 21 0xa784b4908430b193b083914380435431403143b9b49075a4a784b083804354314031843043b9b384b483) = box27785_2_gram9_run0 :=
  box27785_2_gram9_run0_eq

private def box27785_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram9_run0 0 0 4 8 (-124805801762330) false).map Grid.toRows)
private def box27785_2_gram9_left : Option (Grid 12) := box27785_2_gram9_leftRows.map Grid.ofRows
private theorem box27785_2_gram9_left_eq : splitChild? row27785Orientation.signs box27785_2_gram9_run0 0 0 4 8 (-124805801762330) false = box27785_2_gram9_left := by decide +kernel

private def box27785_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram9_run0 0 0 4 8 (-124805801762330) true).map Grid.toRows)
private def box27785_2_gram9_right : Option (Grid 12) := box27785_2_gram9_rightRows.map Grid.ofRows
private theorem box27785_2_gram9_right_eq : splitChild? row27785Orientation.signs box27785_2_gram9_run0 0 0 4 8 (-124805801762330) true = box27785_2_gram9_right := by decide +kernel

private def box27785_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram9_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_2_gram10_run0 : Option (Grid 12) := box27785_2_gram10_run0Rows.map Grid.ofRows
private theorem box27785_2_gram10_run0_eq : (box27785_2_gram9_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_2_gram10_run0 := by decide +kernel

private theorem box27785_2_gram10_run : box27785_2_gram9_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_2_gram10_run0 :=
  box27785_2_gram10_run0_eq

def box27785_2_gram10 : Tree 12 := .close 1 0x8043
private theorem box27785_2_gram10_checked : box27785_2_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram10_run (by decide +kernel)

private def box27785_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram9_right.bind (run row27785Orientation.signs 30 0x21b6b176617571a475a376b27532b240324021303210a3b8a1b8b7a873a842b761b721b775b673a471a4ba74b541a1b8b7a8ba84a784b184a184ba74))).map Grid.toRows)
private def box27785_2_gram11_run0 : Option (Grid 12) := box27785_2_gram11_run0Rows.map Grid.ofRows
private theorem box27785_2_gram11_run0_eq : (box27785_2_gram9_right.bind (run row27785Orientation.signs 30 0x21b6b176617571a475a376b27532b240324021303210a3b8a1b8b7a873a842b761b721b775b673a471a4ba74b541a1b8b7a8ba84a784b184a184ba74)) = box27785_2_gram11_run0 := by decide +kernel

private theorem box27785_2_gram11_run : box27785_2_gram9_right.bind (run row27785Orientation.signs 30 0x21b6b176617571a475a376b27532b240324021303210a3b8a1b8b7a873a842b761b721b775b673a471a4ba74b541a1b8b7a8ba84a784b184a184ba74) = box27785_2_gram11_run0 :=
  box27785_2_gram11_run0_eq

def box27785_2_gram11 : Tree 12 := .close 30 0x21b6b176617571a475a376b27532b240324021303210a3b8a1b8b7a873a842b761b721b775b673a471a4ba74b541a1b8b7a8ba84a784b184a184ba74
private theorem box27785_2_gram11_checked : box27785_2_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram11_run (by decide +kernel)

def box27785_2_gram9 : Tree 12 := .split 21 0xa784b4908430b193b083914380435431403143b9b49075a4a784b083804354314031843043b9b384b483 4 8 (-124805801762330) box27785_2_gram10 box27785_2_gram11
private theorem box27785_2_gram9_checked : box27785_2_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram9_run box27785_2_gram9_left_eq box27785_2_gram9_right_eq box27785_2_gram10_checked box27785_2_gram11_checked

def box27785_2_gram1 : Tree 12 := .split 3 0xb083b3846481 3 4 (92762087044372) box27785_2_gram2 box27785_2_gram9
theorem box27785_2_gram1_checked : box27785_2_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram1_run box27785_2_gram1_left_eq box27785_2_gram1_right_eq box27785_2_gram2_checked box27785_2_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
