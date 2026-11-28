module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27784_10_start : Option (Grid 12) := box27784_10_startRows.map Grid.ofRows
private theorem box27784_10_start_eq : (some (angleStart row27784Pattern row27784Cuts (207482242207841, 207851678114774))) = box27784_10_start := by decide +kernel

private def box27784_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_start.bind (run row27784Orientation.signs 6 0x76b254a18271b276a184a187))).map Grid.toRows)
private def box27784_10_gram0_run0 : Option (Grid 12) := box27784_10_gram0_run0Rows.map Grid.ofRows
private theorem box27784_10_gram0_run0_eq : (box27784_10_start.bind (run row27784Orientation.signs 6 0x76b254a18271b276a184a187)) = box27784_10_gram0_run0 := by decide +kernel

private theorem box27784_10_gram0_run : box27784_10_start.bind (run row27784Orientation.signs 6 0x76b254a18271b276a184a187) = box27784_10_gram0_run0 :=
  box27784_10_gram0_run0_eq

private def box27784_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram0_run0 0 0 3 4 (109736380052978) false).map Grid.toRows)
private def box27784_10_gram0_left : Option (Grid 12) := box27784_10_gram0_leftRows.map Grid.ofRows
private theorem box27784_10_gram0_left_eq : splitChild? row27784Orientation.signs box27784_10_gram0_run0 0 0 3 4 (109736380052978) false = box27784_10_gram0_left := by decide +kernel

private def box27784_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram0_run0 0 0 3 4 (109736380052978) true).map Grid.toRows)
private def box27784_10_gram0_right : Option (Grid 12) := box27784_10_gram0_rightRows.map Grid.ofRows
private theorem box27784_10_gram0_right_eq : splitChild? row27784Orientation.signs box27784_10_gram0_run0 0 0 3 4 (109736380052978) true = box27784_10_gram0_right := by decide +kernel

private def box27784_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram0_left.bind (run row27784Orientation.signs 6 0xb481b193a051b38491435043))).map Grid.toRows)
private def box27784_10_gram1_run0 : Option (Grid 12) := box27784_10_gram1_run0Rows.map Grid.ofRows
private theorem box27784_10_gram1_run0_eq : (box27784_10_gram0_left.bind (run row27784Orientation.signs 6 0xb481b193a051b38491435043)) = box27784_10_gram1_run0 := by decide +kernel

private theorem box27784_10_gram1_run : box27784_10_gram0_left.bind (run row27784Orientation.signs 6 0xb481b193a051b38491435043) = box27784_10_gram1_run0 :=
  box27784_10_gram1_run0_eq

private def box27784_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram1_run0 0 0 3 4 (79186820328203) false).map Grid.toRows)
private def box27784_10_gram1_left : Option (Grid 12) := box27784_10_gram1_leftRows.map Grid.ofRows
private theorem box27784_10_gram1_left_eq : splitChild? row27784Orientation.signs box27784_10_gram1_run0 0 0 3 4 (79186820328203) false = box27784_10_gram1_left := by decide +kernel

private def box27784_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram1_run0 0 0 3 4 (79186820328203) true).map Grid.toRows)
private def box27784_10_gram1_right : Option (Grid 12) := box27784_10_gram1_rightRows.map Grid.ofRows
private theorem box27784_10_gram1_right_eq : splitChild? row27784Orientation.signs box27784_10_gram1_run0 0 0 3 4 (79186820328203) true = box27784_10_gram1_right := by decide +kernel

private def box27784_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram1_left.bind (run row27784Orientation.signs 12 0x108585a450a4a08454a38093409398438543904380435431))).map Grid.toRows)
private def box27784_10_gram2_run0 : Option (Grid 12) := box27784_10_gram2_run0Rows.map Grid.ofRows
private theorem box27784_10_gram2_run0_eq : (box27784_10_gram1_left.bind (run row27784Orientation.signs 12 0x108585a450a4a08454a38093409398438543904380435431)) = box27784_10_gram2_run0 := by decide +kernel

private theorem box27784_10_gram2_run : box27784_10_gram1_left.bind (run row27784Orientation.signs 12 0x108585a450a4a08454a38093409398438543904380435431) = box27784_10_gram2_run0 :=
  box27784_10_gram2_run0_eq

def box27784_10_gram2 : Tree 12 := .close 12 0x108585a450a4a08454a38093409398438543904380435431
private theorem box27784_10_gram2_checked : box27784_10_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_10_gram2_run (by decide +kernel)

private def box27784_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram1_right.bind (run row27784Orientation.signs 32 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a051534176212180617575a471a480a497847384a18454a390a3b1938193984354718271a0519541762121808270984061a573a471a480a470a4b384a384a184a0849143814380434031))).map Grid.toRows)
private def box27784_10_gram3_run0 : Option (Grid 12) := box27784_10_gram3_run0Rows.map Grid.ofRows
private theorem box27784_10_gram3_run0_eq : (box27784_10_gram1_right.bind (run row27784Orientation.signs 32 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a051534176212180617575a471a480a497847384a18454a390a3b1938193984354718271a0519541762121808270984061a573a471a480a470a4b384a384a184a0849143814380434031)) = box27784_10_gram3_run0 := by decide +kernel

private def box27784_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram3_run0.bind (run row27784Orientation.signs 32 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a0515341762121806175))).map Grid.toRows)
private def box27784_10_gram3_run32 : Option (Grid 12) := box27784_10_gram3_run32Rows.map Grid.ofRows
private theorem box27784_10_gram3_run32_eq : (box27784_10_gram3_run0.bind (run row27784Orientation.signs 32 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a0515341762121806175)) = box27784_10_gram3_run32 := by decide +kernel

private def box27784_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram3_run32.bind (run row27784Orientation.signs 32 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b072))).map Grid.toRows)
private def box27784_10_gram3_run64 : Option (Grid 12) := box27784_10_gram3_run64Rows.map Grid.ofRows
private theorem box27784_10_gram3_run64_eq : (box27784_10_gram3_run32.bind (run row27784Orientation.signs 32 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b072)) = box27784_10_gram3_run64 := by decide +kernel

private def box27784_10_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram3_run64.bind (run row27784Orientation.signs 20 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b09596756175))).map Grid.toRows)
private def box27784_10_gram3_run96 : Option (Grid 12) := box27784_10_gram3_run96Rows.map Grid.ofRows
private theorem box27784_10_gram3_run96_eq : (box27784_10_gram3_run64.bind (run row27784Orientation.signs 20 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b09596756175)) = box27784_10_gram3_run96 := by decide +kernel

private theorem box27784_10_gram3_run : box27784_10_gram1_right.bind (run row27784Orientation.signs 116 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a051534176212180617575a471a480a497847384a18454a390a3b1938193984354718271a0519541762121808270984061a573a471a480a470a4b384a384a184a0849143814380434031) = box27784_10_gram3_run96 :=
  run_from_eq row27784Orientation.signs 32 84 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a051534176212180617575a471a480a497847384a18454a390a3b1938193984354718271a0519541762121808270984061a573a471a480a470a4b384a384a184a0849143814380434031 box27784_10_gram3_run0_eq (run_from_eq row27784Orientation.signs 32 52 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a0515341762121806175 box27784_10_gram3_run32_eq (run_from_eq row27784Orientation.signs 32 20 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b072 box27784_10_gram3_run64_eq (box27784_10_gram3_run96_eq)))

def box27784_10_gram3 : Tree 12 := .close 116 0x65416431543154b0b49063b953b950a996b864b843b895b761b7b57698b597b5b395b0959675617597b486b485a475a4b394b094b784b184b5938193b07254a1b781b48164818671b2617621b49050a991b895b7b576b176617571a4b094a184b593b1938193b07286b1b781b481b371b26186217621b49091b8b1766175b08495a3b083b78176212180a9409840b176617575a480a470a4647154718271a051534176212180617575a471a480a497847384a18454a390a3b1938193984354718271a0519541762121808270984061a573a471a480a470a4b384a384a184a0849143814380434031
private theorem box27784_10_gram3_checked : box27784_10_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_10_gram3_run (by decide +kernel)

def box27784_10_gram1 : Tree 12 := .split 6 0xb481b193a051b38491435043 3 4 (79186820328203) box27784_10_gram2 box27784_10_gram3
private theorem box27784_10_gram1_checked : box27784_10_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_10_gram1_run box27784_10_gram1_left_eq box27784_10_gram1_right_eq box27784_10_gram2_checked box27784_10_gram3_checked

private def box27784_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram0_right.bind (run row27784Orientation.signs 5 0x7384b493b08343b9b384))).map Grid.toRows)
private def box27784_10_gram4_run0 : Option (Grid 12) := box27784_10_gram4_run0Rows.map Grid.ofRows
private theorem box27784_10_gram4_run0_eq : (box27784_10_gram0_right.bind (run row27784Orientation.signs 5 0x7384b493b08343b9b384)) = box27784_10_gram4_run0 := by decide +kernel

private theorem box27784_10_gram4_run : box27784_10_gram0_right.bind (run row27784Orientation.signs 5 0x7384b493b08343b9b384) = box27784_10_gram4_run0 :=
  box27784_10_gram4_run0_eq

private def box27784_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram4_run0 0 0 3 4 (136309004890765) false).map Grid.toRows)
private def box27784_10_gram4_left : Option (Grid 12) := box27784_10_gram4_leftRows.map Grid.ofRows
private theorem box27784_10_gram4_left_eq : splitChild? row27784Orientation.signs box27784_10_gram4_run0 0 0 3 4 (136309004890765) false = box27784_10_gram4_left := by decide +kernel

private def box27784_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram4_run0 0 0 3 4 (136309004890765) true).map Grid.toRows)
private def box27784_10_gram4_right : Option (Grid 12) := box27784_10_gram4_rightRows.map Grid.ofRows
private theorem box27784_10_gram4_right_eq : splitChild? row27784Orientation.signs box27784_10_gram4_run0 0 0 3 4 (136309004890765) true = box27784_10_gram4_right := by decide +kernel

private def box27784_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram4_left.bind (run row27784Orientation.signs 11 0xa3b8b7a8ba84b490b083ba73b04390438043a0414031))).map Grid.toRows)
private def box27784_10_gram5_run0 : Option (Grid 12) := box27784_10_gram5_run0Rows.map Grid.ofRows
private theorem box27784_10_gram5_run0_eq : (box27784_10_gram4_left.bind (run row27784Orientation.signs 11 0xa3b8b7a8ba84b490b083ba73b04390438043a0414031)) = box27784_10_gram5_run0 := by decide +kernel

private theorem box27784_10_gram5_run : box27784_10_gram4_left.bind (run row27784Orientation.signs 11 0xa3b8b7a8ba84b490b083ba73b04390438043a0414031) = box27784_10_gram5_run0 :=
  box27784_10_gram5_run0_eq

private def box27784_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram5_run0 0 0 3 4 (123022692471871) false).map Grid.toRows)
private def box27784_10_gram5_left : Option (Grid 12) := box27784_10_gram5_leftRows.map Grid.ofRows
private theorem box27784_10_gram5_left_eq : splitChild? row27784Orientation.signs box27784_10_gram5_run0 0 0 3 4 (123022692471871) false = box27784_10_gram5_left := by decide +kernel

private def box27784_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_10_gram5_run0 0 0 3 4 (123022692471871) true).map Grid.toRows)
private def box27784_10_gram5_right : Option (Grid 12) := box27784_10_gram5_rightRows.map Grid.ofRows
private theorem box27784_10_gram5_right_eq : splitChild? row27784Orientation.signs box27784_10_gram5_run0 0 0 3 4 (123022692471871) true = box27784_10_gram5_right := by decide +kernel

private def box27784_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram5_left.bind (run row27784Orientation.signs 25 0xa152214052b6b27452a3a273b57142a032a0b49073a471a4a3847384a184b084a084b193b08391438143a043904380434031))).map Grid.toRows)
private def box27784_10_gram6_run0 : Option (Grid 12) := box27784_10_gram6_run0Rows.map Grid.ofRows
private theorem box27784_10_gram6_run0_eq : (box27784_10_gram5_left.bind (run row27784Orientation.signs 25 0xa152214052b6b27452a3a273b57142a032a0b49073a471a4a3847384a184b084a084b193b08391438143a043904380434031)) = box27784_10_gram6_run0 := by decide +kernel

private theorem box27784_10_gram6_run : box27784_10_gram5_left.bind (run row27784Orientation.signs 25 0xa152214052b6b27452a3a273b57142a032a0b49073a471a4a3847384a184b084a084b193b08391438143a043904380434031) = box27784_10_gram6_run0 :=
  box27784_10_gram6_run0_eq

def box27784_10_gram6 : Tree 12 := .close 25 0xa152214052b6b27452a3a273b57142a032a0b49073a471a4a3847384a184b084a084b193b08391438143a043904380434031
private theorem box27784_10_gram6_checked : box27784_10_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_10_gram6_run (by decide +kernel)

private def box27784_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram5_right.bind (run row27784Orientation.signs 29 0xa273a25353a2a3527352537132a0a3b852b6b394ba8475a352a3b273a273b571537132a0b49071a4b3847384b084a084b193a193914380434031))).map Grid.toRows)
private def box27784_10_gram7_run0 : Option (Grid 12) := box27784_10_gram7_run0Rows.map Grid.ofRows
private theorem box27784_10_gram7_run0_eq : (box27784_10_gram5_right.bind (run row27784Orientation.signs 29 0xa273a25353a2a3527352537132a0a3b852b6b394ba8475a352a3b273a273b571537132a0b49071a4b3847384b084a084b193a193914380434031)) = box27784_10_gram7_run0 := by decide +kernel

private theorem box27784_10_gram7_run : box27784_10_gram5_right.bind (run row27784Orientation.signs 29 0xa273a25353a2a3527352537132a0a3b852b6b394ba8475a352a3b273a273b571537132a0b49071a4b3847384b084a084b193a193914380434031) = box27784_10_gram7_run0 :=
  box27784_10_gram7_run0_eq

def box27784_10_gram7 : Tree 12 := .close 29 0xa273a25353a2a3527352537132a0a3b852b6b394ba8475a352a3b273a273b571537132a0b49071a4b3847384b084a084b193a193914380434031
private theorem box27784_10_gram7_checked : box27784_10_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_10_gram7_run (by decide +kernel)

def box27784_10_gram5 : Tree 12 := .split 11 0xa3b8b7a8ba84b490b083ba73b04390438043a0414031 3 4 (123022692471871) box27784_10_gram6 box27784_10_gram7
private theorem box27784_10_gram5_checked : box27784_10_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_10_gram5_run box27784_10_gram5_left_eq box27784_10_gram5_right_eq box27784_10_gram6_checked box27784_10_gram7_checked

private def box27784_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_10_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_10_gram8_run0 : Option (Grid 12) := box27784_10_gram8_run0Rows.map Grid.ofRows
private theorem box27784_10_gram8_run0_eq : (box27784_10_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_10_gram8_run0 := by decide +kernel

private theorem box27784_10_gram8_run : box27784_10_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_10_gram8_run0 :=
  box27784_10_gram8_run0_eq

def box27784_10_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_10_gram8_checked : box27784_10_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_10_gram8_run (by decide +kernel)

def box27784_10_gram4 : Tree 12 := .split 5 0x7384b493b08343b9b384 3 4 (136309004890765) box27784_10_gram5 box27784_10_gram8
private theorem box27784_10_gram4_checked : box27784_10_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_10_gram4_run box27784_10_gram4_left_eq box27784_10_gram4_right_eq box27784_10_gram5_checked box27784_10_gram8_checked

def box27784_10_gram0 : Tree 12 := .split 6 0x76b254a18271b276a184a187 3 4 (109736380052978) box27784_10_gram1 box27784_10_gram4
private theorem box27784_10_gram0_checked : box27784_10_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_10_start = true :=
  Tree.checkToFrom_split_eq box27784_10_gram0_run box27784_10_gram0_left_eq box27784_10_gram0_right_eq box27784_10_gram1_checked box27784_10_gram4_checked

def box27784_10 : CoherenceTree 12 := .box box27784_10_gram0

theorem box27784_10_checked : box27784_10.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27784_10_gram0)
    box27784_10_start_eq box27784_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
