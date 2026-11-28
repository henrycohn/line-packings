module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram267_right.bind (run row27686Orientation.signs 32 0x2130321043a775a321737132a471a371537173212130321075a3a17321737132a371537173212130321075a32173713273212130321021732130321021732130321021732130321021733270a3717031))).map Grid.toRows)
private def box27686_10_gram377_run0 : Option (Grid 12) := box27686_10_gram377_run0Rows.map Grid.ofRows
private theorem box27686_10_gram377_run0_eq : (box27686_10_gram267_right.bind (run row27686Orientation.signs 32 0x2130321043a775a321737132a471a371537173212130321075a3a17321737132a371537173212130321075a32173713273212130321021732130321021732130321021732130321021733270a3717031)) = box27686_10_gram377_run0 := by decide +kernel

private def box27686_10_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram377_run0.bind (run row27686Orientation.signs 8 0x2130321043a775a321737132a471a371))).map Grid.toRows)
private def box27686_10_gram377_run32 : Option (Grid 12) := box27686_10_gram377_run32Rows.map Grid.ofRows
private theorem box27686_10_gram377_run32_eq : (box27686_10_gram377_run0.bind (run row27686Orientation.signs 8 0x2130321043a775a321737132a471a371)) = box27686_10_gram377_run32 := by decide +kernel

private theorem box27686_10_gram377_run : box27686_10_gram267_right.bind (run row27686Orientation.signs 40 0x2130321043a775a321737132a471a371537173212130321075a3a17321737132a371537173212130321075a32173713273212130321021732130321021732130321021732130321021733270a3717031) = box27686_10_gram377_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x2130321043a775a321737132a471a371537173212130321075a3a17321737132a371537173212130321075a32173713273212130321021732130321021732130321021732130321021733270a3717031 box27686_10_gram377_run0_eq (box27686_10_gram377_run32_eq)

private def box27686_10_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram377_run32 0 0 1 10 (144009014857989) false).map Grid.toRows)
private def box27686_10_gram377_left : Option (Grid 12) := box27686_10_gram377_leftRows.map Grid.ofRows
private theorem box27686_10_gram377_left_eq : splitChild? row27686Orientation.signs box27686_10_gram377_run32 0 0 1 10 (144009014857989) false = box27686_10_gram377_left := by decide +kernel

private def box27686_10_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram377_run32 0 0 1 10 (144009014857989) true).map Grid.toRows)
private def box27686_10_gram377_right : Option (Grid 12) := box27686_10_gram377_rightRows.map Grid.ofRows
private theorem box27686_10_gram377_right_eq : splitChild? row27686Orientation.signs box27686_10_gram377_run32 0 0 1 10 (144009014857989) true = box27686_10_gram377_right := by decide +kernel

private def box27686_10_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram377_left.bind (run row27686Orientation.signs 15 0x4372615242313210a97452732173437253714231437275a1973142317321))).map Grid.toRows)
private def box27686_10_gram378_run0 : Option (Grid 12) := box27686_10_gram378_run0Rows.map Grid.ofRows
private theorem box27686_10_gram378_run0_eq : (box27686_10_gram377_left.bind (run row27686Orientation.signs 15 0x4372615242313210a97452732173437253714231437275a1973142317321)) = box27686_10_gram378_run0 := by decide +kernel

private theorem box27686_10_gram378_run : box27686_10_gram377_left.bind (run row27686Orientation.signs 15 0x4372615242313210a97452732173437253714231437275a1973142317321) = box27686_10_gram378_run0 :=
  box27686_10_gram378_run0_eq

private def box27686_10_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram378_run0 0 0 3 7 (-5842626584061) false).map Grid.toRows)
private def box27686_10_gram378_left : Option (Grid 12) := box27686_10_gram378_leftRows.map Grid.ofRows
private theorem box27686_10_gram378_left_eq : splitChild? row27686Orientation.signs box27686_10_gram378_run0 0 0 3 7 (-5842626584061) false = box27686_10_gram378_left := by decide +kernel

private def box27686_10_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram378_run0 0 0 3 7 (-5842626584061) true).map Grid.toRows)
private def box27686_10_gram378_right : Option (Grid 12) := box27686_10_gram378_rightRows.map Grid.ofRows
private theorem box27686_10_gram378_right_eq : splitChild? row27686Orientation.signs box27686_10_gram378_run0 0 0 3 7 (-5842626584061) true = box27686_10_gram378_right := by decide +kernel

private def box27686_10_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram378_left.bind (run row27686Orientation.signs 32 0x6054649363726072769196716471547197619731762173215021645091402130961032106375617575a321735073914364726372607271325471a37153714371427140317621732160212130321061a55273217376537132703275a14371a621732163212130321075a3a27321737132a371))).map Grid.toRows)
private def box27686_10_gram379_run0 : Option (Grid 12) := box27686_10_gram379_run0Rows.map Grid.ofRows
private theorem box27686_10_gram379_run0_eq : (box27686_10_gram378_left.bind (run row27686Orientation.signs 32 0x6054649363726072769196716471547197619731762173215021645091402130961032106375617575a321735073914364726372607271325471a37153714371427140317621732160212130321061a55273217376537132703275a14371a621732163212130321075a3a27321737132a371)) = box27686_10_gram379_run0 := by decide +kernel

private def box27686_10_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram379_run0.bind (run row27686Orientation.signs 25 0x6054649363726072769196716471547197619731762173215021645091402130961032106375617575a32173507391436472))).map Grid.toRows)
private def box27686_10_gram379_run32 : Option (Grid 12) := box27686_10_gram379_run32Rows.map Grid.ofRows
private theorem box27686_10_gram379_run32_eq : (box27686_10_gram379_run0.bind (run row27686Orientation.signs 25 0x6054649363726072769196716471547197619731762173215021645091402130961032106375617575a32173507391436472)) = box27686_10_gram379_run32 := by decide +kernel

private theorem box27686_10_gram379_run : box27686_10_gram378_left.bind (run row27686Orientation.signs 57 0x6054649363726072769196716471547197619731762173215021645091402130961032106375617575a321735073914364726372607271325471a37153714371427140317621732160212130321061a55273217376537132703275a14371a621732163212130321075a3a27321737132a371) = box27686_10_gram379_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x6054649363726072769196716471547197619731762173215021645091402130961032106375617575a321735073914364726372607271325471a37153714371427140317621732160212130321061a55273217376537132703275a14371a621732163212130321075a3a27321737132a371 box27686_10_gram379_run0_eq (box27686_10_gram379_run32_eq)

def box27686_10_gram379 : Tree 12 := .close 57 0x6054649363726072769196716471547197619731762173215021645091402130961032106375617575a321735073914364726372607271325471a37153714371427140317621732160212130321061a55273217376537132703275a14371a621732163212130321075a3a27321737132a371
private theorem box27686_10_gram379_checked : box27686_10_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram379_run (by decide +kernel)

private def box27686_10_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram378_right.bind (run row27686Orientation.signs 25 0x61a5a27363727132a371a6212130321061a587a321737132a62121303210a273217321303210217321303210213032102173))).map Grid.toRows)
private def box27686_10_gram380_run0 : Option (Grid 12) := box27686_10_gram380_run0Rows.map Grid.ofRows
private theorem box27686_10_gram380_run0_eq : (box27686_10_gram378_right.bind (run row27686Orientation.signs 25 0x61a5a27363727132a371a6212130321061a587a321737132a62121303210a273217321303210217321303210213032102173)) = box27686_10_gram380_run0 := by decide +kernel

private theorem box27686_10_gram380_run : box27686_10_gram378_right.bind (run row27686Orientation.signs 25 0x61a5a27363727132a371a6212130321061a587a321737132a62121303210a273217321303210217321303210213032102173) = box27686_10_gram380_run0 :=
  box27686_10_gram380_run0_eq

private def box27686_10_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram380_run0 0 0 1 10 (128205341145076) false).map Grid.toRows)
private def box27686_10_gram380_left : Option (Grid 12) := box27686_10_gram380_leftRows.map Grid.ofRows
private theorem box27686_10_gram380_left_eq : splitChild? row27686Orientation.signs box27686_10_gram380_run0 0 0 1 10 (128205341145076) false = box27686_10_gram380_left := by decide +kernel

private def box27686_10_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram380_run0 0 0 1 10 (128205341145076) true).map Grid.toRows)
private def box27686_10_gram380_right : Option (Grid 12) := box27686_10_gram380_rightRows.map Grid.ofRows
private theorem box27686_10_gram380_right_eq : splitChild? row27686Orientation.signs box27686_10_gram380_run0 0 0 1 10 (128205341145076) true = box27686_10_gram380_right := by decide +kernel

private def box27686_10_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram380_left.bind (run row27686Orientation.signs 5 0xa621602161a575a1a621))).map Grid.toRows)
private def box27686_10_gram381_run0 : Option (Grid 12) := box27686_10_gram381_run0Rows.map Grid.ofRows
private theorem box27686_10_gram381_run0_eq : (box27686_10_gram380_left.bind (run row27686Orientation.signs 5 0xa621602161a575a1a621)) = box27686_10_gram381_run0 := by decide +kernel

private theorem box27686_10_gram381_run : box27686_10_gram380_left.bind (run row27686Orientation.signs 5 0xa621602161a575a1a621) = box27686_10_gram381_run0 :=
  box27686_10_gram381_run0_eq

private def box27686_10_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram381_run0 0 0 1 7 (-53163220384789) false).map Grid.toRows)
private def box27686_10_gram381_left : Option (Grid 12) := box27686_10_gram381_leftRows.map Grid.ofRows
private theorem box27686_10_gram381_left_eq : splitChild? row27686Orientation.signs box27686_10_gram381_run0 0 0 1 7 (-53163220384789) false = box27686_10_gram381_left := by decide +kernel

private def box27686_10_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram381_run0 0 0 1 7 (-53163220384789) true).map Grid.toRows)
private def box27686_10_gram381_right : Option (Grid 12) := box27686_10_gram381_rightRows.map Grid.ofRows
private theorem box27686_10_gram381_right_eq : splitChild? row27686Orientation.signs box27686_10_gram381_run0 0 0 1 7 (-53163220384789) true = box27686_10_gram381_right := by decide +kernel

private def box27686_10_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram381_left.bind (run row27686Orientation.signs 32 0xa965957497a396a395a3a693a983a653a38282616321a940984086b963b996b8b39898b661a584938273807398539543867154715371a05150314031a6215021961084a7957487a375a38573a27352739143607287a175a1a4715471a371537143717621))).map Grid.toRows)
private def box27686_10_gram382_run0 : Option (Grid 12) := box27686_10_gram382_run0Rows.map Grid.ofRows
private theorem box27686_10_gram382_run0_eq : (box27686_10_gram381_left.bind (run row27686Orientation.signs 32 0xa965957497a396a395a3a693a983a653a38282616321a940984086b963b996b8b39898b661a584938273807398539543867154715371a05150314031a6215021961084a7957487a375a38573a27352739143607287a175a1a4715471a371537143717621)) = box27686_10_gram382_run0 := by decide +kernel

private def box27686_10_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram382_run0.bind (run row27686Orientation.signs 18 0xa965957497a396a395a3a693a983a653a38282616321a940984086b963b996b8b39898b6))).map Grid.toRows)
private def box27686_10_gram382_run32 : Option (Grid 12) := box27686_10_gram382_run32Rows.map Grid.ofRows
private theorem box27686_10_gram382_run32_eq : (box27686_10_gram382_run0.bind (run row27686Orientation.signs 18 0xa965957497a396a395a3a693a983a653a38282616321a940984086b963b996b8b39898b6)) = box27686_10_gram382_run32 := by decide +kernel

private theorem box27686_10_gram382_run : box27686_10_gram381_left.bind (run row27686Orientation.signs 50 0xa965957497a396a395a3a693a983a653a38282616321a940984086b963b996b8b39898b661a584938273807398539543867154715371a05150314031a6215021961084a7957487a375a38573a27352739143607287a175a1a4715471a371537143717621) = box27686_10_gram382_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa965957497a396a395a3a693a983a653a38282616321a940984086b963b996b8b39898b661a584938273807398539543867154715371a05150314031a6215021961084a7957487a375a38573a27352739143607287a175a1a4715471a371537143717621 box27686_10_gram382_run0_eq (box27686_10_gram382_run32_eq)

def box27686_10_gram382 : Tree 12 := .close 50 0xa965957497a396a395a3a693a983a653a38282616321a940984086b963b996b8b39898b661a584938273807398539543867154715371a05150314031a6215021961084a7957487a375a38573a27352739143607287a175a1a4715471a371537143717621
private theorem box27686_10_gram382_checked : box27686_10_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram381_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram382_run (by decide +kernel)

private def box27686_10_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram381_right.bind (run row27686Orientation.signs 30 0x326563946493527363726471537143717621732163212130961032106475617575a3217391436072713275a164a154a1a4716471a371437176217321))).map Grid.toRows)
private def box27686_10_gram383_run0 : Option (Grid 12) := box27686_10_gram383_run0Rows.map Grid.ofRows
private theorem box27686_10_gram383_run0_eq : (box27686_10_gram381_right.bind (run row27686Orientation.signs 30 0x326563946493527363726471537143717621732163212130961032106475617575a3217391436072713275a164a154a1a4716471a371437176217321)) = box27686_10_gram383_run0 := by decide +kernel

private theorem box27686_10_gram383_run : box27686_10_gram381_right.bind (run row27686Orientation.signs 30 0x326563946493527363726471537143717621732163212130961032106475617575a3217391436072713275a164a154a1a4716471a371437176217321) = box27686_10_gram383_run0 :=
  box27686_10_gram383_run0_eq

def box27686_10_gram383 : Tree 12 := .close 30 0x326563946493527363726471537143717621732163212130961032106475617575a3217391436072713275a164a154a1a4716471a371437176217321
private theorem box27686_10_gram383_checked : box27686_10_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram381_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram383_run (by decide +kernel)

def box27686_10_gram381 : Tree 12 := .split 5 0xa621602161a575a1a621 1 7 (-53163220384789) box27686_10_gram382 box27686_10_gram383
private theorem box27686_10_gram381_checked : box27686_10_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram380_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram381_run box27686_10_gram381_left_eq box27686_10_gram381_right_eq box27686_10_gram382_checked box27686_10_gram383_checked

private def box27686_10_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram380_right.bind (run row27686Orientation.signs 19 0x8621763264a182616451a62186216321602161a58273a62187a3a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram384_run0 : Option (Grid 12) := box27686_10_gram384_run0Rows.map Grid.ofRows
private theorem box27686_10_gram384_run0_eq : (box27686_10_gram380_right.bind (run row27686Orientation.signs 19 0x8621763264a182616451a62186216321602161a58273a62187a3a27387a175a154a1a471a371)) = box27686_10_gram384_run0 := by decide +kernel

private theorem box27686_10_gram384_run : box27686_10_gram380_right.bind (run row27686Orientation.signs 19 0x8621763264a182616451a62186216321602161a58273a62187a3a27387a175a154a1a471a371) = box27686_10_gram384_run0 :=
  box27686_10_gram384_run0_eq

private def box27686_10_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram384_run0 0 0 1 7 (-53163220384789) false).map Grid.toRows)
private def box27686_10_gram384_left : Option (Grid 12) := box27686_10_gram384_leftRows.map Grid.ofRows
private theorem box27686_10_gram384_left_eq : splitChild? row27686Orientation.signs box27686_10_gram384_run0 0 0 1 7 (-53163220384789) false = box27686_10_gram384_left := by decide +kernel

private def box27686_10_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram384_run0 0 0 1 7 (-53163220384789) true).map Grid.toRows)
private def box27686_10_gram384_right : Option (Grid 12) := box27686_10_gram384_rightRows.map Grid.ofRows
private theorem box27686_10_gram384_right_eq : splitChild? row27686Orientation.signs box27686_10_gram384_run0 0 0 1 7 (-53163220384789) true = box27686_10_gram384_right := by decide +kernel

private def box27686_10_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram384_left.bind (run row27686Orientation.signs 32 0x764176316490961063b9b39898b661a5609490a3a693a983a38264718261862163216021a94086b963b9b39898b661a58273985395435471a05150314031a62150219610957487a38573a27352739143607275a1a471a371537143717621))).map Grid.toRows)
private def box27686_10_gram385_run0 : Option (Grid 12) := box27686_10_gram385_run0Rows.map Grid.ofRows
private theorem box27686_10_gram385_run0_eq : (box27686_10_gram384_left.bind (run row27686Orientation.signs 32 0x764176316490961063b9b39898b661a5609490a3a693a983a38264718261862163216021a94086b963b9b39898b661a58273985395435471a05150314031a62150219610957487a38573a27352739143607275a1a471a371537143717621)) = box27686_10_gram385_run0 := by decide +kernel

private def box27686_10_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram385_run0.bind (run row27686Orientation.signs 15 0x764176316490961063b9b39898b661a5609490a3a693a983a38264718261))).map Grid.toRows)
private def box27686_10_gram385_run32 : Option (Grid 12) := box27686_10_gram385_run32Rows.map Grid.ofRows
private theorem box27686_10_gram385_run32_eq : (box27686_10_gram385_run0.bind (run row27686Orientation.signs 15 0x764176316490961063b9b39898b661a5609490a3a693a983a38264718261)) = box27686_10_gram385_run32 := by decide +kernel

private theorem box27686_10_gram385_run : box27686_10_gram384_left.bind (run row27686Orientation.signs 47 0x764176316490961063b9b39898b661a5609490a3a693a983a38264718261862163216021a94086b963b9b39898b661a58273985395435471a05150314031a62150219610957487a38573a27352739143607275a1a471a371537143717621) = box27686_10_gram385_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x764176316490961063b9b39898b661a5609490a3a693a983a38264718261862163216021a94086b963b9b39898b661a58273985395435471a05150314031a62150219610957487a38573a27352739143607275a1a471a371537143717621 box27686_10_gram385_run0_eq (box27686_10_gram385_run32_eq)

def box27686_10_gram385 : Tree 12 := .close 47 0x764176316490961063b9b39898b661a5609490a3a693a983a38264718261862163216021a94086b963b9b39898b661a58273985395435471a05150314031a62150219610957487a38573a27352739143607275a1a471a371537143717621
private theorem box27686_10_gram385_checked : box27686_10_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram385_run (by decide +kernel)

private def box27686_10_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram384_right.bind (run row27686Orientation.signs 18 0x6394649363726471961064756375617575a3914360727632a37163715371437176217321))).map Grid.toRows)
private def box27686_10_gram386_run0 : Option (Grid 12) := box27686_10_gram386_run0Rows.map Grid.ofRows
private theorem box27686_10_gram386_run0_eq : (box27686_10_gram384_right.bind (run row27686Orientation.signs 18 0x6394649363726471961064756375617575a3914360727632a37163715371437176217321)) = box27686_10_gram386_run0 := by decide +kernel

private theorem box27686_10_gram386_run : box27686_10_gram384_right.bind (run row27686Orientation.signs 18 0x6394649363726471961064756375617575a3914360727632a37163715371437176217321) = box27686_10_gram386_run0 :=
  box27686_10_gram386_run0_eq

def box27686_10_gram386 : Tree 12 := .close 18 0x6394649363726471961064756375617575a3914360727632a37163715371437176217321
private theorem box27686_10_gram386_checked : box27686_10_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram384_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram386_run (by decide +kernel)

def box27686_10_gram384 : Tree 12 := .split 19 0x8621763264a182616451a62186216321602161a58273a62187a3a27387a175a154a1a471a371 1 7 (-53163220384789) box27686_10_gram385 box27686_10_gram386
private theorem box27686_10_gram384_checked : box27686_10_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram380_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram384_run box27686_10_gram384_left_eq box27686_10_gram384_right_eq box27686_10_gram385_checked box27686_10_gram386_checked

def box27686_10_gram380 : Tree 12 := .split 25 0x61a5a27363727132a371a6212130321061a587a321737132a62121303210a273217321303210217321303210213032102173 1 10 (128205341145076) box27686_10_gram381 box27686_10_gram384
private theorem box27686_10_gram380_checked : box27686_10_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram378_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram380_run box27686_10_gram380_left_eq box27686_10_gram380_right_eq box27686_10_gram381_checked box27686_10_gram384_checked

def box27686_10_gram378 : Tree 12 := .split 15 0x4372615242313210a97452732173437253714231437275a1973142317321 3 7 (-5842626584061) box27686_10_gram379 box27686_10_gram380
private theorem box27686_10_gram378_checked : box27686_10_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram377_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram378_run box27686_10_gram378_left_eq box27686_10_gram378_right_eq box27686_10_gram379_checked box27686_10_gram380_checked

private def box27686_10_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram377_right.bind (run row27686Orientation.signs 32 0x7132a47176217321213032102173732121303210217373212130321021732130321061a5217376a2a62173212130321061a52173a65363527321213032104375a974957475a352a3a2735273a17321736372713254a15471a37153719731732121303210))).map Grid.toRows)
private def box27686_10_gram387_run0 : Option (Grid 12) := box27686_10_gram387_run0Rows.map Grid.ofRows
private theorem box27686_10_gram387_run0_eq : (box27686_10_gram377_right.bind (run row27686Orientation.signs 32 0x7132a47176217321213032102173732121303210217373212130321021732130321061a5217376a2a62173212130321061a52173a65363527321213032104375a974957475a352a3a2735273a17321736372713254a15471a37153719731732121303210)) = box27686_10_gram387_run0 := by decide +kernel

private def box27686_10_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram387_run0.bind (run row27686Orientation.signs 18 0x7132a47176217321213032102173732121303210217373212130321021732130321061a5))).map Grid.toRows)
private def box27686_10_gram387_run32 : Option (Grid 12) := box27686_10_gram387_run32Rows.map Grid.ofRows
private theorem box27686_10_gram387_run32_eq : (box27686_10_gram387_run0.bind (run row27686Orientation.signs 18 0x7132a47176217321213032102173732121303210217373212130321021732130321061a5)) = box27686_10_gram387_run32 := by decide +kernel

private theorem box27686_10_gram387_run : box27686_10_gram377_right.bind (run row27686Orientation.signs 50 0x7132a47176217321213032102173732121303210217373212130321021732130321061a5217376a2a62173212130321061a52173a65363527321213032104375a974957475a352a3a2735273a17321736372713254a15471a37153719731732121303210) = box27686_10_gram387_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x7132a47176217321213032102173732121303210217373212130321021732130321061a5217376a2a62173212130321061a52173a65363527321213032104375a974957475a352a3a2735273a17321736372713254a15471a37153719731732121303210 box27686_10_gram387_run0_eq (box27686_10_gram387_run32_eq)

private def box27686_10_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram387_run32 0 0 3 7 (-5842626584061) false).map Grid.toRows)
private def box27686_10_gram387_left : Option (Grid 12) := box27686_10_gram387_leftRows.map Grid.ofRows
private theorem box27686_10_gram387_left_eq : splitChild? row27686Orientation.signs box27686_10_gram387_run32 0 0 3 7 (-5842626584061) false = box27686_10_gram387_left := by decide +kernel

private def box27686_10_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram387_run32 0 0 3 7 (-5842626584061) true).map Grid.toRows)
private def box27686_10_gram387_right : Option (Grid 12) := box27686_10_gram387_rightRows.map Grid.ofRows
private theorem box27686_10_gram387_right_eq : splitChild? row27686Orientation.signs box27686_10_gram387_run32 0 0 3 7 (-5842626584061) true = box27686_10_gram387_right := by decide +kernel

private def box27686_10_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram387_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a3a9539853a65395436372867185715471a371537143717621a940213096103210a6756375617587a375a32173a07391436072763271327032a371637153714371))).map Grid.toRows)
private def box27686_10_gram388_run0 : Option (Grid 12) := box27686_10_gram388_run0Rows.map Grid.ofRows
private theorem box27686_10_gram388_run0_eq : (box27686_10_gram387_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a3a9539853a65395436372867185715471a371537143717621a940213096103210a6756375617587a375a32173a07391436072763271327032a371637153714371)) = box27686_10_gram388_run0 := by decide +kernel

private def box27686_10_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram388_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b6637596a3))).map Grid.toRows)
private def box27686_10_gram388_run32 : Option (Grid 12) := box27686_10_gram388_run32Rows.map Grid.ofRows
private theorem box27686_10_gram388_run32_eq : (box27686_10_gram388_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b6637596a3)) = box27686_10_gram388_run32 := by decide +kernel

private theorem box27686_10_gram388_run : box27686_10_gram387_left.bind (run row27686Orientation.signs 38 0x63b996b8b39898b6637596a3a9539853a65395436372867185715471a371537143717621a940213096103210a6756375617587a375a32173a07391436072763271327032a371637153714371) = box27686_10_gram388_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b6637596a3a9539853a65395436372867185715471a371537143717621a940213096103210a6756375617587a375a32173a07391436072763271327032a371637153714371 box27686_10_gram388_run0_eq (box27686_10_gram388_run32_eq)

def box27686_10_gram388 : Tree 12 := .close 38 0x63b996b8b39898b6637596a3a9539853a65395436372867185715471a371537143717621a940213096103210a6756375617587a375a32173a07391436072763271327032a371637153714371
private theorem box27686_10_gram388_checked : box27686_10_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram388_run (by decide +kernel)

private def box27686_10_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram387_right.bind (run row27686Orientation.signs 32 0x61a587a35273a07391435471a3714371a051703150314031a6216021502161a5637575a3a27352736372a1327132a3715371a62176212130321075a3a27321737132213032102130321043a7217332102173))).map Grid.toRows)
private def box27686_10_gram389_run0 : Option (Grid 12) := box27686_10_gram389_run0Rows.map Grid.ofRows
private theorem box27686_10_gram389_run0_eq : (box27686_10_gram387_right.bind (run row27686Orientation.signs 32 0x61a587a35273a07391435471a3714371a051703150314031a6216021502161a5637575a3a27352736372a1327132a3715371a62176212130321075a3a27321737132213032102130321043a7217332102173)) = box27686_10_gram389_run0 := by decide +kernel

private def box27686_10_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram389_run0.bind (run row27686Orientation.signs 9 0x61a587a35273a07391435471a3714371a051))).map Grid.toRows)
private def box27686_10_gram389_run32 : Option (Grid 12) := box27686_10_gram389_run32Rows.map Grid.ofRows
private theorem box27686_10_gram389_run32_eq : (box27686_10_gram389_run0.bind (run row27686Orientation.signs 9 0x61a587a35273a07391435471a3714371a051)) = box27686_10_gram389_run32 := by decide +kernel

private theorem box27686_10_gram389_run : box27686_10_gram387_right.bind (run row27686Orientation.signs 41 0x61a587a35273a07391435471a3714371a051703150314031a6216021502161a5637575a3a27352736372a1327132a3715371a62176212130321075a3a27321737132213032102130321043a7217332102173) = box27686_10_gram389_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a587a35273a07391435471a3714371a051703150314031a6216021502161a5637575a3a27352736372a1327132a3715371a62176212130321075a3a27321737132213032102130321043a7217332102173 box27686_10_gram389_run0_eq (box27686_10_gram389_run32_eq)

private def box27686_10_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram389_run32 0 0 1 10 (157073900609789) false).map Grid.toRows)
private def box27686_10_gram389_left : Option (Grid 12) := box27686_10_gram389_leftRows.map Grid.ofRows
private theorem box27686_10_gram389_left_eq : splitChild? row27686Orientation.signs box27686_10_gram389_run32 0 0 1 10 (157073900609789) false = box27686_10_gram389_left := by decide +kernel

private def box27686_10_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram389_run32 0 0 1 10 (157073900609789) true).map Grid.toRows)
private def box27686_10_gram389_right : Option (Grid 12) := box27686_10_gram389_rightRows.map Grid.ofRows
private theorem box27686_10_gram389_right_eq : splitChild? row27686Orientation.signs box27686_10_gram389_run32 0 0 1 10 (157073900609789) true = box27686_10_gram389_right := by decide +kernel

private def box27686_10_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram389_left.bind (run row27686Orientation.signs 32 0x21b6b265b574b764b493b193b283b781b571b371b176b193b781b39898b6b1939640b39898b6b794985364719731916095409610647591436072b16276326451403186216321602143a761a5b7838573827387a182a1a471a6215021))).map Grid.toRows)
private def box27686_10_gram390_run0 : Option (Grid 12) := box27686_10_gram390_run0Rows.map Grid.ofRows
private theorem box27686_10_gram390_run0_eq : (box27686_10_gram389_left.bind (run row27686Orientation.signs 32 0x21b6b265b574b764b493b193b283b781b571b371b176b193b781b39898b6b1939640b39898b6b794985364719731916095409610647591436072b16276326451403186216321602143a761a5b7838573827387a182a1a471a6215021)) = box27686_10_gram390_run0 := by decide +kernel

private def box27686_10_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram390_run0.bind (run row27686Orientation.signs 14 0x21b6b265b574b764b493b193b283b781b571b371b176b193b781b398))).map Grid.toRows)
private def box27686_10_gram390_run32 : Option (Grid 12) := box27686_10_gram390_run32Rows.map Grid.ofRows
private theorem box27686_10_gram390_run32_eq : (box27686_10_gram390_run0.bind (run row27686Orientation.signs 14 0x21b6b265b574b764b493b193b283b781b571b371b176b193b781b398)) = box27686_10_gram390_run32 := by decide +kernel

private theorem box27686_10_gram390_run : box27686_10_gram389_left.bind (run row27686Orientation.signs 46 0x21b6b265b574b764b493b193b283b781b571b371b176b193b781b39898b6b1939640b39898b6b794985364719731916095409610647591436072b16276326451403186216321602143a761a5b7838573827387a182a1a471a6215021) = box27686_10_gram390_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x21b6b265b574b764b493b193b283b781b571b371b176b193b781b39898b6b1939640b39898b6b794985364719731916095409610647591436072b16276326451403186216321602143a761a5b7838573827387a182a1a471a6215021 box27686_10_gram390_run0_eq (box27686_10_gram390_run32_eq)

def box27686_10_gram390 : Tree 12 := .close 46 0x21b6b265b574b764b493b193b283b781b571b371b176b193b781b39898b6b1939640b39898b6b794985364719731916095409610647591436072b16276326451403186216321602143a761a5b7838573827387a182a1a471a6215021
private theorem box27686_10_gram390_checked : box27686_10_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram389_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram390_run (by decide +kernel)

private def box27686_10_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram389_right.bind (run row27686Orientation.signs 19 0x5362537163b9b375b79497a396a375a352a371a3b783a273527387a173a1a371a621a9409610))).map Grid.toRows)
private def box27686_10_gram391_run0 : Option (Grid 12) := box27686_10_gram391_run0Rows.map Grid.ofRows
private theorem box27686_10_gram391_run0_eq : (box27686_10_gram389_right.bind (run row27686Orientation.signs 19 0x5362537163b9b375b79497a396a375a352a371a3b783a273527387a173a1a371a621a9409610)) = box27686_10_gram391_run0 := by decide +kernel

private theorem box27686_10_gram391_run : box27686_10_gram389_right.bind (run row27686Orientation.signs 19 0x5362537163b9b375b79497a396a375a352a371a3b783a273527387a173a1a371a621a9409610) = box27686_10_gram391_run0 :=
  box27686_10_gram391_run0_eq

def box27686_10_gram391 : Tree 12 := .close 19 0x5362537163b9b375b79497a396a375a352a371a3b783a273527387a173a1a371a621a9409610
private theorem box27686_10_gram391_checked : box27686_10_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram389_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram391_run (by decide +kernel)

def box27686_10_gram389 : Tree 12 := .split 41 0x61a587a35273a07391435471a3714371a051703150314031a6216021502161a5637575a3a27352736372a1327132a3715371a62176212130321075a3a27321737132213032102130321043a7217332102173 1 10 (157073900609789) box27686_10_gram390 box27686_10_gram391
private theorem box27686_10_gram389_checked : box27686_10_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram387_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram389_run box27686_10_gram389_left_eq box27686_10_gram389_right_eq box27686_10_gram390_checked box27686_10_gram391_checked

def box27686_10_gram387 : Tree 12 := .split 50 0x7132a47176217321213032102173732121303210217373212130321021732130321061a5217376a2a62173212130321061a52173a65363527321213032104375a974957475a352a3a2735273a17321736372713254a15471a37153719731732121303210 3 7 (-5842626584061) box27686_10_gram388 box27686_10_gram389
private theorem box27686_10_gram387_checked : box27686_10_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram377_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram387_run box27686_10_gram387_left_eq box27686_10_gram387_right_eq box27686_10_gram388_checked box27686_10_gram389_checked

def box27686_10_gram377 : Tree 12 := .split 40 0x2130321043a775a321737132a471a371537173212130321075a3a17321737132a371537173212130321075a32173713273212130321021732130321021732130321021732130321021733270a3717031 1 10 (144009014857989) box27686_10_gram378 box27686_10_gram387
theorem box27686_10_gram377_checked : box27686_10_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram267_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram377_run box27686_10_gram377_left_eq box27686_10_gram377_right_eq box27686_10_gram378_checked box27686_10_gram387_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
