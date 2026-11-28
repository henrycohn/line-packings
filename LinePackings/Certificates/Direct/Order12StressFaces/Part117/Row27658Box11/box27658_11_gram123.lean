module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram122_left.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_11_gram123_run0 : Option (Grid 12) := box27658_11_gram123_run0Rows.map Grid.ofRows
private theorem box27658_11_gram123_run0_eq : (box27658_11_gram122_left.bind (run row27658Orientation.signs 1 0x5471)) = box27658_11_gram123_run0 := by decide +kernel

private theorem box27658_11_gram123_run : box27658_11_gram122_left.bind (run row27658Orientation.signs 1 0x5471) = box27658_11_gram123_run0 :=
  box27658_11_gram123_run0_eq

private def box27658_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram123_run0 0 0 0 7 (102608086506629) false).map Grid.toRows)
private def box27658_11_gram123_left : Option (Grid 12) := box27658_11_gram123_leftRows.map Grid.ofRows
private theorem box27658_11_gram123_left_eq : splitChild? row27658Orientation.signs box27658_11_gram123_run0 0 0 0 7 (102608086506629) false = box27658_11_gram123_left := by decide +kernel

private def box27658_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram123_run0 0 0 0 7 (102608086506629) true).map Grid.toRows)
private def box27658_11_gram123_right : Option (Grid 12) := box27658_11_gram123_rightRows.map Grid.ofRows
private theorem box27658_11_gram123_right_eq : splitChild? row27658Orientation.signs box27658_11_gram123_run0 0 0 0 7 (102608086506629) true = box27658_11_gram123_right := by decide +kernel

private def box27658_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram123_left.bind (run row27658Orientation.signs 7 0x9140213042534371407132707310))).map Grid.toRows)
private def box27658_11_gram124_run0 : Option (Grid 12) := box27658_11_gram124_run0Rows.map Grid.ofRows
private theorem box27658_11_gram124_run0_eq : (box27658_11_gram123_left.bind (run row27658Orientation.signs 7 0x9140213042534371407132707310)) = box27658_11_gram124_run0 := by decide +kernel

private theorem box27658_11_gram124_run : box27658_11_gram123_left.bind (run row27658Orientation.signs 7 0x9140213042534371407132707310) = box27658_11_gram124_run0 :=
  box27658_11_gram124_run0_eq

private def box27658_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram124_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27658_11_gram124_left : Option (Grid 12) := box27658_11_gram124_leftRows.map Grid.ofRows
private theorem box27658_11_gram124_left_eq : splitChild? row27658Orientation.signs box27658_11_gram124_run0 0 0 1 7 (-87066100680975) false = box27658_11_gram124_left := by decide +kernel

private def box27658_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram124_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27658_11_gram124_right : Option (Grid 12) := box27658_11_gram124_rightRows.map Grid.ofRows
private theorem box27658_11_gram124_right_eq : splitChild? row27658Orientation.signs box27658_11_gram124_run0 0 0 1 7 (-87066100680975) true = box27658_11_gram124_right := by decide +kernel

private def box27658_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram124_left.bind (run row27658Orientation.signs 25 0xb3849053b281534143509540b193b2839053507153419540b384507484715471437182715271807150714071437021707310))).map Grid.toRows)
private def box27658_11_gram125_run0 : Option (Grid 12) := box27658_11_gram125_run0Rows.map Grid.ofRows
private theorem box27658_11_gram125_run0_eq : (box27658_11_gram124_left.bind (run row27658Orientation.signs 25 0xb3849053b281534143509540b193b2839053507153419540b384507484715471437182715271807150714071437021707310)) = box27658_11_gram125_run0 := by decide +kernel

private theorem box27658_11_gram125_run : box27658_11_gram124_left.bind (run row27658Orientation.signs 25 0xb3849053b281534143509540b193b2839053507153419540b384507484715471437182715271807150714071437021707310) = box27658_11_gram125_run0 :=
  box27658_11_gram125_run0_eq

private def box27658_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram125_run0 0 0 0 7 (97100078213662) false).map Grid.toRows)
private def box27658_11_gram125_left : Option (Grid 12) := box27658_11_gram125_leftRows.map Grid.ofRows
private theorem box27658_11_gram125_left_eq : splitChild? row27658Orientation.signs box27658_11_gram125_run0 0 0 0 7 (97100078213662) false = box27658_11_gram125_left := by decide +kernel

private def box27658_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram125_run0 0 0 0 7 (97100078213662) true).map Grid.toRows)
private def box27658_11_gram125_right : Option (Grid 12) := box27658_11_gram125_rightRows.map Grid.ofRows
private theorem box27658_11_gram125_right_eq : splitChild? row27658Orientation.signs box27658_11_gram125_run0 0 0 0 7 (97100078213662) true = box27658_11_gram125_right := by decide +kernel

private def box27658_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram125_left.bind (run row27658Orientation.signs 32 0x52b8b5a6b296b6a59265b59385938571b621b3219840954065bab296b284b1848593925390536532b62153219870847082704270b5409540b296b284b184b084b193b0838273817380739253905361325271427150714071532132709170217097407310))).map Grid.toRows)
private def box27658_11_gram126_run0 : Option (Grid 12) := box27658_11_gram126_run0Rows.map Grid.ofRows
private theorem box27658_11_gram126_run0_eq : (box27658_11_gram125_left.bind (run row27658Orientation.signs 32 0x52b8b5a6b296b6a59265b59385938571b621b3219840954065bab296b284b1848593925390536532b62153219870847082704270b5409540b296b284b184b084b193b0838273817380739253905361325271427150714071532132709170217097407310)) = box27658_11_gram126_run0 := by decide +kernel

private def box27658_11_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram126_run0.bind (run row27658Orientation.signs 18 0x52b8b5a6b296b6a59265b59385938571b621b3219840954065bab296b284b18485939253))).map Grid.toRows)
private def box27658_11_gram126_run32 : Option (Grid 12) := box27658_11_gram126_run32Rows.map Grid.ofRows
private theorem box27658_11_gram126_run32_eq : (box27658_11_gram126_run0.bind (run row27658Orientation.signs 18 0x52b8b5a6b296b6a59265b59385938571b621b3219840954065bab296b284b18485939253)) = box27658_11_gram126_run32 := by decide +kernel

private theorem box27658_11_gram126_run : box27658_11_gram125_left.bind (run row27658Orientation.signs 50 0x52b8b5a6b296b6a59265b59385938571b621b3219840954065bab296b284b1848593925390536532b62153219870847082704270b5409540b296b284b184b084b193b0838273817380739253905361325271427150714071532132709170217097407310) = box27658_11_gram126_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x52b8b5a6b296b6a59265b59385938571b621b3219840954065bab296b284b1848593925390536532b62153219870847082704270b5409540b296b284b184b084b193b0838273817380739253905361325271427150714071532132709170217097407310 box27658_11_gram126_run0_eq (box27658_11_gram126_run32_eq)

def box27658_11_gram126 : Tree 12 := .close 50 0x52b8b5a6b296b6a59265b59385938571b621b3219840954065bab296b284b1848593925390536532b62153219870847082704270b5409540b296b284b184b084b193b0838273817380739253905361325271427150714071532132709170217097407310
private theorem box27658_11_gram126_checked : box27658_11_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram125_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram126_run (by decide +kernel)

private def box27658_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram125_right.bind (run row27658Orientation.signs 32 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b2849253905365325341b621b67082704270b74095406097b296b384b284b184b084b193b08391738073763261324371827152714271807150714071927042703270217097407310))).map Grid.toRows)
private def box27658_11_gram127_run0 : Option (Grid 12) := box27658_11_gram127_run0Rows.map Grid.ofRows
private theorem box27658_11_gram127_run0_eq : (box27658_11_gram125_right.bind (run row27658Orientation.signs 32 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b2849253905365325341b621b67082704270b74095406097b296b384b284b184b084b193b08391738073763261324371827152714271807150714071927042703270217097407310)) = box27658_11_gram127_run0 := by decide +kernel

private def box27658_11_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram127_run0.bind (run row27658Orientation.signs 32 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b284925390536532))).map Grid.toRows)
private def box27658_11_gram127_run32 : Option (Grid 12) := box27658_11_gram127_run32Rows.map Grid.ofRows
private theorem box27658_11_gram127_run32_eq : (box27658_11_gram127_run0.bind (run row27658Orientation.signs 32 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b284925390536532)) = box27658_11_gram127_run32 := by decide +kernel

private def box27658_11_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram127_run32.bind (run row27658Orientation.signs 8 0xb186b6a5b593b1a29562b35261526532))).map Grid.toRows)
private def box27658_11_gram127_run64 : Option (Grid 12) := box27658_11_gram127_run64Rows.map Grid.ofRows
private theorem box27658_11_gram127_run64_eq : (box27658_11_gram127_run32.bind (run row27658Orientation.signs 8 0xb186b6a5b593b1a29562b35261526532)) = box27658_11_gram127_run64 := by decide +kernel

private theorem box27658_11_gram127_run : box27658_11_gram125_right.bind (run row27658Orientation.signs 72 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b2849253905365325341b621b67082704270b74095406097b296b384b284b184b084b193b08391738073763261324371827152714271807150714071927042703270217097407310) = box27658_11_gram127_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b2849253905365325341b621b67082704270b74095406097b296b384b284b184b084b193b08391738073763261324371827152714271807150714071927042703270217097407310 box27658_11_gram127_run0_eq (run_from_eq row27658Orientation.signs 32 8 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b284925390536532 box27658_11_gram127_run32_eq (box27658_11_gram127_run64_eq))

def box27658_11_gram127 : Tree 12 := .close 72 0xb186b6a5b593b1a29562b35261526532b132862165ba86b9b5a6b296b6a56395a2659265a165b5936152b621b3219870927098409740954065bab296b59392539053b6219540b296b2849253905365325341b621b67082704270b74095406097b296b384b284b184b084b193b08391738073763261324371827152714271807150714071927042703270217097407310
private theorem box27658_11_gram127_checked : box27658_11_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram125_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram127_run (by decide +kernel)

def box27658_11_gram125 : Tree 12 := .split 25 0xb3849053b281534143509540b193b2839053507153419540b384507484715471437182715271807150714071437021707310 0 7 (97100078213662) box27658_11_gram126 box27658_11_gram127
private theorem box27658_11_gram125_checked : box27658_11_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram124_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram125_run box27658_11_gram125_left_eq box27658_11_gram125_right_eq box27658_11_gram126_checked box27658_11_gram127_checked

private def box27658_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram124_right.bind (run row27658Orientation.signs 20 0x954090539540b28150715321b290b170b0845074b083807380728471547182715271407121707310))).map Grid.toRows)
private def box27658_11_gram128_run0 : Option (Grid 12) := box27658_11_gram128_run0Rows.map Grid.ofRows
private theorem box27658_11_gram128_run0_eq : (box27658_11_gram124_right.bind (run row27658Orientation.signs 20 0x954090539540b28150715321b290b170b0845074b083807380728471547182715271407121707310)) = box27658_11_gram128_run0 := by decide +kernel

private theorem box27658_11_gram128_run : box27658_11_gram124_right.bind (run row27658Orientation.signs 20 0x954090539540b28150715321b290b170b0845074b083807380728471547182715271407121707310) = box27658_11_gram128_run0 :=
  box27658_11_gram128_run0_eq

private def box27658_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram128_run0 0 0 0 7 (97100078213662) false).map Grid.toRows)
private def box27658_11_gram128_left : Option (Grid 12) := box27658_11_gram128_leftRows.map Grid.ofRows
private theorem box27658_11_gram128_left_eq : splitChild? row27658Orientation.signs box27658_11_gram128_run0 0 0 0 7 (97100078213662) false = box27658_11_gram128_left := by decide +kernel

private def box27658_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram128_run0 0 0 0 7 (97100078213662) true).map Grid.toRows)
private def box27658_11_gram128_right : Option (Grid 12) := box27658_11_gram128_rightRows.map Grid.ofRows
private theorem box27658_11_gram128_right_eq : splitChild? row27658Orientation.signs box27658_11_gram128_run0 0 0 0 7 (97100078213662) true = box27658_11_gram128_right := by decide +kernel

private def box27658_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram128_left.bind (run row27658Orientation.signs 32 0xb48282b1b2818471b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b64361324371527142715071407153214370327021707310))).map Grid.toRows)
private def box27658_11_gram129_run0 : Option (Grid 12) := box27658_11_gram129_run0Rows.map Grid.ofRows
private theorem box27658_11_gram129_run0_eq : (box27658_11_gram128_left.bind (run row27658Orientation.signs 32 0xb48282b1b2818471b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b64361324371527142715071407153214370327021707310)) = box27658_11_gram129_run0 := by decide +kernel

private def box27658_11_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram129_run0.bind (run row27658Orientation.signs 2 0xb48282b1))).map Grid.toRows)
private def box27658_11_gram129_run32 : Option (Grid 12) := box27658_11_gram129_run32Rows.map Grid.ofRows
private theorem box27658_11_gram129_run32_eq : (box27658_11_gram129_run0.bind (run row27658Orientation.signs 2 0xb48282b1)) = box27658_11_gram129_run32 := by decide +kernel

private theorem box27658_11_gram129_run : box27658_11_gram128_left.bind (run row27658Orientation.signs 34 0xb48282b1b2818471b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b64361324371527142715071407153214370327021707310) = box27658_11_gram129_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xb48282b1b2818471b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b64361324371527142715071407153214370327021707310 box27658_11_gram129_run0_eq (box27658_11_gram129_run32_eq)

def box27658_11_gram129 : Tree 12 := .close 34 0xb48282b1b2818471b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b64361324371527142715071407153214370327021707310
private theorem box27658_11_gram129_checked : box27658_11_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram128_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram129_run (by decide +kernel)

private def box27658_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram128_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b5938193b6838673956263526152b321954065ba86b9b296b18491749253905365328471b6218621532198709740b54095408130b296b284b184b084b673867382738173807392539053763261325271807150714071532142703270b1702170b7407310))).map Grid.toRows)
private def box27658_11_gram130_run0 : Option (Grid 12) := box27658_11_gram130_run0Rows.map Grid.ofRows
private theorem box27658_11_gram130_run0_eq : (box27658_11_gram128_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b5938193b6838673956263526152b321954065ba86b9b296b18491749253905365328471b6218621532198709740b54095408130b296b284b184b084b673867382738173807392539053763261325271807150714071532142703270b1702170b7407310)) = box27658_11_gram130_run0 := by decide +kernel

private def box27658_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram130_run0.bind (run row27658Orientation.signs 24 0x21b8b1a6b296b6a59265a165b5938193b6838673956263526152b321954065ba86b9b296b18491749253905365328471))).map Grid.toRows)
private def box27658_11_gram130_run32 : Option (Grid 12) := box27658_11_gram130_run32Rows.map Grid.ofRows
private theorem box27658_11_gram130_run32_eq : (box27658_11_gram130_run0.bind (run row27658Orientation.signs 24 0x21b8b1a6b296b6a59265a165b5938193b6838673956263526152b321954065ba86b9b296b18491749253905365328471)) = box27658_11_gram130_run32 := by decide +kernel

private theorem box27658_11_gram130_run : box27658_11_gram128_right.bind (run row27658Orientation.signs 56 0x21b8b1a6b296b6a59265a165b5938193b6838673956263526152b321954065ba86b9b296b18491749253905365328471b6218621532198709740b54095408130b296b284b184b084b673867382738173807392539053763261325271807150714071532142703270b1702170b7407310) = box27658_11_gram130_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x21b8b1a6b296b6a59265a165b5938193b6838673956263526152b321954065ba86b9b296b18491749253905365328471b6218621532198709740b54095408130b296b284b184b084b673867382738173807392539053763261325271807150714071532142703270b1702170b7407310 box27658_11_gram130_run0_eq (box27658_11_gram130_run32_eq)

def box27658_11_gram130 : Tree 12 := .close 56 0x21b8b1a6b296b6a59265a165b5938193b6838673956263526152b321954065ba86b9b296b18491749253905365328471b6218621532198709740b54095408130b296b284b184b084b673867382738173807392539053763261325271807150714071532142703270b1702170b7407310
private theorem box27658_11_gram130_checked : box27658_11_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram128_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram130_run (by decide +kernel)

def box27658_11_gram128 : Tree 12 := .split 20 0x954090539540b28150715321b290b170b0845074b083807380728471547182715271407121707310 0 7 (97100078213662) box27658_11_gram129 box27658_11_gram130
private theorem box27658_11_gram128_checked : box27658_11_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram124_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram128_run box27658_11_gram128_left_eq box27658_11_gram128_right_eq box27658_11_gram129_checked box27658_11_gram130_checked

def box27658_11_gram124 : Tree 12 := .split 7 0x9140213042534371407132707310 1 7 (-87066100680975) box27658_11_gram125 box27658_11_gram128
private theorem box27658_11_gram124_checked : box27658_11_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram123_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram124_run box27658_11_gram124_left_eq box27658_11_gram124_right_eq box27658_11_gram125_checked box27658_11_gram128_checked

private def box27658_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram123_right.bind (run row27658Orientation.signs 5 0x97534350954080715071))).map Grid.toRows)
private def box27658_11_gram131_run0 : Option (Grid 12) := box27658_11_gram131_run0Rows.map Grid.ofRows
private theorem box27658_11_gram131_run0_eq : (box27658_11_gram123_right.bind (run row27658Orientation.signs 5 0x97534350954080715071)) = box27658_11_gram131_run0 := by decide +kernel

private theorem box27658_11_gram131_run : box27658_11_gram123_right.bind (run row27658Orientation.signs 5 0x97534350954080715071) = box27658_11_gram131_run0 :=
  box27658_11_gram131_run0_eq

private def box27658_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram131_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27658_11_gram131_left : Option (Grid 12) := box27658_11_gram131_leftRows.map Grid.ofRows
private theorem box27658_11_gram131_left_eq : splitChild? row27658Orientation.signs box27658_11_gram131_run0 0 0 1 7 (-87066100680975) false = box27658_11_gram131_left := by decide +kernel

private def box27658_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram131_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27658_11_gram131_right : Option (Grid 12) := box27658_11_gram131_rightRows.map Grid.ofRows
private theorem box27658_11_gram131_right_eq : splitChild? row27658Orientation.signs box27658_11_gram131_run0 0 0 1 7 (-87066100680975) true = box27658_11_gram131_right := by decide +kernel

private def box27658_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram131_left.bind (run row27658Orientation.signs 11 0x95405341403142538471547143718071507132707310))).map Grid.toRows)
private def box27658_11_gram132_run0 : Option (Grid 12) := box27658_11_gram132_run0Rows.map Grid.ofRows
private theorem box27658_11_gram132_run0_eq : (box27658_11_gram131_left.bind (run row27658Orientation.signs 11 0x95405341403142538471547143718071507132707310)) = box27658_11_gram132_run0 := by decide +kernel

private theorem box27658_11_gram132_run : box27658_11_gram131_left.bind (run row27658Orientation.signs 11 0x95405341403142538471547143718071507132707310) = box27658_11_gram132_run0 :=
  box27658_11_gram132_run0_eq

private def box27658_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram132_run0 0 0 0 7 (108116094799595) false).map Grid.toRows)
private def box27658_11_gram132_left : Option (Grid 12) := box27658_11_gram132_leftRows.map Grid.ofRows
private theorem box27658_11_gram132_left_eq : splitChild? row27658Orientation.signs box27658_11_gram132_run0 0 0 0 7 (108116094799595) false = box27658_11_gram132_left := by decide +kernel

private def box27658_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram132_run0 0 0 0 7 (108116094799595) true).map Grid.toRows)
private def box27658_11_gram132_right : Option (Grid 12) := box27658_11_gram132_rightRows.map Grid.ofRows
private theorem box27658_11_gram132_right_eq : splitChild? row27658Orientation.signs box27658_11_gram132_run0 0 0 0 7 (108116094799595) true = box27658_11_gram132_right := by decide +kernel

private def box27658_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram132_left.bind (run row27658Orientation.signs 25 0xb1939174b59392709740954090539540905395409053b2909270974095402174b0839053534150414270b384437140717310))).map Grid.toRows)
private def box27658_11_gram133_run0 : Option (Grid 12) := box27658_11_gram133_run0Rows.map Grid.ofRows
private theorem box27658_11_gram133_run0_eq : (box27658_11_gram132_left.bind (run row27658Orientation.signs 25 0xb1939174b59392709740954090539540905395409053b2909270974095402174b0839053534150414270b384437140717310)) = box27658_11_gram133_run0 := by decide +kernel

private theorem box27658_11_gram133_run : box27658_11_gram132_left.bind (run row27658Orientation.signs 25 0xb1939174b59392709740954090539540905395409053b2909270974095402174b0839053534150414270b384437140717310) = box27658_11_gram133_run0 :=
  box27658_11_gram133_run0_eq

private def box27658_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram133_run0 0 0 1 7 (-89864742966242) false).map Grid.toRows)
private def box27658_11_gram133_left : Option (Grid 12) := box27658_11_gram133_leftRows.map Grid.ofRows
private theorem box27658_11_gram133_left_eq : splitChild? row27658Orientation.signs box27658_11_gram133_run0 0 0 1 7 (-89864742966242) false = box27658_11_gram133_left := by decide +kernel

private def box27658_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram133_run0 0 0 1 7 (-89864742966242) true).map Grid.toRows)
private def box27658_11_gram133_right : Option (Grid 12) := box27658_11_gram133_rightRows.map Grid.ofRows
private theorem box27658_11_gram133_right_eq : splitChild? row27658Orientation.signs box27658_11_gram133_run0 0 0 1 7 (-89864742966242) true = box27658_11_gram133_right := by decide +kernel

private def box27658_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram133_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a265b59361526532613282715271b79021709740954065bab6a5b6952174b593b08365739053653253415041403142709540b384507490537632547143715071407132707310))).map Grid.toRows)
private def box27658_11_gram134_run0 : Option (Grid 12) := box27658_11_gram134_run0Rows.map Grid.ofRows
private theorem box27658_11_gram134_run0_eq : (box27658_11_gram133_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a265b59361526532613282715271b79021709740954065bab6a5b6952174b593b08365739053653253415041403142709540b384507490537632547143715071407132707310)) = box27658_11_gram134_run0 := by decide +kernel

private def box27658_11_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram134_run0.bind (run row27658Orientation.signs 7 0x21b8b176b6a5b2a5a265b5936152))).map Grid.toRows)
private def box27658_11_gram134_run32 : Option (Grid 12) := box27658_11_gram134_run32Rows.map Grid.ofRows
private theorem box27658_11_gram134_run32_eq : (box27658_11_gram134_run0.bind (run row27658Orientation.signs 7 0x21b8b176b6a5b2a5a265b5936152)) = box27658_11_gram134_run32 := by decide +kernel

private theorem box27658_11_gram134_run : box27658_11_gram133_left.bind (run row27658Orientation.signs 39 0x21b8b176b6a5b2a5a265b59361526532613282715271b79021709740954065bab6a5b6952174b593b08365739053653253415041403142709540b384507490537632547143715071407132707310) = box27658_11_gram134_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x21b8b176b6a5b2a5a265b59361526532613282715271b79021709740954065bab6a5b6952174b593b08365739053653253415041403142709540b384507490537632547143715071407132707310 box27658_11_gram134_run0_eq (box27658_11_gram134_run32_eq)

def box27658_11_gram134 : Tree 12 := .close 39 0x21b8b176b6a5b2a5a265b59361526532613282715271b79021709740954065bab6a5b6952174b593b08365739053653253415041403142709540b384507490537632547143715071407132707310
private theorem box27658_11_gram134_checked : box27658_11_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram133_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram134_run (by decide +kernel)

private def box27658_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram133_right.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b62186219870984097409540914065bab296b695b384b284b184b08450748073925390538672763265326132b28184715471437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_11_gram135_run0 : Option (Grid 12) := box27658_11_gram135_run0Rows.map Grid.ofRows
private theorem box27658_11_gram135_run0_eq : (box27658_11_gram133_right.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b62186219870984097409540914065bab296b695b384b284b184b08450748073925390538672763265326132b28184715471437182715271427150714071327021707310)) = box27658_11_gram135_run0 := by decide +kernel

private def box27658_11_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram135_run0.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b6218621))).map Grid.toRows)
private def box27658_11_gram135_run32 : Option (Grid 12) := box27658_11_gram135_run32Rows.map Grid.ofRows
private theorem box27658_11_gram135_run32_eq : (box27658_11_gram135_run0.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b6218621)) = box27658_11_gram135_run32 := by decide +kernel

private def box27658_11_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram135_run32.bind (run row27658Orientation.signs 3 0xb186b17686b5))).map Grid.toRows)
private def box27658_11_gram135_run64 : Option (Grid 12) := box27658_11_gram135_run64Rows.map Grid.ofRows
private theorem box27658_11_gram135_run64_eq : (box27658_11_gram135_run32.bind (run row27658Orientation.signs 3 0xb186b17686b5)) = box27658_11_gram135_run64 := by decide +kernel

private theorem box27658_11_gram135_run : box27658_11_gram133_right.bind (run row27658Orientation.signs 67 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b62186219870984097409540914065bab296b695b384b284b184b08450748073925390538672763265326132b28184715471437182715271427150714071327021707310) = box27658_11_gram135_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b62186219870984097409540914065bab296b695b384b284b184b08450748073925390538672763265326132b28184715471437182715271427150714071327021707310 box27658_11_gram135_run0_eq (run_from_eq row27658Orientation.signs 32 3 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b6218621 box27658_11_gram135_run32_eq (box27658_11_gram135_run64_eq))

def box27658_11_gram135 : Tree 12 := .close 67 0xb186b17686b5b6a5b684b5938593659364936453956263526152b321b7909270984097409540853065ba86b96497b296b6a5b593b193925390538632653250715341b62186219870984097409540914065bab296b695b384b284b184b08450748073925390538672763265326132b28184715471437182715271427150714071327021707310
private theorem box27658_11_gram135_checked : box27658_11_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram133_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram135_run (by decide +kernel)

def box27658_11_gram133 : Tree 12 := .split 25 0xb1939174b59392709740954090539540905395409053b2909270974095402174b0839053534150414270b384437140717310 1 7 (-89864742966242) box27658_11_gram134 box27658_11_gram135
private theorem box27658_11_gram133_checked : box27658_11_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram132_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram133_run box27658_11_gram133_left_eq box27658_11_gram133_right_eq box27658_11_gram134_checked box27658_11_gram135_checked

private def box27658_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram132_right.bind (run row27658Orientation.signs 32 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532503198704270984097409540914065bab695b5935273905365325341504140319540b38486735273617350739053914376324371827180715071327021707310))).map Grid.toRows)
private def box27658_11_gram136_run0 : Option (Grid 12) := box27658_11_gram136_run0Rows.map Grid.ofRows
private theorem box27658_11_gram136_run0_eq : (box27658_11_gram132_right.bind (run row27658Orientation.signs 32 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532503198704270984097409540914065bab695b5935273905365325341504140319540b38486735273617350739053914376324371827180715071327021707310)) = box27658_11_gram136_run0 := by decide +kernel

private def box27658_11_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram136_run0.bind (run row27658Orientation.signs 32 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532))).map Grid.toRows)
private def box27658_11_gram136_run32 : Option (Grid 12) := box27658_11_gram136_run32Rows.map Grid.ofRows
private theorem box27658_11_gram136_run32_eq : (box27658_11_gram136_run0.bind (run row27658Orientation.signs 32 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532)) = box27658_11_gram136_run32 := by decide +kernel

private def box27658_11_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram136_run32.bind (run row27658Orientation.signs 8 0xb1a6b1868176b6a5a175617586b4b684))).map Grid.toRows)
private def box27658_11_gram136_run64 : Option (Grid 12) := box27658_11_gram136_run64Rows.map Grid.ofRows
private theorem box27658_11_gram136_run64_eq : (box27658_11_gram136_run32.bind (run row27658Orientation.signs 8 0xb1a6b1868176b6a5a175617586b4b684)) = box27658_11_gram136_run64 := by decide +kernel

private theorem box27658_11_gram136_run : box27658_11_gram132_right.bind (run row27658Orientation.signs 72 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532503198704270984097409540914065bab695b5935273905365325341504140319540b38486735273617350739053914376324371827180715071327021707310) = box27658_11_gram136_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532503198704270984097409540914065bab695b5935273905365325341504140319540b38486735273617350739053914376324371827180715071327021707310 box27658_11_gram136_run0_eq (run_from_eq row27658Orientation.signs 32 8 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532 box27658_11_gram136_run32_eq (box27658_11_gram136_run64_eq))

def box27658_11_gram136 : Tree 12 := .close 72 0xb1a6b1868176b6a5a175617586b4b684b193a763a352635276326532613286b18671862165ba86b964b9a3b96497a9b6b6a5b69563956175a2659174b5939740954065bab6952174b593b19390536532503198704270984097409540914065bab695b5935273905365325341504140319540b38486735273617350739053914376324371827180715071327021707310
private theorem box27658_11_gram136_checked : box27658_11_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram132_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram136_run (by decide +kernel)

def box27658_11_gram132 : Tree 12 := .split 11 0x95405341403142538471547143718071507132707310 0 7 (108116094799595) box27658_11_gram133 box27658_11_gram136
private theorem box27658_11_gram132_checked : box27658_11_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram131_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram132_run box27658_11_gram132_left_eq box27658_11_gram132_right_eq box27658_11_gram133_checked box27658_11_gram136_checked

private def box27658_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram131_right.bind (run row27658Orientation.signs 18 0xb1939174974090539540425390534071534140319540b384847154714371507132707310))).map Grid.toRows)
private def box27658_11_gram137_run0 : Option (Grid 12) := box27658_11_gram137_run0Rows.map Grid.ofRows
private theorem box27658_11_gram137_run0_eq : (box27658_11_gram131_right.bind (run row27658Orientation.signs 18 0xb1939174974090539540425390534071534140319540b384847154714371507132707310)) = box27658_11_gram137_run0 := by decide +kernel

private theorem box27658_11_gram137_run : box27658_11_gram131_right.bind (run row27658Orientation.signs 18 0xb1939174974090539540425390534071534140319540b384847154714371507132707310) = box27658_11_gram137_run0 :=
  box27658_11_gram137_run0_eq

private def box27658_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram137_run0 0 0 0 7 (108116094799595) false).map Grid.toRows)
private def box27658_11_gram137_left : Option (Grid 12) := box27658_11_gram137_leftRows.map Grid.ofRows
private theorem box27658_11_gram137_left_eq : splitChild? row27658Orientation.signs box27658_11_gram137_run0 0 0 0 7 (108116094799595) false = box27658_11_gram137_left := by decide +kernel

private def box27658_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram137_run0 0 0 0 7 (108116094799595) true).map Grid.toRows)
private def box27658_11_gram137_right : Option (Grid 12) := box27658_11_gram137_rightRows.map Grid.ofRows
private theorem box27658_11_gram137_right_eq : splitChild? row27658Orientation.signs box27658_11_gram137_run0 0 0 0 7 (108116094799595) true = box27658_11_gram137_right := by decide +kernel

private def box27658_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram137_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b1849174b6739253905365326132b28184715271427150715341827042702170b74097409540b384b0845074b283b083827381732173807376324371407132707310))).map Grid.toRows)
private def box27658_11_gram138_run0 : Option (Grid 12) := box27658_11_gram138_run0Rows.map Grid.ofRows
private theorem box27658_11_gram138_run0_eq : (box27658_11_gram137_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b1849174b6739253905365326132b28184715271427150715341827042702170b74097409540b384b0845074b283b083827381732173807376324371407132707310)) = box27658_11_gram138_run0 := by decide +kernel

private def box27658_11_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram138_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b184))).map Grid.toRows)
private def box27658_11_gram138_run32 : Option (Grid 12) := box27658_11_gram138_run32Rows.map Grid.ofRows
private theorem box27658_11_gram138_run32_eq : (box27658_11_gram138_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b184)) = box27658_11_gram138_run32 := by decide +kernel

private def box27658_11_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram138_run32.bind (run row27658Orientation.signs 9 0xb186b176b6a56175b593b1939562b3528621))).map Grid.toRows)
private def box27658_11_gram138_run64 : Option (Grid 12) := box27658_11_gram138_run64Rows.map Grid.ofRows
private theorem box27658_11_gram138_run64_eq : (box27658_11_gram138_run32.bind (run row27658Orientation.signs 9 0xb186b176b6a56175b593b1939562b3528621)) = box27658_11_gram138_run64 := by decide +kernel

private theorem box27658_11_gram138_run : box27658_11_gram137_left.bind (run row27658Orientation.signs 73 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b1849174b6739253905365326132b28184715271427150715341827042702170b74097409540b384b0845074b283b083827381732173807376324371407132707310) = box27658_11_gram138_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b1849174b6739253905365326132b28184715271427150715341827042702170b74097409540b384b0845074b283b083827381732173807376324371407132707310 box27658_11_gram138_run0_eq (run_from_eq row27658Orientation.signs 32 9 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b184 box27658_11_gram138_run32_eq (box27658_11_gram138_run64_eq))

def box27658_11_gram138 : Tree 12 := .close 73 0xb186b176b6a56175b593b1939562b35286217621927065ba86b9b5a6b296b6a592659174b59390536152b621b321987098409740954065ba6197b2969174b59392539053b621974095406197b296b284b1849174b6739253905365326132b28184715271427150715341827042702170b74097409540b384b0845074b283b083827381732173807376324371407132707310
private theorem box27658_11_gram138_checked : box27658_11_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram137_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram138_run (by decide +kernel)

private def box27658_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram137_right.bind (run row27658Orientation.signs 13 0xb29092702174b593b083534142709540b3844371507140717310))).map Grid.toRows)
private def box27658_11_gram139_run0 : Option (Grid 12) := box27658_11_gram139_run0Rows.map Grid.ofRows
private theorem box27658_11_gram139_run0_eq : (box27658_11_gram137_right.bind (run row27658Orientation.signs 13 0xb29092702174b593b083534142709540b3844371507140717310)) = box27658_11_gram139_run0 := by decide +kernel

private theorem box27658_11_gram139_run : box27658_11_gram137_right.bind (run row27658Orientation.signs 13 0xb29092702174b593b083534142709540b3844371507140717310) = box27658_11_gram139_run0 :=
  box27658_11_gram139_run0_eq

private def box27658_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram139_run0 0 0 1 7 (-84267458395708) false).map Grid.toRows)
private def box27658_11_gram139_left : Option (Grid 12) := box27658_11_gram139_leftRows.map Grid.ofRows
private theorem box27658_11_gram139_left_eq : splitChild? row27658Orientation.signs box27658_11_gram139_run0 0 0 1 7 (-84267458395708) false = box27658_11_gram139_left := by decide +kernel

private def box27658_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram139_run0 0 0 1 7 (-84267458395708) true).map Grid.toRows)
private def box27658_11_gram139_right : Option (Grid 12) := box27658_11_gram139_rightRows.map Grid.ofRows
private theorem box27658_11_gram139_right_eq : splitChild? row27658Orientation.signs box27658_11_gram139_run0 0 0 1 7 (-84267458395708) true = box27658_11_gram139_right := by decide +kernel

private def box27658_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram139_left.bind (run row27658Orientation.signs 32 0xb182b162b1526152b13265bab5a6b6a5b2a5b695a265b284b59365326132b2818271527142712170954065bab6952174b59390536532534142709540b384507452739053547143715071407132707310))).map Grid.toRows)
private def box27658_11_gram140_run0 : Option (Grid 12) := box27658_11_gram140_run0Rows.map Grid.ofRows
private theorem box27658_11_gram140_run0_eq : (box27658_11_gram139_left.bind (run row27658Orientation.signs 32 0xb182b162b1526152b13265bab5a6b6a5b2a5b695a265b284b59365326132b2818271527142712170954065bab6952174b59390536532534142709540b384507452739053547143715071407132707310)) = box27658_11_gram140_run0 := by decide +kernel

private def box27658_11_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram140_run0.bind (run row27658Orientation.signs 8 0xb182b162b1526152b13265bab5a6b6a5))).map Grid.toRows)
private def box27658_11_gram140_run32 : Option (Grid 12) := box27658_11_gram140_run32Rows.map Grid.ofRows
private theorem box27658_11_gram140_run32_eq : (box27658_11_gram140_run0.bind (run row27658Orientation.signs 8 0xb182b162b1526152b13265bab5a6b6a5)) = box27658_11_gram140_run32 := by decide +kernel

private theorem box27658_11_gram140_run : box27658_11_gram139_left.bind (run row27658Orientation.signs 40 0xb182b162b1526152b13265bab5a6b6a5b2a5b695a265b284b59365326132b2818271527142712170954065bab6952174b59390536532534142709540b384507452739053547143715071407132707310) = box27658_11_gram140_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb182b162b1526152b13265bab5a6b6a5b2a5b695a265b284b59365326132b2818271527142712170954065bab6952174b59390536532534142709540b384507452739053547143715071407132707310 box27658_11_gram140_run0_eq (box27658_11_gram140_run32_eq)

def box27658_11_gram140 : Tree 12 := .close 40 0xb182b162b1526152b13265bab5a6b6a5b2a5b695a265b284b59365326132b2818271527142712170954065bab6952174b59390536532534142709540b384507452739053547143715071407132707310
private theorem box27658_11_gram140_checked : box27658_11_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram139_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram140_run (by decide +kernel)

private def box27658_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram139_right.bind (run row27658Orientation.signs 32 0xb2a5a265b59365936352954065bab593b683867390538632827150715341b62186219540b296b695b384b284b18450748173925390538672763265326132b281847154714371827152714071327021707310))).map Grid.toRows)
private def box27658_11_gram141_run0 : Option (Grid 12) := box27658_11_gram141_run0Rows.map Grid.ofRows
private theorem box27658_11_gram141_run0_eq : (box27658_11_gram139_right.bind (run row27658Orientation.signs 32 0xb2a5a265b59365936352954065bab593b683867390538632827150715341b62186219540b296b695b384b284b18450748173925390538672763265326132b281847154714371827152714071327021707310)) = box27658_11_gram141_run0 := by decide +kernel

private def box27658_11_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram141_run0.bind (run row27658Orientation.signs 9 0xb2a5a265b59365936352954065bab593b683))).map Grid.toRows)
private def box27658_11_gram141_run32 : Option (Grid 12) := box27658_11_gram141_run32Rows.map Grid.ofRows
private theorem box27658_11_gram141_run32_eq : (box27658_11_gram141_run0.bind (run row27658Orientation.signs 9 0xb2a5a265b59365936352954065bab593b683)) = box27658_11_gram141_run32 := by decide +kernel

private theorem box27658_11_gram141_run : box27658_11_gram139_right.bind (run row27658Orientation.signs 41 0xb2a5a265b59365936352954065bab593b683867390538632827150715341b62186219540b296b695b384b284b18450748173925390538672763265326132b281847154714371827152714071327021707310) = box27658_11_gram141_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0xb2a5a265b59365936352954065bab593b683867390538632827150715341b62186219540b296b695b384b284b18450748173925390538672763265326132b281847154714371827152714071327021707310 box27658_11_gram141_run0_eq (box27658_11_gram141_run32_eq)

def box27658_11_gram141 : Tree 12 := .close 41 0xb2a5a265b59365936352954065bab593b683867390538632827150715341b62186219540b296b695b384b284b18450748173925390538672763265326132b281847154714371827152714071327021707310
private theorem box27658_11_gram141_checked : box27658_11_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram139_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram141_run (by decide +kernel)

def box27658_11_gram139 : Tree 12 := .split 13 0xb29092702174b593b083534142709540b3844371507140717310 1 7 (-84267458395708) box27658_11_gram140 box27658_11_gram141
private theorem box27658_11_gram139_checked : box27658_11_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram137_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram139_run box27658_11_gram139_left_eq box27658_11_gram139_right_eq box27658_11_gram140_checked box27658_11_gram141_checked

def box27658_11_gram137 : Tree 12 := .split 18 0xb1939174974090539540425390534071534140319540b384847154714371507132707310 0 7 (108116094799595) box27658_11_gram138 box27658_11_gram139
private theorem box27658_11_gram137_checked : box27658_11_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram131_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram137_run box27658_11_gram137_left_eq box27658_11_gram137_right_eq box27658_11_gram138_checked box27658_11_gram139_checked

def box27658_11_gram131 : Tree 12 := .split 5 0x97534350954080715071 1 7 (-87066100680975) box27658_11_gram132 box27658_11_gram137
private theorem box27658_11_gram131_checked : box27658_11_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram123_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram131_run box27658_11_gram131_left_eq box27658_11_gram131_right_eq box27658_11_gram132_checked box27658_11_gram137_checked

def box27658_11_gram123 : Tree 12 := .split 1 0x5471 0 7 (102608086506629) box27658_11_gram124 box27658_11_gram131
theorem box27658_11_gram123_checked : box27658_11_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram122_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram123_run box27658_11_gram123_left_eq box27658_11_gram123_right_eq box27658_11_gram124_checked box27658_11_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
