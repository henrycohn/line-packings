module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box22604_0_start : Option (Grid 12) := box22604_0_startRows.map Grid.ofRows
private theorem box22604_0_start_eq : (some (angleStart row22604Pattern row22604Cuts (203787883138514, 204157319045446))) = box22604_0_start := by decide +kernel

private def box22604_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_start.bind (run row22604Orientation.signs 13 0x2153a052502121303210a4967154215373518531649032802130))).map Grid.toRows)
private def box22604_0_gram0_run0 : Option (Grid 12) := box22604_0_gram0_run0Rows.map Grid.ofRows
private theorem box22604_0_gram0_run0_eq : (box22604_0_start.bind (run row22604Orientation.signs 13 0x2153a052502121303210a4967154215373518531649032802130)) = box22604_0_gram0_run0 := by decide +kernel

private theorem box22604_0_gram0_run : box22604_0_start.bind (run row22604Orientation.signs 13 0x2153a052502121303210a4967154215373518531649032802130) = box22604_0_gram0_run0 :=
  box22604_0_gram0_run0_eq

private def box22604_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram0_run0 0 0 2 3 (37852139939464) false).map Grid.toRows)
private def box22604_0_gram0_left : Option (Grid 12) := box22604_0_gram0_leftRows.map Grid.ofRows
private theorem box22604_0_gram0_left_eq : splitChild? row22604Orientation.signs box22604_0_gram0_run0 0 0 2 3 (37852139939464) false = box22604_0_gram0_left := by decide +kernel

private def box22604_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram0_run0 0 0 2 3 (37852139939464) true).map Grid.toRows)
private def box22604_0_gram0_right : Option (Grid 12) := box22604_0_gram0_rightRows.map Grid.ofRows
private theorem box22604_0_gram0_right_eq : splitChild? row22604Orientation.signs box22604_0_gram0_run0 0 0 2 3 (37852139939464) true = box22604_0_gram0_right := by decide +kernel

private theorem box22604_0_gram1_run : box22604_0_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_0_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_0_gram0_left

private def box22604_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram0_left 0 0 0 9 (37720824166314) false).map Grid.toRows)
private def box22604_0_gram1_left : Option (Grid 12) := box22604_0_gram1_leftRows.map Grid.ofRows
private theorem box22604_0_gram1_left_eq : splitChild? row22604Orientation.signs box22604_0_gram0_left 0 0 0 9 (37720824166314) false = box22604_0_gram1_left := by decide +kernel

private def box22604_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram0_left 0 0 0 9 (37720824166314) true).map Grid.toRows)
private def box22604_0_gram1_right : Option (Grid 12) := box22604_0_gram1_rightRows.map Grid.ofRows
private theorem box22604_0_gram1_right_eq : splitChild? row22604Orientation.signs box22604_0_gram0_left 0 0 0 9 (37720824166314) true = box22604_0_gram1_right := by decide +kernel

private def box22604_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260617464906390))).map Grid.toRows)
private def box22604_0_gram2_run0 : Option (Grid 12) := box22604_0_gram2_run0Rows.map Grid.ofRows
private theorem box22604_0_gram2_run0_eq : (box22604_0_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260617464906390)) = box22604_0_gram2_run0 := by decide +kernel

private theorem box22604_0_gram2_run : box22604_0_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260617464906390) = box22604_0_gram2_run0 :=
  box22604_0_gram2_run0_eq

private def box22604_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram2_run0 0 0 2 3 (25731009006687) false).map Grid.toRows)
private def box22604_0_gram2_left : Option (Grid 12) := box22604_0_gram2_leftRows.map Grid.ofRows
private theorem box22604_0_gram2_left_eq : splitChild? row22604Orientation.signs box22604_0_gram2_run0 0 0 2 3 (25731009006687) false = box22604_0_gram2_left := by decide +kernel

private def box22604_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram2_run0 0 0 2 3 (25731009006687) true).map Grid.toRows)
private def box22604_0_gram2_right : Option (Grid 12) := box22604_0_gram2_rightRows.map Grid.ofRows
private theorem box22604_0_gram2_right_eq : splitChild? row22604Orientation.signs box22604_0_gram2_run0 0 0 2 3 (25731009006687) true = box22604_0_gram2_right := by decide +kernel

private def box22604_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram2_left.bind (run row22604Orientation.signs 12 0x916061528132849643969863215363528532803250212130))).map Grid.toRows)
private def box22604_0_gram3_run0 : Option (Grid 12) := box22604_0_gram3_run0Rows.map Grid.ofRows
private theorem box22604_0_gram3_run0_eq : (box22604_0_gram2_left.bind (run row22604Orientation.signs 12 0x916061528132849643969863215363528532803250212130)) = box22604_0_gram3_run0 := by decide +kernel

private theorem box22604_0_gram3_run : box22604_0_gram2_left.bind (run row22604Orientation.signs 12 0x916061528132849643969863215363528532803250212130) = box22604_0_gram3_run0 :=
  box22604_0_gram3_run0_eq

private def box22604_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram3_run0 0 0 0 9 (25665351120112) false).map Grid.toRows)
private def box22604_0_gram3_left : Option (Grid 12) := box22604_0_gram3_leftRows.map Grid.ofRows
private theorem box22604_0_gram3_left_eq : splitChild? row22604Orientation.signs box22604_0_gram3_run0 0 0 0 9 (25665351120112) false = box22604_0_gram3_left := by decide +kernel

private def box22604_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram3_run0 0 0 0 9 (25665351120112) true).map Grid.toRows)
private def box22604_0_gram3_right : Option (Grid 12) := box22604_0_gram3_rightRows.map Grid.ofRows
private theorem box22604_0_gram3_right_eq : splitChild? row22604Orientation.signs box22604_0_gram3_run0 0 0 0 9 (25665351120112) true = box22604_0_gram3_right := by decide +kernel

private def box22604_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram3_left.bind (run row22604Orientation.signs 32 0xa285a2b3b273a253b3828532a890a36085a6a386a095a265b273b3826571a0517621732173209510a198b287a8968296736471647064928395627642423164906390439061909860983092309130))).map Grid.toRows)
private def box22604_0_gram4_run0 : Option (Grid 12) := box22604_0_gram4_run0Rows.map Grid.ofRows
private theorem box22604_0_gram4_run0_eq : (box22604_0_gram3_left.bind (run row22604Orientation.signs 32 0xa285a2b3b273a253b3828532a890a36085a6a386a095a265b273b3826571a0517621732173209510a198b287a8968296736471647064928395627642423164906390439061909860983092309130)) = box22604_0_gram4_run0 := by decide +kernel

private def box22604_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram4_run0.bind (run row22604Orientation.signs 7 0xa285a2b3b273a253b3828532a890))).map Grid.toRows)
private def box22604_0_gram4_run32 : Option (Grid 12) := box22604_0_gram4_run32Rows.map Grid.ofRows
private theorem box22604_0_gram4_run32_eq : (box22604_0_gram4_run0.bind (run row22604Orientation.signs 7 0xa285a2b3b273a253b3828532a890)) = box22604_0_gram4_run32 := by decide +kernel

private theorem box22604_0_gram4_run : box22604_0_gram3_left.bind (run row22604Orientation.signs 39 0xa285a2b3b273a253b3828532a890a36085a6a386a095a265b273b3826571a0517621732173209510a198b287a8968296736471647064928395627642423164906390439061909860983092309130) = box22604_0_gram4_run32 :=
  run_from_eq row22604Orientation.signs 32 7 0xa285a2b3b273a253b3828532a890a36085a6a386a095a265b273b3826571a0517621732173209510a198b287a8968296736471647064928395627642423164906390439061909860983092309130 box22604_0_gram4_run0_eq (box22604_0_gram4_run32_eq)

def box22604_0_gram4 : Tree 12 := .close 39 0xa285a2b3b273a253b3828532a890a36085a6a386a095a265b273b3826571a0517621732173209510a198b287a8968296736471647064928395627642423164906390439061909860983092309130
private theorem box22604_0_gram4_checked : box22604_0_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box22604_0_gram4_run (by decide +kernel)

private def box22604_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram3_right.bind (run row22604Orientation.signs 32 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b2732153b3829741534140317321649043909540b2877194547187619741543140318721732071947094976473646193928395624391649063904390986092309130))).map Grid.toRows)
private def box22604_0_gram5_run0 : Option (Grid 12) := box22604_0_gram5_run0Rows.map Grid.ofRows
private theorem box22604_0_gram5_run0_eq : (box22604_0_gram3_right.bind (run row22604Orientation.signs 32 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b2732153b3829741534140317321649043909540b2877194547187619741543140318721732071947094976473646193928395624391649063904390986092309130)) = box22604_0_gram5_run0 := by decide +kernel

private def box22604_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram5_run0.bind (run row22604Orientation.signs 32 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b273))).map Grid.toRows)
private def box22604_0_gram5_run32 : Option (Grid 12) := box22604_0_gram5_run32Rows.map Grid.ofRows
private theorem box22604_0_gram5_run32_eq : (box22604_0_gram5_run0.bind (run row22604Orientation.signs 32 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b273)) = box22604_0_gram5_run32 := by decide +kernel

private def box22604_0_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram5_run32.bind (run row22604Orientation.signs 19 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153))).map Grid.toRows)
private def box22604_0_gram5_run64 : Option (Grid 12) := box22604_0_gram5_run64Rows.map Grid.ofRows
private theorem box22604_0_gram5_run64_eq : (box22604_0_gram5_run32.bind (run row22604Orientation.signs 19 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153)) = box22604_0_gram5_run64 := by decide +kernel

private theorem box22604_0_gram5_run : box22604_0_gram3_right.bind (run row22604Orientation.signs 83 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b2732153b3829741534140317321649043909540b2877194547187619741543140318721732071947094976473646193928395624391649063904390986092309130) = box22604_0_gram5_run64 :=
  run_from_eq row22604Orientation.signs 32 51 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b2732153b3829741534140317321649043909540b2877194547187619741543140318721732071947094976473646193928395624391649063904390986092309130 box22604_0_gram5_run0_eq (run_from_eq row22604Orientation.signs 32 19 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b273 box22604_0_gram5_run32_eq (box22604_0_gram5_run64_eq))

def box22604_0_gram5 : Tree 12 := .close 83 0x85bab5a9b974a8649764b983b573b482b3829562b532b43284619741534192317364b2732153b3827321a49064904390426095409830a0957194976473648064b273b3829562843281325471974153419231423140317321502164904390719497647364b2732153b3829741534140317321649043909540b2877194547187619741543140318721732071947094976473646193928395624391649063904390986092309130
private theorem box22604_0_gram5_checked : box22604_0_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box22604_0_gram5_run (by decide +kernel)

def box22604_0_gram3 : Tree 12 := .split 12 0x916061528132849643969863215363528532803250212130 0 9 (25665351120112) box22604_0_gram4 box22604_0_gram5
private theorem box22604_0_gram3_checked : box22604_0_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_0_gram3_run box22604_0_gram3_left_eq box22604_0_gram3_right_eq box22604_0_gram4_checked box22604_0_gram5_checked

private def box22604_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_0_gram6_run0 : Option (Grid 12) := box22604_0_gram6_run0Rows.map Grid.ofRows
private theorem box22604_0_gram6_run0_eq : (box22604_0_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_0_gram6_run0 := by decide +kernel

private theorem box22604_0_gram6_run : box22604_0_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_0_gram6_run0 :=
  box22604_0_gram6_run0_eq

def box22604_0_gram6 : Tree 12 := .close 2 0x50212130
private theorem box22604_0_gram6_checked : box22604_0_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_0_gram6_run (by decide +kernel)

def box22604_0_gram2 : Tree 12 := .split 6 0x654054714260617464906390 2 3 (25731009006687) box22604_0_gram3 box22604_0_gram6
private theorem box22604_0_gram2_checked : box22604_0_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_0_gram2_run box22604_0_gram2_left_eq box22604_0_gram2_right_eq box22604_0_gram3_checked box22604_0_gram6_checked

private def box22604_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram1_right.bind (run row22604Orientation.signs 9 0x719497417194439191308496976464909140))).map Grid.toRows)
private def box22604_0_gram7_run0 : Option (Grid 12) := box22604_0_gram7_run0Rows.map Grid.ofRows
private theorem box22604_0_gram7_run0_eq : (box22604_0_gram1_right.bind (run row22604Orientation.signs 9 0x719497417194439191308496976464909140)) = box22604_0_gram7_run0 := by decide +kernel

private theorem box22604_0_gram7_run : box22604_0_gram1_right.bind (run row22604Orientation.signs 9 0x719497417194439191308496976464909140) = box22604_0_gram7_run0 :=
  box22604_0_gram7_run0_eq

private def box22604_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram7_run0 0 0 2 3 (25731009006687) false).map Grid.toRows)
private def box22604_0_gram7_left : Option (Grid 12) := box22604_0_gram7_leftRows.map Grid.ofRows
private theorem box22604_0_gram7_left_eq : splitChild? row22604Orientation.signs box22604_0_gram7_run0 0 0 2 3 (25731009006687) false = box22604_0_gram7_left := by decide +kernel

private def box22604_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram7_run0 0 0 2 3 (25731009006687) true).map Grid.toRows)
private def box22604_0_gram7_right : Option (Grid 12) := box22604_0_gram7_rightRows.map Grid.ofRows
private theorem box22604_0_gram7_right_eq : splitChild? row22604Orientation.signs box22604_0_gram7_run0 0 0 2 3 (25731009006687) true = box22604_0_gram7_right := by decide +kernel

private def box22604_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram7_left.bind (run row22604Orientation.signs 16 0x7194635254719741719443519741654071945471974171948532803297412130))).map Grid.toRows)
private def box22604_0_gram8_run0 : Option (Grid 12) := box22604_0_gram8_run0Rows.map Grid.ofRows
private theorem box22604_0_gram8_run0_eq : (box22604_0_gram7_left.bind (run row22604Orientation.signs 16 0x7194635254719741719443519741654071945471974171948532803297412130)) = box22604_0_gram8_run0 := by decide +kernel

private theorem box22604_0_gram8_run : box22604_0_gram7_left.bind (run row22604Orientation.signs 16 0x7194635254719741719443519741654071945471974171948532803297412130) = box22604_0_gram8_run0 :=
  box22604_0_gram8_run0_eq

private def box22604_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram8_run0 0 0 0 9 (49776297212516) false).map Grid.toRows)
private def box22604_0_gram8_left : Option (Grid 12) := box22604_0_gram8_leftRows.map Grid.ofRows
private theorem box22604_0_gram8_left_eq : splitChild? row22604Orientation.signs box22604_0_gram8_run0 0 0 0 9 (49776297212516) false = box22604_0_gram8_left := by decide +kernel

private def box22604_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram8_run0 0 0 0 9 (49776297212516) true).map Grid.toRows)
private def box22604_0_gram8_right : Option (Grid 12) := box22604_0_gram8_rightRows.map Grid.ofRows
private theorem box22604_0_gram8_right_eq : splitChild? row22604Orientation.signs box22604_0_gram8_run0 0 0 0 9 (49776297212516) true = box22604_0_gram8_right := by decide +kernel

private def box22604_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram8_left.bind (run row22604Orientation.signs 32 0x5471403150214390b2877194709442532153b382547187619741954153415431403187214390b28771949741403187214390719461749764813254718761974140316490439071946174976461932153534140316490639043909130))).map Grid.toRows)
private def box22604_0_gram9_run0 : Option (Grid 12) := box22604_0_gram9_run0Rows.map Grid.ofRows
private theorem box22604_0_gram9_run0_eq : (box22604_0_gram8_left.bind (run row22604Orientation.signs 32 0x5471403150214390b2877194709442532153b382547187619741954153415431403187214390b28771949741403187214390719461749764813254718761974140316490439071946174976461932153534140316490639043909130)) = box22604_0_gram9_run0 := by decide +kernel

private def box22604_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram9_run0.bind (run row22604Orientation.signs 14 0x5471403150214390b2877194709442532153b3825471876197419541))).map Grid.toRows)
private def box22604_0_gram9_run32 : Option (Grid 12) := box22604_0_gram9_run32Rows.map Grid.ofRows
private theorem box22604_0_gram9_run32_eq : (box22604_0_gram9_run0.bind (run row22604Orientation.signs 14 0x5471403150214390b2877194709442532153b3825471876197419541)) = box22604_0_gram9_run32 := by decide +kernel

private theorem box22604_0_gram9_run : box22604_0_gram8_left.bind (run row22604Orientation.signs 46 0x5471403150214390b2877194709442532153b382547187619741954153415431403187214390b28771949741403187214390719461749764813254718761974140316490439071946174976461932153534140316490639043909130) = box22604_0_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 14 0x5471403150214390b2877194709442532153b382547187619741954153415431403187214390b28771949741403187214390719461749764813254718761974140316490439071946174976461932153534140316490639043909130 box22604_0_gram9_run0_eq (box22604_0_gram9_run32_eq)

private def box22604_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram9_run32 0 0 2 3 (19670443540298) false).map Grid.toRows)
private def box22604_0_gram9_left : Option (Grid 12) := box22604_0_gram9_leftRows.map Grid.ofRows
private theorem box22604_0_gram9_left_eq : splitChild? row22604Orientation.signs box22604_0_gram9_run32 0 0 2 3 (19670443540298) false = box22604_0_gram9_left := by decide +kernel

private def box22604_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_0_gram9_run32 0 0 2 3 (19670443540298) true).map Grid.toRows)
private def box22604_0_gram9_right : Option (Grid 12) := box22604_0_gram9_rightRows.map Grid.ofRows
private theorem box22604_0_gram9_right_eq : splitChild? row22604Orientation.signs box22604_0_gram9_run32 0 0 2 3 (19670443540298) true = box22604_0_gram9_right := by decide +kernel

private def box22604_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram9_left.bind (run row22604Orientation.signs 32 0x21b882b7b175b273b253b3827341534187214390b5a9b974b983b2739863b38263529832b5327532b432813297419541734154319231423140317321439095402130))).map Grid.toRows)
private def box22604_0_gram10_run0 : Option (Grid 12) := box22604_0_gram10_run0Rows.map Grid.ofRows
private theorem box22604_0_gram10_run0_eq : (box22604_0_gram9_left.bind (run row22604Orientation.signs 32 0x21b882b7b175b273b253b3827341534187214390b5a9b974b983b2739863b38263529832b5327532b432813297419541734154319231423140317321439095402130)) = box22604_0_gram10_run0 := by decide +kernel

private def box22604_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram10_run0.bind (run row22604Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box22604_0_gram10_run32 : Option (Grid 12) := box22604_0_gram10_run32Rows.map Grid.ofRows
private theorem box22604_0_gram10_run32_eq : (box22604_0_gram10_run0.bind (run row22604Orientation.signs 1 0x21b8)) = box22604_0_gram10_run32 := by decide +kernel

private theorem box22604_0_gram10_run : box22604_0_gram9_left.bind (run row22604Orientation.signs 33 0x21b882b7b175b273b253b3827341534187214390b5a9b974b983b2739863b38263529832b5327532b432813297419541734154319231423140317321439095402130) = box22604_0_gram10_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0x21b882b7b175b273b253b3827341534187214390b5a9b974b983b2739863b38263529832b5327532b432813297419541734154319231423140317321439095402130 box22604_0_gram10_run0_eq (box22604_0_gram10_run32_eq)

def box22604_0_gram10 : Tree 12 := .close 33 0x21b882b7b175b273b253b3827341534187214390b5a9b974b983b2739863b38263529832b5327532b432813297419541734154319231423140317321439095402130
private theorem box22604_0_gram10_checked : box22604_0_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box22604_0_gram10_run (by decide +kernel)

private def box22604_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram9_right.bind (run row22604Orientation.signs 10 0x75baa795b573b382826195317321532121307320))).map Grid.toRows)
private def box22604_0_gram11_run0 : Option (Grid 12) := box22604_0_gram11_run0Rows.map Grid.ofRows
private theorem box22604_0_gram11_run0_eq : (box22604_0_gram9_right.bind (run row22604Orientation.signs 10 0x75baa795b573b382826195317321532121307320)) = box22604_0_gram11_run0 := by decide +kernel

private theorem box22604_0_gram11_run : box22604_0_gram9_right.bind (run row22604Orientation.signs 10 0x75baa795b573b382826195317321532121307320) = box22604_0_gram11_run0 :=
  box22604_0_gram11_run0_eq

def box22604_0_gram11 : Tree 12 := .close 10 0x75baa795b573b382826195317321532121307320
private theorem box22604_0_gram11_checked : box22604_0_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_0_gram11_run (by decide +kernel)

def box22604_0_gram9 : Tree 12 := .split 46 0x5471403150214390b2877194709442532153b382547187619741954153415431403187214390b28771949741403187214390719461749764813254718761974140316490439071946174976461932153534140316490639043909130 2 3 (19670443540298) box22604_0_gram10 box22604_0_gram11
private theorem box22604_0_gram9_checked : box22604_0_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box22604_0_gram9_run box22604_0_gram9_left_eq box22604_0_gram9_right_eq box22604_0_gram10_checked box22604_0_gram11_checked

private def box22604_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram8_right.bind (run row22604Orientation.signs 32 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a2757194215387328432547197419541534154315031403187214390a79573957194215354719741954173415341543140319830719461749764986343919741649063909130))).map Grid.toRows)
private def box22604_0_gram12_run0 : Option (Grid 12) := box22604_0_gram12_run0Rows.map Grid.ofRows
private theorem box22604_0_gram12_run0_eq : (box22604_0_gram8_right.bind (run row22604Orientation.signs 32 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a2757194215387328432547197419541534154315031403187214390a79573957194215354719741954173415341543140319830719461749764986343919741649063909130)) = box22604_0_gram12_run0 := by decide +kernel

private def box22604_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram12_run0.bind (run row22604Orientation.signs 32 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a27571942153))).map Grid.toRows)
private def box22604_0_gram12_run32 : Option (Grid 12) := box22604_0_gram12_run32Rows.map Grid.ofRows
private theorem box22604_0_gram12_run32_eq : (box22604_0_gram12_run0.bind (run row22604Orientation.signs 32 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a27571942153)) = box22604_0_gram12_run32 := by decide +kernel

private def box22604_0_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram12_run32.bind (run row22604Orientation.signs 31 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b43254718461405197419541))).map Grid.toRows)
private def box22604_0_gram12_run64 : Option (Grid 12) := box22604_0_gram12_run64Rows.map Grid.ofRows
private theorem box22604_0_gram12_run64_eq : (box22604_0_gram12_run32.bind (run row22604Orientation.signs 31 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b43254718461405197419541)) = box22604_0_gram12_run64 := by decide +kernel

private theorem box22604_0_gram12_run : box22604_0_gram8_right.bind (run row22604Orientation.signs 95 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a2757194215387328432547197419541534154315031403187214390a79573957194215354719741954173415341543140319830719461749764986343919741649063909130) = box22604_0_gram12_run64 :=
  run_from_eq row22604Orientation.signs 32 63 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a2757194215387328432547197419541534154315031403187214390a79573957194215354719741954173415341543140319830719461749764986343919741649063909130 box22604_0_gram12_run0_eq (run_from_eq row22604Orientation.signs 32 31 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a27571942153 box22604_0_gram12_run32_eq (box22604_0_gram12_run64_eq))

def box22604_0_gram12 : Tree 12 := .close 95 0xb395b385b975b573b953b3825382b342b432974195415431439085bab5a973957194b974a864b983b573b273b3829832b532b4325471846140519741954153415431923142315031a49043907395a09571946193b27342532153b3826352a0528132547140519741954153415431503143906540b2877395a2757194215387328432547197419541534154315031403187214390a79573957194215354719741954173415341543140319830719461749764986343919741649063909130
private theorem box22604_0_gram12_checked : box22604_0_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box22604_0_gram12_run (by decide +kernel)

def box22604_0_gram8 : Tree 12 := .split 16 0x7194635254719741719443519741654071945471974171948532803297412130 0 9 (49776297212516) box22604_0_gram9 box22604_0_gram12
private theorem box22604_0_gram8_checked : box22604_0_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box22604_0_gram8_run box22604_0_gram8_left_eq box22604_0_gram8_right_eq box22604_0_gram9_checked box22604_0_gram12_checked

private def box22604_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram7_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_0_gram13_run0 : Option (Grid 12) := box22604_0_gram13_run0Rows.map Grid.ofRows
private theorem box22604_0_gram13_run0_eq : (box22604_0_gram7_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_0_gram13_run0 := by decide +kernel

private theorem box22604_0_gram13_run : box22604_0_gram7_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_0_gram13_run0 :=
  box22604_0_gram13_run0_eq

def box22604_0_gram13 : Tree 12 := .close 2 0x50212130
private theorem box22604_0_gram13_checked : box22604_0_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_0_gram13_run (by decide +kernel)

def box22604_0_gram7 : Tree 12 := .split 9 0x719497417194439191308496976464909140 2 3 (25731009006687) box22604_0_gram8 box22604_0_gram13
private theorem box22604_0_gram7_checked : box22604_0_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_0_gram7_run box22604_0_gram7_left_eq box22604_0_gram7_right_eq box22604_0_gram8_checked box22604_0_gram13_checked

def box22604_0_gram1 : Tree 12 := .split 0 0x0 0 9 (37720824166314) box22604_0_gram2 box22604_0_gram7
private theorem box22604_0_gram1_checked : box22604_0_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_0_gram1_run box22604_0_gram1_left_eq box22604_0_gram1_right_eq box22604_0_gram2_checked box22604_0_gram7_checked

private def box22604_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_0_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_0_gram14_run0 : Option (Grid 12) := box22604_0_gram14_run0Rows.map Grid.ofRows
private theorem box22604_0_gram14_run0_eq : (box22604_0_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_0_gram14_run0 := by decide +kernel

private theorem box22604_0_gram14_run : box22604_0_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_0_gram14_run0 :=
  box22604_0_gram14_run0_eq

def box22604_0_gram14 : Tree 12 := .close 1 0x3120
private theorem box22604_0_gram14_checked : box22604_0_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_0_gram14_run (by decide +kernel)

def box22604_0_gram0 : Tree 12 := .split 13 0x2153a052502121303210a4967154215373518531649032802130 2 3 (37852139939464) box22604_0_gram1 box22604_0_gram14
private theorem box22604_0_gram0_checked : box22604_0_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_0_start = true :=
  Tree.checkToFrom_split_eq box22604_0_gram0_run box22604_0_gram0_left_eq box22604_0_gram0_right_eq box22604_0_gram1_checked box22604_0_gram14_checked

def box22604_0 : CoherenceTree 12 := .box box22604_0_gram0

theorem box22604_0_checked : box22604_0.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box22604_0_gram0)
    box22604_0_start_eq box22604_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
