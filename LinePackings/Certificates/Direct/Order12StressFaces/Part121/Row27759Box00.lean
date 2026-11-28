module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27759_0_start : Option (Grid 12) := box27759_0_startRows.map Grid.ofRows
private theorem box27759_0_start_eq : (some (angleStart row27759Pattern row27759Cuts (203787883138514, 204157319045446))) = box27759_0_start := by decide +kernel

private theorem box27759_0_gram0_run : box27759_0_start.bind (run row27759Orientation.signs 0 0x0) = box27759_0_start :=
  run_from_zero row27759Orientation.signs 0 box27759_0_start

private def box27759_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_start 0 0 8 9 (111320701832466) false).map Grid.toRows)
private def box27759_0_gram0_left : Option (Grid 12) := box27759_0_gram0_leftRows.map Grid.ofRows
private theorem box27759_0_gram0_left_eq : splitChild? row27759Orientation.signs box27759_0_start 0 0 8 9 (111320701832466) false = box27759_0_gram0_left := by decide +kernel

private def box27759_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_start 0 0 8 9 (111320701832466) true).map Grid.toRows)
private def box27759_0_gram0_right : Option (Grid 12) := box27759_0_gram0_rightRows.map Grid.ofRows
private theorem box27759_0_gram0_right_eq : splitChild? row27759Orientation.signs box27759_0_start 0 0 8 9 (111320701832466) true = box27759_0_gram0_right := by decide +kernel

private def box27759_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183))).map Grid.toRows)
private def box27759_0_gram1_run0 : Option (Grid 12) := box27759_0_gram1_run0Rows.map Grid.ofRows
private theorem box27759_0_gram1_run0_eq : (box27759_0_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183)) = box27759_0_gram1_run0 := by decide +kernel

private theorem box27759_0_gram1_run : box27759_0_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183) = box27759_0_gram1_run0 :=
  box27759_0_gram1_run0_eq

private def box27759_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram1_run0 0 0 1 9 (137747478888117) false).map Grid.toRows)
private def box27759_0_gram1_left : Option (Grid 12) := box27759_0_gram1_leftRows.map Grid.ofRows
private theorem box27759_0_gram1_left_eq : splitChild? row27759Orientation.signs box27759_0_gram1_run0 0 0 1 9 (137747478888117) false = box27759_0_gram1_left := by decide +kernel

private def box27759_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram1_run0 0 0 1 9 (137747478888117) true).map Grid.toRows)
private def box27759_0_gram1_right : Option (Grid 12) := box27759_0_gram1_rightRows.map Grid.ofRows
private theorem box27759_0_gram1_right_eq : splitChild? row27759Orientation.signs box27759_0_gram1_run0 0 0 1 9 (137747478888117) true = box27759_0_gram1_right := by decide +kernel

private def box27759_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram1_left.bind (run row27759Orientation.signs 8 0xb490b4938193b0839053439180915091))).map Grid.toRows)
private def box27759_0_gram2_run0 : Option (Grid 12) := box27759_0_gram2_run0Rows.map Grid.ofRows
private theorem box27759_0_gram2_run0_eq : (box27759_0_gram1_left.bind (run row27759Orientation.signs 8 0xb490b4938193b0839053439180915091)) = box27759_0_gram2_run0 := by decide +kernel

private theorem box27759_0_gram2_run : box27759_0_gram1_left.bind (run row27759Orientation.signs 8 0xb490b4938193b0839053439180915091) = box27759_0_gram2_run0 :=
  box27759_0_gram2_run0_eq

private def box27759_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram2_run0 0 0 8 9 (68649914107136) false).map Grid.toRows)
private def box27759_0_gram2_left : Option (Grid 12) := box27759_0_gram2_leftRows.map Grid.ofRows
private theorem box27759_0_gram2_left_eq : splitChild? row27759Orientation.signs box27759_0_gram2_run0 0 0 8 9 (68649914107136) false = box27759_0_gram2_left := by decide +kernel

private def box27759_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram2_run0 0 0 8 9 (68649914107136) true).map Grid.toRows)
private def box27759_0_gram2_right : Option (Grid 12) := box27759_0_gram2_rightRows.map Grid.ofRows
private theorem box27759_0_gram2_right_eq : splitChild? row27759Orientation.signs box27759_0_gram2_run0 0 0 8 9 (68649914107136) true = box27759_0_gram2_right := by decide +kernel

private def box27759_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram2_left.bind (run row27759Orientation.signs 16 0xa495a4858593a95384b18591849195415341983143b9b398b198b19381939183))).map Grid.toRows)
private def box27759_0_gram3_run0 : Option (Grid 12) := box27759_0_gram3_run0Rows.map Grid.ofRows
private theorem box27759_0_gram3_run0_eq : (box27759_0_gram2_left.bind (run row27759Orientation.signs 16 0xa495a4858593a95384b18591849195415341983143b9b398b198b19381939183)) = box27759_0_gram3_run0 := by decide +kernel

private theorem box27759_0_gram3_run : box27759_0_gram2_left.bind (run row27759Orientation.signs 16 0xa495a4858593a95384b18591849195415341983143b9b398b198b19381939183) = box27759_0_gram3_run0 :=
  box27759_0_gram3_run0_eq

def box27759_0_gram3 : Tree 12 := .close 16 0xa495a4858593a95384b18591849195415341983143b9b398b198b19381939183
private theorem box27759_0_gram3_checked : box27759_0_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram3_run (by decide +kernel)

private theorem box27759_0_gram4_run : box27759_0_gram2_right.bind (run row27759Orientation.signs 0 0x0) = box27759_0_gram2_right :=
  run_from_zero row27759Orientation.signs 0 box27759_0_gram2_right

private def box27759_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram2_right 0 0 1 9 (104542558809452) false).map Grid.toRows)
private def box27759_0_gram4_left : Option (Grid 12) := box27759_0_gram4_leftRows.map Grid.ofRows
private theorem box27759_0_gram4_left_eq : splitChild? row27759Orientation.signs box27759_0_gram2_right 0 0 1 9 (104542558809452) false = box27759_0_gram4_left := by decide +kernel

private def box27759_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram2_right 0 0 1 9 (104542558809452) true).map Grid.toRows)
private def box27759_0_gram4_right : Option (Grid 12) := box27759_0_gram4_rightRows.map Grid.ofRows
private theorem box27759_0_gram4_right_eq : splitChild? row27759Orientation.signs box27759_0_gram2_right 0 0 1 9 (104542558809452) true = box27759_0_gram4_right := by decide +kernel

private def box27759_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541))).map Grid.toRows)
private def box27759_0_gram5_run0 : Option (Grid 12) := box27759_0_gram5_run0Rows.map Grid.ofRows
private theorem box27759_0_gram5_run0_eq : (box27759_0_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541)) = box27759_0_gram5_run0 := by decide +kernel

private theorem box27759_0_gram5_run : box27759_0_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541) = box27759_0_gram5_run0 :=
  box27759_0_gram5_run0_eq

def box27759_0_gram5 : Tree 12 := .close 12 0x50b9b5a88593b083ba739053859173918091509197419541
private theorem box27759_0_gram5_checked : box27759_0_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram5_run (by decide +kernel)

private def box27759_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram4_right.bind (run row27759Orientation.signs 10 0xba828271719497b4b49053414031439195419031))).map Grid.toRows)
private def box27759_0_gram6_run0 : Option (Grid 12) := box27759_0_gram6_run0Rows.map Grid.ofRows
private theorem box27759_0_gram6_run0_eq : (box27759_0_gram4_right.bind (run row27759Orientation.signs 10 0xba828271719497b4b49053414031439195419031)) = box27759_0_gram6_run0 := by decide +kernel

private theorem box27759_0_gram6_run : box27759_0_gram4_right.bind (run row27759Orientation.signs 10 0xba828271719497b4b49053414031439195419031) = box27759_0_gram6_run0 :=
  box27759_0_gram6_run0_eq

private def box27759_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram6_run0 0 0 8 9 (89985307969801) false).map Grid.toRows)
private def box27759_0_gram6_left : Option (Grid 12) := box27759_0_gram6_leftRows.map Grid.ofRows
private theorem box27759_0_gram6_left_eq : splitChild? row27759Orientation.signs box27759_0_gram6_run0 0 0 8 9 (89985307969801) false = box27759_0_gram6_left := by decide +kernel

private def box27759_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram6_run0 0 0 8 9 (89985307969801) true).map Grid.toRows)
private def box27759_0_gram6_right : Option (Grid 12) := box27759_0_gram6_rightRows.map Grid.ofRows
private theorem box27759_0_gram6_right_eq : splitChild? row27759Orientation.signs box27759_0_gram6_run0 0 0 8 9 (89985307969801) true = box27759_0_gram6_right := by decide +kernel

private def box27759_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram6_left.bind (run row27759Orientation.signs 8 0xa954a953a453a48585938493a9838490))).map Grid.toRows)
private def box27759_0_gram7_run0 : Option (Grid 12) := box27759_0_gram7_run0Rows.map Grid.ofRows
private theorem box27759_0_gram7_run0_eq : (box27759_0_gram6_left.bind (run row27759Orientation.signs 8 0xa954a953a453a48585938493a9838490)) = box27759_0_gram7_run0 := by decide +kernel

private theorem box27759_0_gram7_run : box27759_0_gram6_left.bind (run row27759Orientation.signs 8 0xa954a953a453a48585938493a9838490) = box27759_0_gram7_run0 :=
  box27759_0_gram7_run0_eq

def box27759_0_gram7 : Tree 12 := .close 8 0xa954a953a453a48585938493a9838490
private theorem box27759_0_gram7_checked : box27759_0_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram7_run (by decide +kernel)

private def box27759_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram6_right.bind (run row27759Orientation.signs 20 0xb054b4a3ba93b593b083a953a453ba43435153415031b49053b943b9b5a8b398b098a48585938493))).map Grid.toRows)
private def box27759_0_gram8_run0 : Option (Grid 12) := box27759_0_gram8_run0Rows.map Grid.ofRows
private theorem box27759_0_gram8_run0_eq : (box27759_0_gram6_right.bind (run row27759Orientation.signs 20 0xb054b4a3ba93b593b083a953a453ba43435153415031b49053b943b9b5a8b398b098a48585938493)) = box27759_0_gram8_run0 := by decide +kernel

private theorem box27759_0_gram8_run : box27759_0_gram6_right.bind (run row27759Orientation.signs 20 0xb054b4a3ba93b593b083a953a453ba43435153415031b49053b943b9b5a8b398b098a48585938493) = box27759_0_gram8_run0 :=
  box27759_0_gram8_run0_eq

def box27759_0_gram8 : Tree 12 := .close 20 0xb054b4a3ba93b593b083a953a453ba43435153415031b49053b943b9b5a8b398b098a48585938493
private theorem box27759_0_gram8_checked : box27759_0_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27759_0_gram8_run (by decide +kernel)

def box27759_0_gram6 : Tree 12 := .split 10 0xba828271719497b4b49053414031439195419031 8 9 (89985307969801) box27759_0_gram7 box27759_0_gram8
private theorem box27759_0_gram6_checked : box27759_0_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram6_run box27759_0_gram6_left_eq box27759_0_gram6_right_eq box27759_0_gram7_checked box27759_0_gram8_checked

def box27759_0_gram4 : Tree 12 := .split 0 0x0 1 9 (104542558809452) box27759_0_gram5 box27759_0_gram6
private theorem box27759_0_gram4_checked : box27759_0_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram4_run box27759_0_gram4_left_eq box27759_0_gram4_right_eq box27759_0_gram5_checked box27759_0_gram6_checked

def box27759_0_gram2 : Tree 12 := .split 8 0xb490b4938193b0839053439180915091 8 9 (68649914107136) box27759_0_gram3 box27759_0_gram4
private theorem box27759_0_gram2_checked : box27759_0_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_0_gram2_run box27759_0_gram2_left_eq box27759_0_gram2_right_eq box27759_0_gram3_checked box27759_0_gram4_checked

private theorem box27759_0_gram9_run : box27759_0_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_0_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_0_gram1_right

private def box27759_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram1_right 0 0 8 9 (64902393225976) false).map Grid.toRows)
private def box27759_0_gram9_left : Option (Grid 12) := box27759_0_gram9_leftRows.map Grid.ofRows
private theorem box27759_0_gram9_left_eq : splitChild? row27759Orientation.signs box27759_0_gram1_right 0 0 8 9 (64902393225976) false = box27759_0_gram9_left := by decide +kernel

private def box27759_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram1_right 0 0 8 9 (64902393225976) true).map Grid.toRows)
private def box27759_0_gram9_right : Option (Grid 12) := box27759_0_gram9_rightRows.map Grid.ofRows
private theorem box27759_0_gram9_right_eq : splitChild? row27759Orientation.signs box27759_0_gram1_right 0 0 8 9 (64902393225976) true = box27759_0_gram9_right := by decide +kernel

private def box27759_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram9_left.bind (run row27759Orientation.signs 13 0xa453534143b9b39843a5a49598b3a953b490b398b0988093a983))).map Grid.toRows)
private def box27759_0_gram10_run0 : Option (Grid 12) := box27759_0_gram10_run0Rows.map Grid.ofRows
private theorem box27759_0_gram10_run0_eq : (box27759_0_gram9_left.bind (run row27759Orientation.signs 13 0xa453534143b9b39843a5a49598b3a953b490b398b0988093a983)) = box27759_0_gram10_run0 := by decide +kernel

private theorem box27759_0_gram10_run : box27759_0_gram9_left.bind (run row27759Orientation.signs 13 0xa453534143b9b39843a5a49598b3a953b490b398b0988093a983) = box27759_0_gram10_run0 :=
  box27759_0_gram10_run0_eq

def box27759_0_gram10 : Tree 12 := .close 13 0xa453534143b9b39843a5a49598b3a953b490b398b0988093a983
private theorem box27759_0_gram10_checked : box27759_0_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram10_run (by decide +kernel)

private def box27759_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram9_right.bind (run row27759Orientation.signs 2 0xb471b193))).map Grid.toRows)
private def box27759_0_gram11_run0 : Option (Grid 12) := box27759_0_gram11_run0Rows.map Grid.ofRows
private theorem box27759_0_gram11_run0_eq : (box27759_0_gram9_right.bind (run row27759Orientation.signs 2 0xb471b193)) = box27759_0_gram11_run0 := by decide +kernel

private theorem box27759_0_gram11_run : box27759_0_gram9_right.bind (run row27759Orientation.signs 2 0xb471b193) = box27759_0_gram11_run0 :=
  box27759_0_gram11_run0_eq

private def box27759_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram11_run0 0 0 1 9 (170952398966781) false).map Grid.toRows)
private def box27759_0_gram11_left : Option (Grid 12) := box27759_0_gram11_leftRows.map Grid.ofRows
private theorem box27759_0_gram11_left_eq : splitChild? row27759Orientation.signs box27759_0_gram11_run0 0 0 1 9 (170952398966781) false = box27759_0_gram11_left := by decide +kernel

private def box27759_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram11_run0 0 0 1 9 (170952398966781) true).map Grid.toRows)
private def box27759_0_gram11_right : Option (Grid 12) := box27759_0_gram11_rightRows.map Grid.ofRows
private theorem box27759_0_gram11_right_eq : splitChild? row27759Orientation.signs box27759_0_gram11_run0 0 0 1 9 (170952398966781) true = box27759_0_gram11_right := by decide +kernel

private def box27759_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram11_left.bind (run row27759Orientation.signs 9 0x40315341b083849181938093439195419031))).map Grid.toRows)
private def box27759_0_gram12_run0 : Option (Grid 12) := box27759_0_gram12_run0Rows.map Grid.ofRows
private theorem box27759_0_gram12_run0_eq : (box27759_0_gram11_left.bind (run row27759Orientation.signs 9 0x40315341b083849181938093439195419031)) = box27759_0_gram12_run0 := by decide +kernel

private theorem box27759_0_gram12_run : box27759_0_gram11_left.bind (run row27759Orientation.signs 9 0x40315341b083849181938093439195419031) = box27759_0_gram12_run0 :=
  box27759_0_gram12_run0_eq

private def box27759_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram12_run0 0 0 8 9 (88111547529221) false).map Grid.toRows)
private def box27759_0_gram12_left : Option (Grid 12) := box27759_0_gram12_leftRows.map Grid.ofRows
private theorem box27759_0_gram12_left_eq : splitChild? row27759Orientation.signs box27759_0_gram12_run0 0 0 8 9 (88111547529221) false = box27759_0_gram12_left := by decide +kernel

private def box27759_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram12_run0 0 0 8 9 (88111547529221) true).map Grid.toRows)
private def box27759_0_gram12_right : Option (Grid 12) := box27759_0_gram12_rightRows.map Grid.ofRows
private theorem box27759_0_gram12_right_eq : splitChild? row27759Orientation.signs box27759_0_gram12_run0 0 0 8 9 (88111547529221) true = box27759_0_gram12_right := by decide +kernel

private def box27759_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983))).map Grid.toRows)
private def box27759_0_gram13_run0 : Option (Grid 12) := box27759_0_gram13_run0Rows.map Grid.ofRows
private theorem box27759_0_gram13_run0_eq : (box27759_0_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983)) = box27759_0_gram13_run0 := by decide +kernel

private theorem box27759_0_gram13_run : box27759_0_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983) = box27759_0_gram13_run0 :=
  box27759_0_gram13_run0_eq

def box27759_0_gram13 : Tree 12 := .close 5 0x41a5a495a195a953a983
private theorem box27759_0_gram13_checked : box27759_0_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram13_run (by decide +kernel)

private def box27759_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram12_right.bind (run row27759Orientation.signs 9 0x53b9b5a8ba43b490b398b098a48585938490))).map Grid.toRows)
private def box27759_0_gram14_run0 : Option (Grid 12) := box27759_0_gram14_run0Rows.map Grid.ofRows
private theorem box27759_0_gram14_run0_eq : (box27759_0_gram12_right.bind (run row27759Orientation.signs 9 0x53b9b5a8ba43b490b398b098a48585938490)) = box27759_0_gram14_run0 := by decide +kernel

private theorem box27759_0_gram14_run : box27759_0_gram12_right.bind (run row27759Orientation.signs 9 0x53b9b5a8ba43b490b398b098a48585938490) = box27759_0_gram14_run0 :=
  box27759_0_gram14_run0_eq

def box27759_0_gram14 : Tree 12 := .close 9 0x53b9b5a8ba43b490b398b098a48585938490
private theorem box27759_0_gram14_checked : box27759_0_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_0_gram14_run (by decide +kernel)

def box27759_0_gram12 : Tree 12 := .split 9 0x40315341b083849181938093439195419031 8 9 (88111547529221) box27759_0_gram13 box27759_0_gram14
private theorem box27759_0_gram12_checked : box27759_0_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_0_gram12_run box27759_0_gram12_left_eq box27759_0_gram12_right_eq box27759_0_gram13_checked box27759_0_gram14_checked

private def box27759_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram11_right.bind (run row27759Orientation.signs 3 0x439543919031))).map Grid.toRows)
private def box27759_0_gram15_run0 : Option (Grid 12) := box27759_0_gram15_run0Rows.map Grid.ofRows
private theorem box27759_0_gram15_run0_eq : (box27759_0_gram11_right.bind (run row27759Orientation.signs 3 0x439543919031)) = box27759_0_gram15_run0 := by decide +kernel

private theorem box27759_0_gram15_run : box27759_0_gram11_right.bind (run row27759Orientation.signs 3 0x439543919031) = box27759_0_gram15_run0 :=
  box27759_0_gram15_run0_eq

private def box27759_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram15_run0 0 0 8 9 (88111547529221) false).map Grid.toRows)
private def box27759_0_gram15_left : Option (Grid 12) := box27759_0_gram15_leftRows.map Grid.ofRows
private theorem box27759_0_gram15_left_eq : splitChild? row27759Orientation.signs box27759_0_gram15_run0 0 0 8 9 (88111547529221) false = box27759_0_gram15_left := by decide +kernel

private def box27759_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram15_run0 0 0 8 9 (88111547529221) true).map Grid.toRows)
private def box27759_0_gram15_right : Option (Grid 12) := box27759_0_gram15_rightRows.map Grid.ofRows
private theorem box27759_0_gram15_right_eq : splitChild? row27759Orientation.signs box27759_0_gram15_run0 0 0 8 9 (88111547529221) true = box27759_0_gram15_right := by decide +kernel

private def box27759_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram15_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983))).map Grid.toRows)
private def box27759_0_gram16_run0 : Option (Grid 12) := box27759_0_gram16_run0Rows.map Grid.ofRows
private theorem box27759_0_gram16_run0_eq : (box27759_0_gram15_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983)) = box27759_0_gram16_run0 := by decide +kernel

private theorem box27759_0_gram16_run : box27759_0_gram15_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983) = box27759_0_gram16_run0 :=
  box27759_0_gram16_run0_eq

def box27759_0_gram16 : Tree 12 := .close 5 0x41a5a495a195a953a983
private theorem box27759_0_gram16_checked : box27759_0_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram16_run (by decide +kernel)

private def box27759_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram15_right.bind (run row27759Orientation.signs 14 0x40a9a9b8a098a954a453ba43a451a051b490a183b083b39881938093))).map Grid.toRows)
private def box27759_0_gram17_run0 : Option (Grid 12) := box27759_0_gram17_run0Rows.map Grid.ofRows
private theorem box27759_0_gram17_run0_eq : (box27759_0_gram15_right.bind (run row27759Orientation.signs 14 0x40a9a9b8a098a954a453ba43a451a051b490a183b083b39881938093)) = box27759_0_gram17_run0 := by decide +kernel

private theorem box27759_0_gram17_run : box27759_0_gram15_right.bind (run row27759Orientation.signs 14 0x40a9a9b8a098a954a453ba43a451a051b490a183b083b39881938093) = box27759_0_gram17_run0 :=
  box27759_0_gram17_run0_eq

def box27759_0_gram17 : Tree 12 := .close 14 0x40a9a9b8a098a954a453ba43a451a051b490a183b083b39881938093
private theorem box27759_0_gram17_checked : box27759_0_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27759_0_gram17_run (by decide +kernel)

def box27759_0_gram15 : Tree 12 := .split 3 0x439543919031 8 9 (88111547529221) box27759_0_gram16 box27759_0_gram17
private theorem box27759_0_gram15_checked : box27759_0_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram15_run box27759_0_gram15_left_eq box27759_0_gram15_right_eq box27759_0_gram16_checked box27759_0_gram17_checked

def box27759_0_gram11 : Tree 12 := .split 2 0xb471b193 1 9 (170952398966781) box27759_0_gram12 box27759_0_gram15
private theorem box27759_0_gram11_checked : box27759_0_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram11_run box27759_0_gram11_left_eq box27759_0_gram11_right_eq box27759_0_gram12_checked box27759_0_gram15_checked

def box27759_0_gram9 : Tree 12 := .split 0 0x0 8 9 (64902393225976) box27759_0_gram10 box27759_0_gram11
private theorem box27759_0_gram9_checked : box27759_0_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram9_run box27759_0_gram9_left_eq box27759_0_gram9_right_eq box27759_0_gram10_checked box27759_0_gram11_checked

def box27759_0_gram1 : Tree 12 := .split 5 0xb083b3988093a9839183 1 9 (137747478888117) box27759_0_gram2 box27759_0_gram9
private theorem box27759_0_gram1_checked : box27759_0_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_0_gram1_run box27759_0_gram1_left_eq box27759_0_gram1_right_eq box27759_0_gram2_checked box27759_0_gram9_checked

private theorem box27759_0_gram18_run : box27759_0_gram0_right.bind (run row27759Orientation.signs 0 0x0) = box27759_0_gram0_right :=
  run_from_zero row27759Orientation.signs 0 box27759_0_gram0_right

private def box27759_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram0_right 0 0 1 9 (125533395732319) false).map Grid.toRows)
private def box27759_0_gram18_left : Option (Grid 12) := box27759_0_gram18_leftRows.map Grid.ofRows
private theorem box27759_0_gram18_left_eq : splitChild? row27759Orientation.signs box27759_0_gram0_right 0 0 1 9 (125533395732319) false = box27759_0_gram18_left := by decide +kernel

private def box27759_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram0_right 0 0 1 9 (125533395732319) true).map Grid.toRows)
private def box27759_0_gram18_right : Option (Grid 12) := box27759_0_gram18_rightRows.map Grid.ofRows
private theorem box27759_0_gram18_right_eq : splitChild? row27759Orientation.signs box27759_0_gram0_right 0 0 1 9 (125533395732319) true = box27759_0_gram18_right := by decide +kernel

private def box27759_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram18_left.bind (run row27759Orientation.signs 6 0x4391917497b4b38443919841))).map Grid.toRows)
private def box27759_0_gram19_run0 : Option (Grid 12) := box27759_0_gram19_run0Rows.map Grid.ofRows
private theorem box27759_0_gram19_run0_eq : (box27759_0_gram18_left.bind (run row27759Orientation.signs 6 0x4391917497b4b38443919841)) = box27759_0_gram19_run0 := by decide +kernel

private theorem box27759_0_gram19_run : box27759_0_gram18_left.bind (run row27759Orientation.signs 6 0x4391917497b4b38443919841) = box27759_0_gram19_run0 :=
  box27759_0_gram19_run0_eq

private def box27759_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram19_run0 0 0 8 9 (154861031168499) false).map Grid.toRows)
private def box27759_0_gram19_left : Option (Grid 12) := box27759_0_gram19_leftRows.map Grid.ofRows
private theorem box27759_0_gram19_left_eq : splitChild? row27759Orientation.signs box27759_0_gram19_run0 0 0 8 9 (154861031168499) false = box27759_0_gram19_left := by decide +kernel

private def box27759_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram19_run0 0 0 8 9 (154861031168499) true).map Grid.toRows)
private def box27759_0_gram19_right : Option (Grid 12) := box27759_0_gram19_rightRows.map Grid.ofRows
private theorem box27759_0_gram19_right_eq : splitChild? row27759Orientation.signs box27759_0_gram19_run0 0 0 8 9 (154861031168499) true = box27759_0_gram19_right := by decide +kernel

private def box27759_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram19_left.bind (run row27759Orientation.signs 14 0xa48591748593954097b4849390535091b581b481b398b1988593b193))).map Grid.toRows)
private def box27759_0_gram20_run0 : Option (Grid 12) := box27759_0_gram20_run0Rows.map Grid.ofRows
private theorem box27759_0_gram20_run0_eq : (box27759_0_gram19_left.bind (run row27759Orientation.signs 14 0xa48591748593954097b4849390535091b581b481b398b1988593b193)) = box27759_0_gram20_run0 := by decide +kernel

private theorem box27759_0_gram20_run : box27759_0_gram19_left.bind (run row27759Orientation.signs 14 0xa48591748593954097b4849390535091b581b481b398b1988593b193) = box27759_0_gram20_run0 :=
  box27759_0_gram20_run0_eq

private def box27759_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram20_run0 0 0 1 9 (87810314387606) false).map Grid.toRows)
private def box27759_0_gram20_left : Option (Grid 12) := box27759_0_gram20_leftRows.map Grid.ofRows
private theorem box27759_0_gram20_left_eq : splitChild? row27759Orientation.signs box27759_0_gram20_run0 0 0 1 9 (87810314387606) false = box27759_0_gram20_left := by decide +kernel

private def box27759_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram20_run0 0 0 1 9 (87810314387606) true).map Grid.toRows)
private def box27759_0_gram20_right : Option (Grid 12) := box27759_0_gram20_rightRows.map Grid.ofRows
private theorem box27759_0_gram20_right_eq : splitChild? row27759Orientation.signs box27759_0_gram20_run0 0 0 1 9 (87810314387606) true = box27759_0_gram20_right := by decide +kernel

private def box27759_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram20_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391))).map Grid.toRows)
private def box27759_0_gram21_run0 : Option (Grid 12) := box27759_0_gram21_run0Rows.map Grid.ofRows
private theorem box27759_0_gram21_run0_eq : (box27759_0_gram20_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391)) = box27759_0_gram21_run0 := by decide +kernel

private theorem box27759_0_gram21_run : box27759_0_gram20_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391) = box27759_0_gram21_run0 :=
  box27759_0_gram21_run0_eq

def box27759_0_gram21 : Tree 12 := .close 5 0x41a5a1848493a4834391
private theorem box27759_0_gram21_checked : box27759_0_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram21_run (by decide +kernel)

private def box27759_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram20_right.bind (run row27759Orientation.signs 20 0xa493a953a453954053b9a9b8b5a8a485a9548593ba73905373415341403195409053439150919541))).map Grid.toRows)
private def box27759_0_gram22_run0 : Option (Grid 12) := box27759_0_gram22_run0Rows.map Grid.ofRows
private theorem box27759_0_gram22_run0_eq : (box27759_0_gram20_right.bind (run row27759Orientation.signs 20 0xa493a953a453954053b9a9b8b5a8a485a9548593ba73905373415341403195409053439150919541)) = box27759_0_gram22_run0 := by decide +kernel

private theorem box27759_0_gram22_run : box27759_0_gram20_right.bind (run row27759Orientation.signs 20 0xa493a953a453954053b9a9b8b5a8a485a9548593ba73905373415341403195409053439150919541) = box27759_0_gram22_run0 :=
  box27759_0_gram22_run0_eq

def box27759_0_gram22 : Tree 12 := .close 20 0xa493a953a453954053b9a9b8b5a8a485a9548593ba73905373415341403195409053439150919541
private theorem box27759_0_gram22_checked : box27759_0_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box27759_0_gram22_run (by decide +kernel)

def box27759_0_gram20 : Tree 12 := .split 14 0xa48591748593954097b4849390535091b581b481b398b1988593b193 1 9 (87810314387606) box27759_0_gram21 box27759_0_gram22
private theorem box27759_0_gram20_checked : box27759_0_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box27759_0_gram20_run box27759_0_gram20_left_eq box27759_0_gram20_right_eq box27759_0_gram21_checked box27759_0_gram22_checked

private def box27759_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram19_right.bind (run row27759Orientation.signs 23 0xb5a8b597b5938593ba737391b781b581974195417541534197b843b8b398b197719497847584918485938493b193))).map Grid.toRows)
private def box27759_0_gram23_run0 : Option (Grid 12) := box27759_0_gram23_run0Rows.map Grid.ofRows
private theorem box27759_0_gram23_run0_eq : (box27759_0_gram19_right.bind (run row27759Orientation.signs 23 0xb5a8b597b5938593ba737391b781b581974195417541534197b843b8b398b197719497847584918485938493b193)) = box27759_0_gram23_run0 := by decide +kernel

private theorem box27759_0_gram23_run : box27759_0_gram19_right.bind (run row27759Orientation.signs 23 0xb5a8b597b5938593ba737391b781b581974195417541534197b843b8b398b197719497847584918485938493b193) = box27759_0_gram23_run0 :=
  box27759_0_gram23_run0_eq

def box27759_0_gram23 : Tree 12 := .close 23 0xb5a8b597b5938593ba737391b781b581974195417541534197b843b8b398b197719497847584918485938493b193
private theorem box27759_0_gram23_checked : box27759_0_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27759_0_gram23_run (by decide +kernel)

def box27759_0_gram19 : Tree 12 := .split 6 0x4391917497b4b38443919841 8 9 (154861031168499) box27759_0_gram20 box27759_0_gram23
private theorem box27759_0_gram19_checked : box27759_0_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27759_0_gram19_run box27759_0_gram19_left_eq box27759_0_gram19_right_eq box27759_0_gram20_checked box27759_0_gram23_checked

private theorem box27759_0_gram24_run : box27759_0_gram18_right.bind (run row27759Orientation.signs 0 0x0) = box27759_0_gram18_right :=
  run_from_zero row27759Orientation.signs 0 box27759_0_gram18_right

private def box27759_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram18_right 0 0 8 9 (157739010438956) false).map Grid.toRows)
private def box27759_0_gram24_left : Option (Grid 12) := box27759_0_gram24_leftRows.map Grid.ofRows
private theorem box27759_0_gram24_left_eq : splitChild? row27759Orientation.signs box27759_0_gram18_right 0 0 8 9 (157739010438956) false = box27759_0_gram24_left := by decide +kernel

private def box27759_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram18_right 0 0 8 9 (157739010438956) true).map Grid.toRows)
private def box27759_0_gram24_right : Option (Grid 12) := box27759_0_gram24_rightRows.map Grid.ofRows
private theorem box27759_0_gram24_right_eq : splitChild? row27759Orientation.signs box27759_0_gram18_right 0 0 8 9 (157739010438956) true = box27759_0_gram24_right := by decide +kernel

private def box27759_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram24_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593))).map Grid.toRows)
private def box27759_0_gram25_run0 : Option (Grid 12) := box27759_0_gram25_run0Rows.map Grid.ofRows
private theorem box27759_0_gram25_run0_eq : (box27759_0_gram24_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593)) = box27759_0_gram25_run0 := by decide +kernel

private theorem box27759_0_gram25_run : box27759_0_gram24_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593) = box27759_0_gram25_run0 :=
  box27759_0_gram25_run0_eq

private def box27759_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram25_run0 0 0 1 9 (164845357388882) false).map Grid.toRows)
private def box27759_0_gram25_left : Option (Grid 12) := box27759_0_gram25_leftRows.map Grid.ofRows
private theorem box27759_0_gram25_left_eq : splitChild? row27759Orientation.signs box27759_0_gram25_run0 0 0 1 9 (164845357388882) false = box27759_0_gram25_left := by decide +kernel

private def box27759_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram25_run0 0 0 1 9 (164845357388882) true).map Grid.toRows)
private def box27759_0_gram25_right : Option (Grid 12) := box27759_0_gram25_rightRows.map Grid.ofRows
private theorem box27759_0_gram25_right_eq : splitChild? row27759Orientation.signs box27759_0_gram25_run0 0 0 1 9 (164845357388882) true = box27759_0_gram25_right := by decide +kernel

private def box27759_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram25_left.bind (run row27759Orientation.signs 18 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a453a4858593b193819343919541))).map Grid.toRows)
private def box27759_0_gram26_run0 : Option (Grid 12) := box27759_0_gram26_run0Rows.map Grid.ofRows
private theorem box27759_0_gram26_run0_eq : (box27759_0_gram25_left.bind (run row27759Orientation.signs 18 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a453a4858593b193819343919541)) = box27759_0_gram26_run0 := by decide +kernel

private theorem box27759_0_gram26_run : box27759_0_gram25_left.bind (run row27759Orientation.signs 18 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a453a4858593b193819343919541) = box27759_0_gram26_run0 :=
  box27759_0_gram26_run0_eq

def box27759_0_gram26 : Tree 12 := .close 18 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a453a4858593b193819343919541
private theorem box27759_0_gram26_checked : box27759_0_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram26_run (by decide +kernel)

private def box27759_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram25_right.bind (run row27759Orientation.signs 11 0xa9b8a953ba71a941b198a954a154b1938193a4534391))).map Grid.toRows)
private def box27759_0_gram27_run0 : Option (Grid 12) := box27759_0_gram27_run0Rows.map Grid.ofRows
private theorem box27759_0_gram27_run0_eq : (box27759_0_gram25_right.bind (run row27759Orientation.signs 11 0xa9b8a953ba71a941b198a954a154b1938193a4534391)) = box27759_0_gram27_run0 := by decide +kernel

private theorem box27759_0_gram27_run : box27759_0_gram25_right.bind (run row27759Orientation.signs 11 0xa9b8a953ba71a941b198a954a154b1938193a4534391) = box27759_0_gram27_run0 :=
  box27759_0_gram27_run0_eq

def box27759_0_gram27 : Tree 12 := .close 11 0xa9b8a953ba71a941b198a954a154b1938193a4534391
private theorem box27759_0_gram27_checked : box27759_0_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27759_0_gram27_run (by decide +kernel)

def box27759_0_gram25 : Tree 12 := .split 5 0xa4858490a9b8b3988593 1 9 (164845357388882) box27759_0_gram26 box27759_0_gram27
private theorem box27759_0_gram25_checked : box27759_0_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27759_0_gram25_run box27759_0_gram25_left_eq box27759_0_gram25_right_eq box27759_0_gram26_checked box27759_0_gram27_checked

private def box27759_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram24_right.bind (run row27759Orientation.signs 5 0x97b8b398a48585938490))).map Grid.toRows)
private def box27759_0_gram28_run0 : Option (Grid 12) := box27759_0_gram28_run0Rows.map Grid.ofRows
private theorem box27759_0_gram28_run0_eq : (box27759_0_gram24_right.bind (run row27759Orientation.signs 5 0x97b8b398a48585938490)) = box27759_0_gram28_run0 := by decide +kernel

private theorem box27759_0_gram28_run : box27759_0_gram24_right.bind (run row27759Orientation.signs 5 0x97b8b398a48585938490) = box27759_0_gram28_run0 :=
  box27759_0_gram28_run0_eq

private def box27759_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram28_run0 0 0 1 9 (164845357388882) false).map Grid.toRows)
private def box27759_0_gram28_left : Option (Grid 12) := box27759_0_gram28_leftRows.map Grid.ofRows
private theorem box27759_0_gram28_left_eq : splitChild? row27759Orientation.signs box27759_0_gram28_run0 0 0 1 9 (164845357388882) false = box27759_0_gram28_left := by decide +kernel

private def box27759_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_0_gram28_run0 0 0 1 9 (164845357388882) true).map Grid.toRows)
private def box27759_0_gram28_right : Option (Grid 12) := box27759_0_gram28_rightRows.map Grid.ofRows
private theorem box27759_0_gram28_right_eq : splitChild? row27759Orientation.signs box27759_0_gram28_run0 0 0 1 9 (164845357388882) true = box27759_0_gram28_right := by decide +kernel

private def box27759_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram28_left.bind (run row27759Orientation.signs 11 0xa9b8a953ba71a941b197a954a154b193a45343919541))).map Grid.toRows)
private def box27759_0_gram29_run0 : Option (Grid 12) := box27759_0_gram29_run0Rows.map Grid.ofRows
private theorem box27759_0_gram29_run0_eq : (box27759_0_gram28_left.bind (run row27759Orientation.signs 11 0xa9b8a953ba71a941b197a954a154b193a45343919541)) = box27759_0_gram29_run0 := by decide +kernel

private theorem box27759_0_gram29_run : box27759_0_gram28_left.bind (run row27759Orientation.signs 11 0xa9b8a953ba71a941b197a954a154b193a45343919541) = box27759_0_gram29_run0 :=
  box27759_0_gram29_run0_eq

def box27759_0_gram29 : Tree 12 := .close 11 0xa9b8a953ba71a941b197a954a154b193a45343919541
private theorem box27759_0_gram29_checked : box27759_0_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27759_0_gram29_run (by decide +kernel)

private def box27759_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_0_gram28_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391))).map Grid.toRows)
private def box27759_0_gram30_run0 : Option (Grid 12) := box27759_0_gram30_run0Rows.map Grid.ofRows
private theorem box27759_0_gram30_run0_eq : (box27759_0_gram28_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391)) = box27759_0_gram30_run0 := by decide +kernel

private theorem box27759_0_gram30_run : box27759_0_gram28_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391) = box27759_0_gram30_run0 :=
  box27759_0_gram30_run0_eq

def box27759_0_gram30 : Tree 12 := .close 10 0x53a9a9b8a953ba71b197a984a154b193a4534391
private theorem box27759_0_gram30_checked : box27759_0_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27759_0_gram30_run (by decide +kernel)

def box27759_0_gram28 : Tree 12 := .split 5 0x97b8b398a48585938490 1 9 (164845357388882) box27759_0_gram29 box27759_0_gram30
private theorem box27759_0_gram28_checked : box27759_0_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram28_run box27759_0_gram28_left_eq box27759_0_gram28_right_eq box27759_0_gram29_checked box27759_0_gram30_checked

def box27759_0_gram24 : Tree 12 := .split 0 0x0 8 9 (157739010438956) box27759_0_gram25 box27759_0_gram28
private theorem box27759_0_gram24_checked : box27759_0_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram24_run box27759_0_gram24_left_eq box27759_0_gram24_right_eq box27759_0_gram25_checked box27759_0_gram28_checked

def box27759_0_gram18 : Tree 12 := .split 0 0x0 1 9 (125533395732319) box27759_0_gram19 box27759_0_gram24
private theorem box27759_0_gram18_checked : box27759_0_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_0_gram18_run box27759_0_gram18_left_eq box27759_0_gram18_right_eq box27759_0_gram19_checked box27759_0_gram24_checked

def box27759_0_gram0 : Tree 12 := .split 0 0x0 8 9 (111320701832466) box27759_0_gram1 box27759_0_gram18
private theorem box27759_0_gram0_checked : box27759_0_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_0_start = true :=
  Tree.checkToFrom_split_eq box27759_0_gram0_run box27759_0_gram0_left_eq box27759_0_gram0_right_eq box27759_0_gram1_checked box27759_0_gram18_checked

def box27759_0 : CoherenceTree 12 := .box box27759_0_gram0

theorem box27759_0_checked : box27759_0.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27759_0_gram0)
    box27759_0_start_eq box27759_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
