module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_3_gram221_run : box36647_3_gram151_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram151_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram151_right

private def box36647_3_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram151_right 0 0 5 6 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram221_left : Option (Grid 11) := box36647_3_gram221_leftRows.map Grid.ofRows
private theorem box36647_3_gram221_left_eq : splitChild? row36647Orientation.signs box36647_3_gram151_right 0 0 5 6 (170209619367749) false = box36647_3_gram221_left := by decide +kernel

private def box36647_3_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram151_right 0 0 5 6 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram221_right : Option (Grid 11) := box36647_3_gram221_rightRows.map Grid.ofRows
private theorem box36647_3_gram221_right_eq : splitChild? row36647Orientation.signs box36647_3_gram151_right 0 0 5 6 (170209619367749) true = box36647_3_gram221_right := by decide +kernel

private def box36647_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram221_left.bind (run row36647Orientation.signs 4 0x42a621a5a465a265))).map Grid.toRows)
private def box36647_3_gram222_run0 : Option (Grid 11) := box36647_3_gram222_run0Rows.map Grid.ofRows
private theorem box36647_3_gram222_run0_eq : (box36647_3_gram221_left.bind (run row36647Orientation.signs 4 0x42a621a5a465a265)) = box36647_3_gram222_run0 := by decide +kernel

private theorem box36647_3_gram222_run : box36647_3_gram221_left.bind (run row36647Orientation.signs 4 0x42a621a5a465a265) = box36647_3_gram222_run0 :=
  box36647_3_gram222_run0_eq

private def box36647_3_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram222_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram222_left : Option (Grid 11) := box36647_3_gram222_leftRows.map Grid.ofRows
private theorem box36647_3_gram222_left_eq : splitChild? row36647Orientation.signs box36647_3_gram222_run0 0 0 4 5 (15844170408247) false = box36647_3_gram222_left := by decide +kernel

private def box36647_3_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram222_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram222_right : Option (Grid 11) := box36647_3_gram222_rightRows.map Grid.ofRows
private theorem box36647_3_gram222_right_eq : splitChild? row36647Orientation.signs box36647_3_gram222_run0 0 0 4 5 (15844170408247) true = box36647_3_gram222_right := by decide +kernel

private def box36647_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram222_left.bind (run row36647Orientation.signs 8 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154a0625062645243a8a465426542515041))).map Grid.toRows)
private def box36647_3_gram223_run0 : Option (Grid 11) := box36647_3_gram223_run0Rows.map Grid.ofRows
private theorem box36647_3_gram223_run0_eq : (box36647_3_gram222_left.bind (run row36647Orientation.signs 8 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154a0625062645243a8a465426542515041)) = box36647_3_gram223_run0 := by decide +kernel

private def box36647_3_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram223_run0.bind (run row36647Orientation.signs 8 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154))).map Grid.toRows)
private def box36647_3_gram223_run8 : Option (Grid 11) := box36647_3_gram223_run8Rows.map Grid.ofRows
private theorem box36647_3_gram223_run8_eq : (box36647_3_gram223_run0.bind (run row36647Orientation.signs 8 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154)) = box36647_3_gram223_run8 := by decide +kernel

private def box36647_3_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram223_run8.bind (run row36647Orientation.signs 8 0x615286a1216581946194986491646152405182a62165))).map Grid.toRows)
private def box36647_3_gram223_run16 : Option (Grid 11) := box36647_3_gram223_run16Rows.map Grid.ofRows
private theorem box36647_3_gram223_run16_eq : (box36647_3_gram223_run8.bind (run row36647Orientation.signs 8 0x615286a1216581946194986491646152405182a62165)) = box36647_3_gram223_run16 := by decide +kernel

private def box36647_3_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram223_run16.bind (run row36647Orientation.signs 3 0x615286a12165))).map Grid.toRows)
private def box36647_3_gram223_run24 : Option (Grid 11) := box36647_3_gram223_run24Rows.map Grid.ofRows
private theorem box36647_3_gram223_run24_eq : (box36647_3_gram223_run16.bind (run row36647Orientation.signs 3 0x615286a12165)) = box36647_3_gram223_run24 := by decide +kernel

private theorem box36647_3_gram223_run : box36647_3_gram222_left.bind (run row36647Orientation.signs 27 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154a0625062645243a8a465426542515041) = box36647_3_gram223_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154a0625062645243a8a465426542515041 box36647_3_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154 box36647_3_gram223_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x615286a1216581946194986491646152405182a62165 box36647_3_gram223_run16_eq (box36647_3_gram223_run24_eq)))

private def box36647_3_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram223_run24 0 0 4 6 (-128036469535786) false).map Grid.toRows)
private def box36647_3_gram223_left : Option (Grid 11) := box36647_3_gram223_leftRows.map Grid.ofRows
private theorem box36647_3_gram223_left_eq : splitChild? row36647Orientation.signs box36647_3_gram223_run24 0 0 4 6 (-128036469535786) false = box36647_3_gram223_left := by decide +kernel

private def box36647_3_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram223_run24 0 0 4 6 (-128036469535786) true).map Grid.toRows)
private def box36647_3_gram223_right : Option (Grid 11) := box36647_3_gram223_rightRows.map Grid.ofRows
private theorem box36647_3_gram223_right_eq : splitChild? row36647Orientation.signs box36647_3_gram223_run24 0 0 4 6 (-128036469535786) true = box36647_3_gram223_right := by decide +kernel

private def box36647_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram223_left.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a150613120a465216581946194986495649164))).map Grid.toRows)
private def box36647_3_gram224_run0 : Option (Grid 11) := box36647_3_gram224_run0Rows.map Grid.ofRows
private theorem box36647_3_gram224_run0_eq : (box36647_3_gram223_left.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a150613120a465216581946194986495649164)) = box36647_3_gram224_run0 := by decide +kernel

private def box36647_3_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a15061))).map Grid.toRows)
private def box36647_3_gram224_run8 : Option (Grid 11) := box36647_3_gram224_run8Rows.map Grid.ofRows
private theorem box36647_3_gram224_run8_eq : (box36647_3_gram224_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a15061)) = box36647_3_gram224_run8 := by decide +kernel

private def box36647_3_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194))).map Grid.toRows)
private def box36647_3_gram224_run16 : Option (Grid 11) := box36647_3_gram224_run16Rows.map Grid.ofRows
private theorem box36647_3_gram224_run16_eq : (box36647_3_gram224_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194)) = box36647_3_gram224_run16 := by decide +kernel

private def box36647_3_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run16.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a061806150619041316060988194638498648164637250626052))).map Grid.toRows)
private def box36647_3_gram224_run24 : Option (Grid 11) := box36647_3_gram224_run24Rows.map Grid.ofRows
private theorem box36647_3_gram224_run24_eq : (box36647_3_gram224_run16.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a061806150619041316060988194638498648164637250626052)) = box36647_3_gram224_run24 := by decide +kernel

private def box36647_3_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run24.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a0618061506190413160))).map Grid.toRows)
private def box36647_3_gram224_run32 : Option (Grid 11) := box36647_3_gram224_run32Rows.map Grid.ofRows
private theorem box36647_3_gram224_run32_eq : (box36647_3_gram224_run24.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a0618061506190413160)) = box36647_3_gram224_run32 := by decide +kernel

private def box36647_3_gram224_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run32.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a0618061506140513160823042106098327640659864816450626052))).map Grid.toRows)
private def box36647_3_gram224_run40 : Option (Grid 11) := box36647_3_gram224_run40Rows.map Grid.ofRows
private theorem box36647_3_gram224_run40_eq : (box36647_3_gram224_run32.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a0618061506140513160823042106098327640659864816450626052)) = box36647_3_gram224_run40 := by decide +kernel

private def box36647_3_gram224_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run40.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a06180615061405131608230))).map Grid.toRows)
private def box36647_3_gram224_run48 : Option (Grid 11) := box36647_3_gram224_run48Rows.map Grid.ofRows
private theorem box36647_3_gram224_run48_eq : (box36647_3_gram224_run40.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a0836052504232a1a361a06180615061405131608230)) = box36647_3_gram224_run48 := by decide +kernel

private def box36647_3_gram224_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run48.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a08360525042))).map Grid.toRows)
private def box36647_3_gram224_run56 : Option (Grid 11) := box36647_3_gram224_run56Rows.map Grid.ofRows
private theorem box36647_3_gram224_run56_eq : (box36647_3_gram224_run48.bind (run row36647Orientation.signs 8 0xa4828230421082a940a892864065a08360525042)) = box36647_3_gram224_run56 := by decide +kernel

private def box36647_3_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram224_run56.bind (run row36647Orientation.signs 2 0xa4828230))).map Grid.toRows)
private def box36647_3_gram224_run64 : Option (Grid 11) := box36647_3_gram224_run64Rows.map Grid.ofRows
private theorem box36647_3_gram224_run64_eq : (box36647_3_gram224_run56.bind (run row36647Orientation.signs 2 0xa4828230)) = box36647_3_gram224_run64 := by decide +kernel

private theorem box36647_3_gram224_run : box36647_3_gram223_left.bind (run row36647Orientation.signs 66 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a150613120a465216581946194986495649164) = box36647_3_gram224_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a150613120a465216581946194986495649164 box36647_3_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 50 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a15061 box36647_3_gram224_run8_eq (run_from_eq row36647Orientation.signs 8 42 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194 box36647_3_gram224_run16_eq (run_from_eq row36647Orientation.signs 8 34 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a061806150619041316060988194638498648164637250626052 box36647_3_gram224_run24_eq (run_from_eq row36647Orientation.signs 8 26 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a0618061506190413160 box36647_3_gram224_run32_eq (run_from_eq row36647Orientation.signs 8 18 0xa4828230421082a940a892864065a0836052504232a1a361a0618061506140513160823042106098327640659864816450626052 box36647_3_gram224_run40_eq (run_from_eq row36647Orientation.signs 8 10 0xa4828230421082a940a892864065a0836052504232a1a361a06180615061405131608230 box36647_3_gram224_run48_eq (run_from_eq row36647Orientation.signs 8 2 0xa4828230421082a940a892864065a08360525042 box36647_3_gram224_run56_eq (box36647_3_gram224_run64_eq))))))))

def box36647_3_gram224 : Tree 11 := .close 66 0xa4828230421082a940a892864065a0836052504232a1a361a061806150614051316082304210609832764065986481645062605286a190a16381a06180615061904131606098819463849864816463725062605286a15061905140519041321092a68194a9649864916450626152605286a150613120a465216581946194986495649164
private theorem box36647_3_gram224_checked : box36647_3_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram223_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram224_run (by decide +kernel)

private def box36647_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram223_right.bind (run row36647Orientation.signs 8 0xa210a09880969086a96498649054605464526052504286a1a061506190519041a46542656194956491648164))).map Grid.toRows)
private def box36647_3_gram225_run0 : Option (Grid 11) := box36647_3_gram225_run0Rows.map Grid.ofRows
private theorem box36647_3_gram225_run0_eq : (box36647_3_gram223_right.bind (run row36647Orientation.signs 8 0xa210a09880969086a96498649054605464526052504286a1a061506190519041a46542656194956491648164)) = box36647_3_gram225_run0 := by decide +kernel

private def box36647_3_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram225_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086a96498649054605464526052504286a1a0615061))).map Grid.toRows)
private def box36647_3_gram225_run8 : Option (Grid 11) := box36647_3_gram225_run8Rows.map Grid.ofRows
private theorem box36647_3_gram225_run8_eq : (box36647_3_gram225_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086a96498649054605464526052504286a1a0615061)) = box36647_3_gram225_run8 := by decide +kernel

private def box36647_3_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram225_run8.bind (run row36647Orientation.signs 6 0xa210a09880969086a9649864))).map Grid.toRows)
private def box36647_3_gram225_run16 : Option (Grid 11) := box36647_3_gram225_run16Rows.map Grid.ofRows
private theorem box36647_3_gram225_run16_eq : (box36647_3_gram225_run8.bind (run row36647Orientation.signs 6 0xa210a09880969086a9649864)) = box36647_3_gram225_run16 := by decide +kernel

private theorem box36647_3_gram225_run : box36647_3_gram223_right.bind (run row36647Orientation.signs 22 0xa210a09880969086a96498649054605464526052504286a1a061506190519041a46542656194956491648164) = box36647_3_gram225_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0xa210a09880969086a96498649054605464526052504286a1a061506190519041a46542656194956491648164 box36647_3_gram225_run0_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a09880969086a96498649054605464526052504286a1a0615061 box36647_3_gram225_run8_eq (box36647_3_gram225_run16_eq))

def box36647_3_gram225 : Tree 11 := .close 22 0xa210a09880969086a96498649054605464526052504286a1a061506190519041a46542656194956491648164
private theorem box36647_3_gram225_checked : box36647_3_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram223_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram225_run (by decide +kernel)

def box36647_3_gram223 : Tree 11 := .split 27 0x615286a1216581946194986491646152405182a6216586a46194915450626152605295642154a0625062645243a8a465426542515041 4 6 (-128036469535786) box36647_3_gram224 box36647_3_gram225
private theorem box36647_3_gram223_checked : box36647_3_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram222_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram223_run box36647_3_gram223_left_eq box36647_3_gram223_right_eq box36647_3_gram224_checked box36647_3_gram225_checked

private def box36647_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram222_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram226_run0 : Option (Grid 11) := box36647_3_gram226_run0Rows.map Grid.ofRows
private theorem box36647_3_gram226_run0_eq : (box36647_3_gram222_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram226_run0 := by decide +kernel

private theorem box36647_3_gram226_run : box36647_3_gram222_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_3_gram226_run0 :=
  box36647_3_gram226_run0_eq

def box36647_3_gram226 : Tree 11 := .close 2 0x65424251
private theorem box36647_3_gram226_checked : box36647_3_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram222_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram226_run (by decide +kernel)

def box36647_3_gram222 : Tree 11 := .split 4 0x42a621a5a465a265 4 5 (15844170408247) box36647_3_gram223 box36647_3_gram226
private theorem box36647_3_gram222_checked : box36647_3_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram221_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram222_run box36647_3_gram222_left_eq box36647_3_gram222_right_eq box36647_3_gram223_checked box36647_3_gram226_checked

private def box36647_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram221_right.bind (run row36647Orientation.signs 6 0x4296927676a5a75221a5a265))).map Grid.toRows)
private def box36647_3_gram227_run0 : Option (Grid 11) := box36647_3_gram227_run0Rows.map Grid.ofRows
private theorem box36647_3_gram227_run0_eq : (box36647_3_gram221_right.bind (run row36647Orientation.signs 6 0x4296927676a5a75221a5a265)) = box36647_3_gram227_run0 := by decide +kernel

private theorem box36647_3_gram227_run : box36647_3_gram221_right.bind (run row36647Orientation.signs 6 0x4296927676a5a75221a5a265) = box36647_3_gram227_run0 :=
  box36647_3_gram227_run0_eq

private def box36647_3_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram227_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram227_left : Option (Grid 11) := box36647_3_gram227_leftRows.map Grid.ofRows
private theorem box36647_3_gram227_left_eq : splitChild? row36647Orientation.signs box36647_3_gram227_run0 0 0 4 5 (15844170408247) false = box36647_3_gram227_left := by decide +kernel

private def box36647_3_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram227_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram227_right : Option (Grid 11) := box36647_3_gram227_rightRows.map Grid.ofRows
private theorem box36647_3_gram227_right_eq : splitChild? row36647Orientation.signs box36647_3_gram227_run0 0 0 4 5 (15844170408247) true = box36647_3_gram227_right := by decide +kernel

private def box36647_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram227_left.bind (run row36647Orientation.signs 3 0x915442515041))).map Grid.toRows)
private def box36647_3_gram228_run0 : Option (Grid 11) := box36647_3_gram228_run0Rows.map Grid.ofRows
private theorem box36647_3_gram228_run0_eq : (box36647_3_gram227_left.bind (run row36647Orientation.signs 3 0x915442515041)) = box36647_3_gram228_run0 := by decide +kernel

private theorem box36647_3_gram228_run : box36647_3_gram227_left.bind (run row36647Orientation.signs 3 0x915442515041) = box36647_3_gram228_run0 :=
  box36647_3_gram228_run0_eq

private def box36647_3_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram228_run0 0 0 4 6 (-121249916227695) false).map Grid.toRows)
private def box36647_3_gram228_left : Option (Grid 11) := box36647_3_gram228_leftRows.map Grid.ofRows
private theorem box36647_3_gram228_left_eq : splitChild? row36647Orientation.signs box36647_3_gram228_run0 0 0 4 6 (-121249916227695) false = box36647_3_gram228_left := by decide +kernel

private def box36647_3_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram228_run0 0 0 4 6 (-121249916227695) true).map Grid.toRows)
private def box36647_3_gram228_right : Option (Grid 11) := box36647_3_gram228_rightRows.map Grid.ofRows
private theorem box36647_3_gram228_right_eq : splitChild? row36647Orientation.signs box36647_3_gram228_run0 0 0 4 6 (-121249916227695) true = box36647_3_gram228_right := by decide +kernel

private def box36647_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram228_left.bind (run row36647Orientation.signs 2 0x61949564))).map Grid.toRows)
private def box36647_3_gram229_run0 : Option (Grid 11) := box36647_3_gram229_run0Rows.map Grid.ofRows
private theorem box36647_3_gram229_run0_eq : (box36647_3_gram228_left.bind (run row36647Orientation.signs 2 0x61949564)) = box36647_3_gram229_run0 := by decide +kernel

private theorem box36647_3_gram229_run : box36647_3_gram228_left.bind (run row36647Orientation.signs 2 0x61949564) = box36647_3_gram229_run0 :=
  box36647_3_gram229_run0_eq

private def box36647_3_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram229_run0 0 0 5 6 (183073406781041) false).map Grid.toRows)
private def box36647_3_gram229_left : Option (Grid 11) := box36647_3_gram229_leftRows.map Grid.ofRows
private theorem box36647_3_gram229_left_eq : splitChild? row36647Orientation.signs box36647_3_gram229_run0 0 0 5 6 (183073406781041) false = box36647_3_gram229_left := by decide +kernel

private def box36647_3_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram229_run0 0 0 5 6 (183073406781041) true).map Grid.toRows)
private def box36647_3_gram229_right : Option (Grid 11) := box36647_3_gram229_rightRows.map Grid.ofRows
private theorem box36647_3_gram229_right_eq : splitChild? row36647Orientation.signs box36647_3_gram229_run0 0 0 5 6 (183073406781041) true = box36647_3_gram229_right := by decide +kernel

private def box36647_3_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram229_left.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a052605250425061904160414021215042108065619491646152605250424051215085a686a450424051a465426550626052))).map Grid.toRows)
private def box36647_3_gram230_run0 : Option (Grid 11) := box36647_3_gram230_run0Rows.map Grid.ofRows
private theorem box36647_3_gram230_run0_eq : (box36647_3_gram229_left.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a052605250425061904160414021215042108065619491646152605250424051215085a686a450424051a465426550626052)) = box36647_3_gram230_run0 := by decide +kernel

private def box36647_3_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram230_run0.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a0526052504250619041604140212150421080656194916461526052504240512150))).map Grid.toRows)
private def box36647_3_gram230_run8 : Option (Grid 11) := box36647_3_gram230_run8Rows.map Grid.ofRows
private theorem box36647_3_gram230_run8_eq : (box36647_3_gram230_run0.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a0526052504250619041604140212150421080656194916461526052504240512150)) = box36647_3_gram230_run8 := by decide +kernel

private def box36647_3_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram230_run8.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a05260525042506190416041402121504210))).map Grid.toRows)
private def box36647_3_gram230_run16 : Option (Grid 11) := box36647_3_gram230_run16Rows.map Grid.ofRows
private theorem box36647_3_gram230_run16_eq : (box36647_3_gram230_run8.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a05260525042506190416041402121504210)) = box36647_3_gram230_run16 := by decide +kernel

private def box36647_3_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram230_run16.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a052))).map Grid.toRows)
private def box36647_3_gram230_run24 : Option (Grid 11) := box36647_3_gram230_run24Rows.map Grid.ofRows
private theorem box36647_3_gram230_run24_eq : (box36647_3_gram230_run16.bind (run row36647Orientation.signs 8 0xa0988096a065a084a9649864905454626452a052)) = box36647_3_gram230_run24 := by decide +kernel

private def box36647_3_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram230_run24.bind (run row36647Orientation.signs 2 0xa0988096))).map Grid.toRows)
private def box36647_3_gram230_run32 : Option (Grid 11) := box36647_3_gram230_run32Rows.map Grid.ofRows
private theorem box36647_3_gram230_run32_eq : (box36647_3_gram230_run24.bind (run row36647Orientation.signs 2 0xa0988096)) = box36647_3_gram230_run32 := by decide +kernel

private theorem box36647_3_gram230_run : box36647_3_gram229_left.bind (run row36647Orientation.signs 34 0xa0988096a065a084a9649864905454626452a052605250425061904160414021215042108065619491646152605250424051215085a686a450424051a465426550626052) = box36647_3_gram230_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0xa0988096a065a084a9649864905454626452a052605250425061904160414021215042108065619491646152605250424051215085a686a450424051a465426550626052 box36647_3_gram230_run0_eq (run_from_eq row36647Orientation.signs 8 18 0xa0988096a065a084a9649864905454626452a0526052504250619041604140212150421080656194916461526052504240512150 box36647_3_gram230_run8_eq (run_from_eq row36647Orientation.signs 8 10 0xa0988096a065a084a9649864905454626452a05260525042506190416041402121504210 box36647_3_gram230_run16_eq (run_from_eq row36647Orientation.signs 8 2 0xa0988096a065a084a9649864905454626452a052 box36647_3_gram230_run24_eq (box36647_3_gram230_run32_eq))))

def box36647_3_gram230 : Tree 11 := .close 34 0xa0988096a065a084a9649864905454626452a052605250425061904160414021215042108065619491646152605250424051215085a686a450424051a465426550626052
private theorem box36647_3_gram230_checked : box36647_3_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram229_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram230_run (by decide +kernel)

private def box36647_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram229_right.bind (run row36647Orientation.signs 8 0x52646452421040212150504242104051504240514265))).map Grid.toRows)
private def box36647_3_gram231_run0 : Option (Grid 11) := box36647_3_gram231_run0Rows.map Grid.ofRows
private theorem box36647_3_gram231_run0_eq : (box36647_3_gram229_right.bind (run row36647Orientation.signs 8 0x52646452421040212150504242104051504240514265)) = box36647_3_gram231_run0 := by decide +kernel

private def box36647_3_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram231_run0.bind (run row36647Orientation.signs 3 0x526464524210))).map Grid.toRows)
private def box36647_3_gram231_run8 : Option (Grid 11) := box36647_3_gram231_run8Rows.map Grid.ofRows
private theorem box36647_3_gram231_run8_eq : (box36647_3_gram231_run0.bind (run row36647Orientation.signs 3 0x526464524210)) = box36647_3_gram231_run8 := by decide +kernel

private theorem box36647_3_gram231_run : box36647_3_gram229_right.bind (run row36647Orientation.signs 11 0x52646452421040212150504242104051504240514265) = box36647_3_gram231_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x52646452421040212150504242104051504240514265 box36647_3_gram231_run0_eq (box36647_3_gram231_run8_eq)

def box36647_3_gram231 : Tree 11 := .close 11 0x52646452421040212150504242104051504240514265
private theorem box36647_3_gram231_checked : box36647_3_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram229_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram231_run (by decide +kernel)

def box36647_3_gram229 : Tree 11 := .split 2 0x61949564 5 6 (183073406781041) box36647_3_gram230 box36647_3_gram231
private theorem box36647_3_gram229_checked : box36647_3_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram228_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram229_run box36647_3_gram229_left_eq box36647_3_gram229_right_eq box36647_3_gram230_checked box36647_3_gram231_checked

private def box36647_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram228_right.bind (run row36647Orientation.signs 5 0x52645462645265424265))).map Grid.toRows)
private def box36647_3_gram232_run0 : Option (Grid 11) := box36647_3_gram232_run0Rows.map Grid.ofRows
private theorem box36647_3_gram232_run0_eq : (box36647_3_gram228_right.bind (run row36647Orientation.signs 5 0x52645462645265424265)) = box36647_3_gram232_run0 := by decide +kernel

private theorem box36647_3_gram232_run : box36647_3_gram228_right.bind (run row36647Orientation.signs 5 0x52645462645265424265) = box36647_3_gram232_run0 :=
  box36647_3_gram232_run0_eq

def box36647_3_gram232 : Tree 11 := .close 5 0x52645462645265424265
private theorem box36647_3_gram232_checked : box36647_3_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram228_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram232_run (by decide +kernel)

def box36647_3_gram228 : Tree 11 := .split 3 0x915442515041 4 6 (-121249916227695) box36647_3_gram229 box36647_3_gram232
private theorem box36647_3_gram228_checked : box36647_3_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram227_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram228_run box36647_3_gram228_left_eq box36647_3_gram228_right_eq box36647_3_gram229_checked box36647_3_gram232_checked

private def box36647_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram227_right.bind (run row36647Orientation.signs 8 0x62545462654242656452429774624251))).map Grid.toRows)
private def box36647_3_gram233_run0 : Option (Grid 11) := box36647_3_gram233_run0Rows.map Grid.ofRows
private theorem box36647_3_gram233_run0_eq : (box36647_3_gram227_right.bind (run row36647Orientation.signs 8 0x62545462654242656452429774624251)) = box36647_3_gram233_run0 := by decide +kernel

private theorem box36647_3_gram233_run : box36647_3_gram227_right.bind (run row36647Orientation.signs 8 0x62545462654242656452429774624251) = box36647_3_gram233_run0 :=
  box36647_3_gram233_run0_eq

def box36647_3_gram233 : Tree 11 := .close 8 0x62545462654242656452429774624251
private theorem box36647_3_gram233_checked : box36647_3_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram227_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram233_run (by decide +kernel)

def box36647_3_gram227 : Tree 11 := .split 6 0x4296927676a5a75221a5a265 4 5 (15844170408247) box36647_3_gram228 box36647_3_gram233
private theorem box36647_3_gram227_checked : box36647_3_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram221_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram227_run box36647_3_gram227_left_eq box36647_3_gram227_right_eq box36647_3_gram228_checked box36647_3_gram233_checked

def box36647_3_gram221 : Tree 11 := .split 0 0x0 5 6 (170209619367749) box36647_3_gram222 box36647_3_gram227
theorem box36647_3_gram221_checked : box36647_3_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram151_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram221_run box36647_3_gram221_left_eq box36647_3_gram221_right_eq box36647_3_gram222_checked box36647_3_gram227_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
