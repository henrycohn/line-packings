module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17549_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17549_4_start : Option (Grid 12) := box17549_4_startRows.map Grid.ofRows
private theorem box17549_4_start_eq : (some (angleStart row17549Pattern row17549Cuts (205265626766245, 205635062673177))) = box17549_4_start := by decide +kernel

private def box17549_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_start.bind (run row17549Orientation.signs 4 0x2130321097a52130))).map Grid.toRows)
private def box17549_4_gram0_run0 : Option (Grid 12) := box17549_4_gram0_run0Rows.map Grid.ofRows
private theorem box17549_4_gram0_run0_eq : (box17549_4_start.bind (run row17549Orientation.signs 4 0x2130321097a52130)) = box17549_4_gram0_run0 := by decide +kernel

private theorem box17549_4_gram0_run : box17549_4_start.bind (run row17549Orientation.signs 4 0x2130321097a52130) = box17549_4_gram0_run0 :=
  box17549_4_gram0_run0_eq

private def box17549_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram0_run0 0 0 1 5 (114066519206825) false).map Grid.toRows)
private def box17549_4_gram0_left : Option (Grid 12) := box17549_4_gram0_leftRows.map Grid.ofRows
private theorem box17549_4_gram0_left_eq : splitChild? row17549Orientation.signs box17549_4_gram0_run0 0 0 1 5 (114066519206825) false = box17549_4_gram0_left := by decide +kernel

private def box17549_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram0_run0 0 0 1 5 (114066519206825) true).map Grid.toRows)
private def box17549_4_gram0_right : Option (Grid 12) := box17549_4_gram0_rightRows.map Grid.ofRows
private theorem box17549_4_gram0_right_eq : splitChild? row17549Orientation.signs box17549_4_gram0_run0 0 0 1 5 (114066519206825) true = box17549_4_gram0_right := by decide +kernel

private def box17549_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram0_left.bind (run row17549Orientation.signs 14 0x4265215464b26452426564b26452426564b26452426564b24265a154))).map Grid.toRows)
private def box17549_4_gram1_run0 : Option (Grid 12) := box17549_4_gram1_run0Rows.map Grid.ofRows
private theorem box17549_4_gram1_run0_eq : (box17549_4_gram0_left.bind (run row17549Orientation.signs 14 0x4265215464b26452426564b26452426564b26452426564b24265a154)) = box17549_4_gram1_run0 := by decide +kernel

private theorem box17549_4_gram1_run : box17549_4_gram0_left.bind (run row17549Orientation.signs 14 0x4265215464b26452426564b26452426564b26452426564b24265a154) = box17549_4_gram1_run0 :=
  box17549_4_gram1_run0_eq

private def box17549_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram1_run0 0 0 1 2 (71833892369755) false).map Grid.toRows)
private def box17549_4_gram1_left : Option (Grid 12) := box17549_4_gram1_leftRows.map Grid.ofRows
private theorem box17549_4_gram1_left_eq : splitChild? row17549Orientation.signs box17549_4_gram1_run0 0 0 1 2 (71833892369755) false = box17549_4_gram1_left := by decide +kernel

private def box17549_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram1_run0 0 0 1 2 (71833892369755) true).map Grid.toRows)
private def box17549_4_gram1_right : Option (Grid 12) := box17549_4_gram1_rightRows.map Grid.ofRows
private theorem box17549_4_gram1_right_eq : splitChild? row17549Orientation.signs box17549_4_gram1_run0 0 0 1 2 (71833892369755) true = box17549_4_gram1_right := by decide +kernel

private def box17549_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram1_left.bind (run row17549Orientation.signs 32 0x21a7a287a187218721b571a57195a18591857185a875a2b498b3425351b2b14285b182b1b261ba51a8515341b5218521b3214321b9603240712021b570954265b154b054425364b251b2b56251626152b14285b182b1b261b061534150414031b521852143214021324021b661b264526152b14282b1403143213210))).map Grid.toRows)
private def box17549_4_gram2_run0 : Option (Grid 12) := box17549_4_gram2_run0Rows.map Grid.ofRows
private theorem box17549_4_gram2_run0_eq : (box17549_4_gram1_left.bind (run row17549Orientation.signs 32 0x21a7a287a187218721b571a57195a18591857185a875a2b498b3425351b2b14285b182b1b261ba51a8515341b5218521b3214321b9603240712021b570954265b154b054425364b251b2b56251626152b14285b182b1b261b061534150414031b521852143214021324021b661b264526152b14282b1403143213210)) = box17549_4_gram2_run0 := by decide +kernel

private def box17549_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram2_run0.bind (run row17549Orientation.signs 30 0x21a7a287a187218721b571a57195a18591857185a875a2b498b3425351b2b14285b182b1b261ba51a8515341b5218521b3214321b9603240712021b5))).map Grid.toRows)
private def box17549_4_gram2_run32 : Option (Grid 12) := box17549_4_gram2_run32Rows.map Grid.ofRows
private theorem box17549_4_gram2_run32_eq : (box17549_4_gram2_run0.bind (run row17549Orientation.signs 30 0x21a7a287a187218721b571a57195a18591857185a875a2b498b3425351b2b14285b182b1b261ba51a8515341b5218521b3214321b9603240712021b5)) = box17549_4_gram2_run32 := by decide +kernel

private theorem box17549_4_gram2_run : box17549_4_gram1_left.bind (run row17549Orientation.signs 62 0x21a7a287a187218721b571a57195a18591857185a875a2b498b3425351b2b14285b182b1b261ba51a8515341b5218521b3214321b9603240712021b570954265b154b054425364b251b2b56251626152b14285b182b1b261b061534150414031b521852143214021324021b661b264526152b14282b1403143213210) = box17549_4_gram2_run32 :=
  run_from_eq row17549Orientation.signs 32 30 0x21a7a287a187218721b571a57195a18591857185a875a2b498b3425351b2b14285b182b1b261ba51a8515341b5218521b3214321b9603240712021b570954265b154b054425364b251b2b56251626152b14285b182b1b261b061534150414031b521852143214021324021b661b264526152b14282b1403143213210 box17549_4_gram2_run0_eq (box17549_4_gram2_run32_eq)

def box17549_4_gram2 : Tree 12 := .close 62 0x21a7a287a187218721b571a57195a18591857185a875a2b498b3425351b2b14285b182b1b261ba51a8515341b5218521b3214321b9603240712021b570954265b154b054425364b251b2b56251626152b14285b182b1b261b061534150414031b521852143214021324021b661b264526152b14282b1403143213210
private theorem box17549_4_gram2_checked : box17549_4_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_4_gram2_run (by decide +kernel)

private def box17549_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210))).map Grid.toRows)
private def box17549_4_gram3_run0 : Option (Grid 12) := box17549_4_gram3_run0Rows.map Grid.ofRows
private theorem box17549_4_gram3_run0_eq : (box17549_4_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210)) = box17549_4_gram3_run0 := by decide +kernel

private theorem box17549_4_gram3_run : box17549_4_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210) = box17549_4_gram3_run0 :=
  box17549_4_gram3_run0_eq

def box17549_4_gram3 : Tree 12 := .close 6 0x652121b661b2615221303210
private theorem box17549_4_gram3_checked : box17549_4_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_4_gram3_run (by decide +kernel)

def box17549_4_gram1 : Tree 12 := .split 14 0x4265215464b26452426564b26452426564b26452426564b24265a154 1 2 (71833892369755) box17549_4_gram2 box17549_4_gram3
private theorem box17549_4_gram1_checked : box17549_4_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_4_gram1_run box17549_4_gram1_left_eq box17549_4_gram1_right_eq box17549_4_gram2_checked box17549_4_gram3_checked

private def box17549_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram0_right.bind (run row17549Orientation.signs 17 0x426564b2645242656452426564b26452426564b26452426564b26452426564b24265))).map Grid.toRows)
private def box17549_4_gram4_run0 : Option (Grid 12) := box17549_4_gram4_run0Rows.map Grid.ofRows
private theorem box17549_4_gram4_run0_eq : (box17549_4_gram0_right.bind (run row17549Orientation.signs 17 0x426564b2645242656452426564b26452426564b26452426564b26452426564b24265)) = box17549_4_gram4_run0 := by decide +kernel

private theorem box17549_4_gram4_run : box17549_4_gram0_right.bind (run row17549Orientation.signs 17 0x426564b2645242656452426564b26452426564b26452426564b26452426564b24265) = box17549_4_gram4_run0 :=
  box17549_4_gram4_run0_eq

private def box17549_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram4_run0 0 0 1 2 (84267444761791) false).map Grid.toRows)
private def box17549_4_gram4_left : Option (Grid 12) := box17549_4_gram4_leftRows.map Grid.ofRows
private theorem box17549_4_gram4_left_eq : splitChild? row17549Orientation.signs box17549_4_gram4_run0 0 0 1 2 (84267444761791) false = box17549_4_gram4_left := by decide +kernel

private def box17549_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram4_run0 0 0 1 2 (84267444761791) true).map Grid.toRows)
private def box17549_4_gram4_right : Option (Grid 12) := box17549_4_gram4_rightRows.map Grid.ofRows
private theorem box17549_4_gram4_right_eq : splitChild? row17549Orientation.signs box17549_4_gram4_run0 0 0 1 2 (84267444761791) true = box17549_4_gram4_right := by decide +kernel

private def box17549_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram4_left.bind (run row17549Orientation.signs 3 0x403143213241))).map Grid.toRows)
private def box17549_4_gram5_run0 : Option (Grid 12) := box17549_4_gram5_run0Rows.map Grid.ofRows
private theorem box17549_4_gram5_run0_eq : (box17549_4_gram4_left.bind (run row17549Orientation.signs 3 0x403143213241)) = box17549_4_gram5_run0 := by decide +kernel

private theorem box17549_4_gram5_run : box17549_4_gram4_left.bind (run row17549Orientation.signs 3 0x403143213241) = box17549_4_gram5_run0 :=
  box17549_4_gram5_run0_eq

private def box17549_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram5_run0 0 0 1 5 (159850790940001) false).map Grid.toRows)
private def box17549_4_gram5_left : Option (Grid 12) := box17549_4_gram5_leftRows.map Grid.ofRows
private theorem box17549_4_gram5_left_eq : splitChild? row17549Orientation.signs box17549_4_gram5_run0 0 0 1 5 (159850790940001) false = box17549_4_gram5_left := by decide +kernel

private def box17549_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram5_run0 0 0 1 5 (159850790940001) true).map Grid.toRows)
private def box17549_4_gram5_right : Option (Grid 12) := box17549_4_gram5_rightRows.map Grid.ofRows
private theorem box17549_4_gram5_right_eq : splitChild? row17549Orientation.signs box17549_4_gram5_run0 0 0 1 5 (159850790940001) true = box17549_4_gram5_right := by decide +kernel

private def box17549_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram5_left.bind (run row17549Orientation.signs 8 0xb083807282b1b3217095b154b5215310))).map Grid.toRows)
private def box17549_4_gram6_run0 : Option (Grid 12) := box17549_4_gram6_run0Rows.map Grid.ofRows
private theorem box17549_4_gram6_run0_eq : (box17549_4_gram5_left.bind (run row17549Orientation.signs 8 0xb083807282b1b3217095b154b5215310)) = box17549_4_gram6_run0 := by decide +kernel

private theorem box17549_4_gram6_run : box17549_4_gram5_left.bind (run row17549Orientation.signs 8 0xb083807282b1b3217095b154b5215310) = box17549_4_gram6_run0 :=
  box17549_4_gram6_run0_eq

private def box17549_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram6_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box17549_4_gram6_left : Option (Grid 12) := box17549_4_gram6_leftRows.map Grid.ofRows
private theorem box17549_4_gram6_left_eq : splitChild? row17549Orientation.signs box17549_4_gram6_run0 0 0 1 2 (51086192344850) false = box17549_4_gram6_left := by decide +kernel

private def box17549_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram6_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box17549_4_gram6_right : Option (Grid 12) := box17549_4_gram6_rightRows.map Grid.ofRows
private theorem box17549_4_gram6_right_eq : splitChild? row17549Orientation.signs box17549_4_gram6_run0 0 0 1 2 (51086192344850) true = box17549_4_gram6_right := by decide +kernel

private def box17549_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram6_left.bind (run row17549Orientation.signs 32 0x328773a474324321423073b83287b795a395739582b1b26153414031b32153214321b9604210b154b0836152b042b26132414031b521b3214321402132406120))).map Grid.toRows)
private def box17549_4_gram7_run0 : Option (Grid 12) := box17549_4_gram7_run0Rows.map Grid.ofRows
private theorem box17549_4_gram7_run0_eq : (box17549_4_gram6_left.bind (run row17549Orientation.signs 32 0x328773a474324321423073b83287b795a395739582b1b26153414031b32153214321b9604210b154b0836152b042b26132414031b521b3214321402132406120)) = box17549_4_gram7_run0 := by decide +kernel

private theorem box17549_4_gram7_run : box17549_4_gram6_left.bind (run row17549Orientation.signs 32 0x328773a474324321423073b83287b795a395739582b1b26153414031b32153214321b9604210b154b0836152b042b26132414031b521b3214321402132406120) = box17549_4_gram7_run0 :=
  box17549_4_gram7_run0_eq

def box17549_4_gram7 : Tree 12 := .close 32 0x328773a474324321423073b83287b795a395739582b1b26153414031b32153214321b9604210b154b0836152b042b26132414031b521b3214321402132406120
private theorem box17549_4_gram7_checked : box17549_4_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box17549_4_gram7_run (by decide +kernel)

private def box17549_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram6_right.bind (run row17549Orientation.signs 13 0x3287739582b15321213032877395b15482b18231b52153213210))).map Grid.toRows)
private def box17549_4_gram8_run0 : Option (Grid 12) := box17549_4_gram8_run0Rows.map Grid.ofRows
private theorem box17549_4_gram8_run0_eq : (box17549_4_gram6_right.bind (run row17549Orientation.signs 13 0x3287739582b15321213032877395b15482b18231b52153213210)) = box17549_4_gram8_run0 := by decide +kernel

private theorem box17549_4_gram8_run : box17549_4_gram6_right.bind (run row17549Orientation.signs 13 0x3287739582b15321213032877395b15482b18231b52153213210) = box17549_4_gram8_run0 :=
  box17549_4_gram8_run0_eq

def box17549_4_gram8 : Tree 12 := .close 13 0x3287739582b15321213032877395b15482b18231b52153213210
private theorem box17549_4_gram8_checked : box17549_4_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box17549_4_gram8_run (by decide +kernel)

def box17549_4_gram6 : Tree 12 := .split 8 0xb083807282b1b3217095b154b5215310 1 2 (51086192344850) box17549_4_gram7 box17549_4_gram8
private theorem box17549_4_gram6_checked : box17549_4_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_4_gram6_run box17549_4_gram6_left_eq box17549_4_gram6_right_eq box17549_4_gram7_checked box17549_4_gram8_checked

private def box17549_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram5_right.bind (run row17549Orientation.signs 17 0x403143213240b0834031432132408072b34282b14031432132404021709521545021))).map Grid.toRows)
private def box17549_4_gram9_run0 : Option (Grid 12) := box17549_4_gram9_run0Rows.map Grid.ofRows
private theorem box17549_4_gram9_run0_eq : (box17549_4_gram5_right.bind (run row17549Orientation.signs 17 0x403143213240b0834031432132408072b34282b14031432132404021709521545021)) = box17549_4_gram9_run0 := by decide +kernel

private theorem box17549_4_gram9_run : box17549_4_gram5_right.bind (run row17549Orientation.signs 17 0x403143213240b0834031432132408072b34282b14031432132404021709521545021) = box17549_4_gram9_run0 :=
  box17549_4_gram9_run0_eq

private def box17549_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram9_run0 0 0 1 2 (54038633063446) false).map Grid.toRows)
private def box17549_4_gram9_left : Option (Grid 12) := box17549_4_gram9_leftRows.map Grid.ofRows
private theorem box17549_4_gram9_left_eq : splitChild? row17549Orientation.signs box17549_4_gram9_run0 0 0 1 2 (54038633063446) false = box17549_4_gram9_left := by decide +kernel

private def box17549_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram9_run0 0 0 1 2 (54038633063446) true).map Grid.toRows)
private def box17549_4_gram9_right : Option (Grid 12) := box17549_4_gram9_rightRows.map Grid.ofRows
private theorem box17549_4_gram9_right_eq : splitChild? row17549Orientation.signs box17549_4_gram9_run0 0 0 1 2 (54038633063446) true = box17549_4_gram9_right := by decide +kernel

private def box17549_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram9_left.bind (run row17549Orientation.signs 32 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b5642154425364b26452b342b1425142403153214321b960324053102154b08342538072b3425142b04282b1534132414031b3215321432150214021324051204210))).map Grid.toRows)
private def box17549_4_gram10_run0 : Option (Grid 12) := box17549_4_gram10_run0Rows.map Grid.ofRows
private theorem box17549_4_gram10_run0_eq : (box17549_4_gram9_left.bind (run row17549Orientation.signs 32 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b5642154425364b26452b342b1425142403153214321b960324053102154b08342538072b3425142b04282b1534132414031b3215321432150214021324051204210)) = box17549_4_gram10_run0 := by decide +kernel

private def box17549_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram10_run0.bind (run row17549Orientation.signs 32 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b564))).map Grid.toRows)
private def box17549_4_gram10_run32 : Option (Grid 12) := box17549_4_gram10_run32Rows.map Grid.ofRows
private theorem box17549_4_gram10_run32_eq : (box17549_4_gram10_run0.bind (run row17549Orientation.signs 32 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b564)) = box17549_4_gram10_run32 := by decide +kernel

private def box17549_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram10_run32.bind (run row17549Orientation.signs 22 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b2818271))).map Grid.toRows)
private def box17549_4_gram10_run64 : Option (Grid 12) := box17549_4_gram10_run64Rows.map Grid.ofRows
private theorem box17549_4_gram10_run64_eq : (box17549_4_gram10_run32.bind (run row17549Orientation.signs 22 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b2818271)) = box17549_4_gram10_run64 := by decide +kernel

private theorem box17549_4_gram10_run : box17549_4_gram9_left.bind (run row17549Orientation.signs 86 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b5642154425364b26452b342b1425142403153214321b960324053102154b08342538072b3425142b04282b1534132414031b3215321432150214021324051204210) = box17549_4_gram10_run64 :=
  run_from_eq row17549Orientation.signs 32 54 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b5642154425364b26452b342b1425142403153214321b960324053102154b08342538072b3425142b04282b1534132414031b3215321432150214021324051204210 box17549_4_gram10_run0_eq (run_from_eq row17549Orientation.signs 32 22 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b564 box17549_4_gram10_run32_eq (box17549_4_gram10_run64_eq))

def box17549_4_gram10 : Tree 12 := .close 86 0xa3723271a24173b8a1b732872187a395739571a4ba749753425371b27382b342b142743282b1b781b28182715341b72153214321324073b8739571a42154b7834253a143b342b1425142b7327432713282b153414031b3215321432140213240712073b8b795a3957395b5642154425364b26452b342b1425142403153214321b960324053102154b08342538072b3425142b04282b1534132414031b3215321432150214021324051204210
private theorem box17549_4_gram10_checked : box17549_4_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box17549_4_gram10_run (by decide +kernel)

private def box17549_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram9_right.bind (run row17549Orientation.signs 32 0x73b8a1b771a4ba74a14371b27432b781b72173b8a37571a4a14371b2b781b72173b8a37571a4a143b7327432713273b8a375b73273b8b732b78173b871a4a143b7327432713273b8b73273b8b73273b8b73273b8b7327382b342b14282b1a3954253b142a341823153214321532071203210))).map Grid.toRows)
private def box17549_4_gram11_run0 : Option (Grid 12) := box17549_4_gram11_run0Rows.map Grid.ofRows
private theorem box17549_4_gram11_run0_eq : (box17549_4_gram9_right.bind (run row17549Orientation.signs 32 0x73b8a1b771a4ba74a14371b27432b781b72173b8a37571a4a14371b2b781b72173b8a37571a4a143b7327432713273b8a375b73273b8b732b78173b871a4a143b7327432713273b8b73273b8b73273b8b73273b8b7327382b342b14282b1a3954253b142a341823153214321532071203210)) = box17549_4_gram11_run0 := by decide +kernel

private def box17549_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram11_run0.bind (run row17549Orientation.signs 25 0x73b8a1b771a4ba74a14371b27432b781b72173b8a37571a4a14371b2b781b72173b8a37571a4a143b7327432713273b8a375))).map Grid.toRows)
private def box17549_4_gram11_run32 : Option (Grid 12) := box17549_4_gram11_run32Rows.map Grid.ofRows
private theorem box17549_4_gram11_run32_eq : (box17549_4_gram11_run0.bind (run row17549Orientation.signs 25 0x73b8a1b771a4ba74a14371b27432b781b72173b8a37571a4a14371b2b781b72173b8a37571a4a143b7327432713273b8a375)) = box17549_4_gram11_run32 := by decide +kernel

private theorem box17549_4_gram11_run : box17549_4_gram9_right.bind (run row17549Orientation.signs 57 0x73b8a1b771a4ba74a14371b27432b781b72173b8a37571a4a14371b2b781b72173b8a37571a4a143b7327432713273b8a375b73273b8b732b78173b871a4a143b7327432713273b8b73273b8b73273b8b73273b8b7327382b342b14282b1a3954253b142a341823153214321532071203210) = box17549_4_gram11_run32 :=
  run_from_eq row17549Orientation.signs 32 25 0x73b8a1b771a4ba74a14371b27432b781b72173b8a37571a4a14371b2b781b72173b8a37571a4a143b7327432713273b8a375b73273b8b732b78173b871a4a143b7327432713273b8b73273b8b73273b8b73273b8b7327382b342b14282b1a3954253b142a341823153214321532071203210 box17549_4_gram11_run0_eq (box17549_4_gram11_run32_eq)

private def box17549_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram11_run32 0 0 1 5 (182742926806589) false).map Grid.toRows)
private def box17549_4_gram11_left : Option (Grid 12) := box17549_4_gram11_leftRows.map Grid.ofRows
private theorem box17549_4_gram11_left_eq : splitChild? row17549Orientation.signs box17549_4_gram11_run32 0 0 1 5 (182742926806589) false = box17549_4_gram11_left := by decide +kernel

private def box17549_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_4_gram11_run32 0 0 1 5 (182742926806589) true).map Grid.toRows)
private def box17549_4_gram11_right : Option (Grid 12) := box17549_4_gram11_rightRows.map Grid.ofRows
private theorem box17549_4_gram11_right_eq : splitChild? row17549Orientation.signs box17549_4_gram11_run32 0 0 1 5 (182742926806589) true = box17549_4_gram11_right := by decide +kernel

private def box17549_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram11_left.bind (run row17549Orientation.signs 32 0x715475a374a37593a5737453a54371b27532b781b261532173a973b85397328797a573a5a395a37571a4b15497536152b3427532743282b14251b721b5215321))).map Grid.toRows)
private def box17549_4_gram12_run0 : Option (Grid 12) := box17549_4_gram12_run0Rows.map Grid.ofRows
private theorem box17549_4_gram12_run0_eq : (box17549_4_gram11_left.bind (run row17549Orientation.signs 32 0x715475a374a37593a5737453a54371b27532b781b261532173a973b85397328797a573a5a395a37571a4b15497536152b3427532743282b14251b721b5215321)) = box17549_4_gram12_run0 := by decide +kernel

private theorem box17549_4_gram12_run : box17549_4_gram11_left.bind (run row17549Orientation.signs 32 0x715475a374a37593a5737453a54371b27532b781b261532173a973b85397328797a573a5a395a37571a4b15497536152b3427532743282b14251b721b5215321) = box17549_4_gram12_run0 :=
  box17549_4_gram12_run0_eq

def box17549_4_gram12 : Tree 12 := .close 32 0x715475a374a37593a5737453a54371b27532b781b261532173a973b85397328797a573a5a395a37571a4b15497536152b3427532743282b14251b721b5215321
private theorem box17549_4_gram12_checked : box17549_4_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box17549_4_gram12_run (by decide +kernel)

private def box17549_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram11_right.bind (run row17549Orientation.signs 32 0x7693634276b1b781b7617690976073b897a571a470b26452b342b142614275327432703276b1b781b7217621b02173b871a4b083425371b26452b342b142743276b1b781b721531071a4425361527432713253215021))).map Grid.toRows)
private def box17549_4_gram13_run0 : Option (Grid 12) := box17549_4_gram13_run0Rows.map Grid.ofRows
private theorem box17549_4_gram13_run0_eq : (box17549_4_gram11_right.bind (run row17549Orientation.signs 32 0x7693634276b1b781b7617690976073b897a571a470b26452b342b142614275327432703276b1b781b7217621b02173b871a4b083425371b26452b342b142743276b1b781b721531071a4425361527432713253215021)) = box17549_4_gram13_run0 := by decide +kernel

private def box17549_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram13_run0.bind (run row17549Orientation.signs 11 0x7693634276b1b781b7617690976073b897a571a470b2))).map Grid.toRows)
private def box17549_4_gram13_run32 : Option (Grid 12) := box17549_4_gram13_run32Rows.map Grid.ofRows
private theorem box17549_4_gram13_run32_eq : (box17549_4_gram13_run0.bind (run row17549Orientation.signs 11 0x7693634276b1b781b7617690976073b897a571a470b2)) = box17549_4_gram13_run32 := by decide +kernel

private theorem box17549_4_gram13_run : box17549_4_gram11_right.bind (run row17549Orientation.signs 43 0x7693634276b1b781b7617690976073b897a571a470b26452b342b142614275327432703276b1b781b7217621b02173b871a4b083425371b26452b342b142743276b1b781b721531071a4425361527432713253215021) = box17549_4_gram13_run32 :=
  run_from_eq row17549Orientation.signs 32 11 0x7693634276b1b781b7617690976073b897a571a470b26452b342b142614275327432703276b1b781b7217621b02173b871a4b083425371b26452b342b142743276b1b781b721531071a4425361527432713253215021 box17549_4_gram13_run0_eq (box17549_4_gram13_run32_eq)

def box17549_4_gram13 : Tree 12 := .close 43 0x7693634276b1b781b7617690976073b897a571a470b26452b342b142614275327432703276b1b781b7217621b02173b871a4b083425371b26452b342b142743276b1b781b721531071a4425361527432713253215021
private theorem box17549_4_gram13_checked : box17549_4_gram13.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box17549_4_gram13_run (by decide +kernel)

def box17549_4_gram11 : Tree 12 := .split 57 0x73b8a1b771a4ba74a14371b27432b781b72173b8a37571a4a14371b2b781b72173b8a37571a4a143b7327432713273b8a375b73273b8b732b78173b871a4a143b7327432713273b8b73273b8b73273b8b73273b8b7327382b342b14282b1a3954253b142a341823153214321532071203210 1 5 (182742926806589) box17549_4_gram12 box17549_4_gram13
private theorem box17549_4_gram11_checked : box17549_4_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box17549_4_gram11_run box17549_4_gram11_left_eq box17549_4_gram11_right_eq box17549_4_gram12_checked box17549_4_gram13_checked

def box17549_4_gram9 : Tree 12 := .split 17 0x403143213240b0834031432132408072b34282b14031432132404021709521545021 1 2 (54038633063446) box17549_4_gram10 box17549_4_gram11
private theorem box17549_4_gram9_checked : box17549_4_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_4_gram9_run box17549_4_gram9_left_eq box17549_4_gram9_right_eq box17549_4_gram10_checked box17549_4_gram11_checked

def box17549_4_gram5 : Tree 12 := .split 3 0x403143213241 1 5 (159850790940001) box17549_4_gram6 box17549_4_gram9
private theorem box17549_4_gram5_checked : box17549_4_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_4_gram5_run box17549_4_gram5_left_eq box17549_4_gram5_right_eq box17549_4_gram6_checked box17549_4_gram9_checked

private def box17549_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_4_gram4_right.bind (run row17549Orientation.signs 14 0xb18282b1b2818231321021b8b182813282b182312130321021303210))).map Grid.toRows)
private def box17549_4_gram14_run0 : Option (Grid 12) := box17549_4_gram14_run0Rows.map Grid.ofRows
private theorem box17549_4_gram14_run0_eq : (box17549_4_gram4_right.bind (run row17549Orientation.signs 14 0xb18282b1b2818231321021b8b182813282b182312130321021303210)) = box17549_4_gram14_run0 := by decide +kernel

private theorem box17549_4_gram14_run : box17549_4_gram4_right.bind (run row17549Orientation.signs 14 0xb18282b1b2818231321021b8b182813282b182312130321021303210) = box17549_4_gram14_run0 :=
  box17549_4_gram14_run0_eq

def box17549_4_gram14 : Tree 12 := .close 14 0xb18282b1b2818231321021b8b182813282b182312130321021303210
private theorem box17549_4_gram14_checked : box17549_4_gram14.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box17549_4_gram14_run (by decide +kernel)

def box17549_4_gram4 : Tree 12 := .split 17 0x426564b2645242656452426564b26452426564b26452426564b26452426564b24265 1 2 (84267444761791) box17549_4_gram5 box17549_4_gram14
private theorem box17549_4_gram4_checked : box17549_4_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_4_gram4_run box17549_4_gram4_left_eq box17549_4_gram4_right_eq box17549_4_gram5_checked box17549_4_gram14_checked

def box17549_4_gram0 : Tree 12 := .split 4 0x2130321097a52130 1 5 (114066519206825) box17549_4_gram1 box17549_4_gram4
private theorem box17549_4_gram0_checked : box17549_4_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_4_start = true :=
  Tree.checkToFrom_split_eq box17549_4_gram0_run box17549_4_gram0_left_eq box17549_4_gram0_right_eq box17549_4_gram1_checked box17549_4_gram4_checked

def box17549_4 : CoherenceTree 12 := .box box17549_4_gram0

theorem box17549_4_checked : box17549_4.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17549_4_gram0)
    box17549_4_start_eq box17549_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
