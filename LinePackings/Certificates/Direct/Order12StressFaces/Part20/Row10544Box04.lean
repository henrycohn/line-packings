module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10544_4_start : Option (Grid 12) := box10544_4_startRows.map Grid.ofRows
private theorem box10544_4_start_eq : (some (angleStart row10544Pattern row10544Cuts (205265626766245, 205635062673177))) = box10544_4_start := by decide +kernel

private def box10544_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_start.bind (run row10544Orientation.signs 21 0x40312130431032104031213043103210b26565b2903140312130321082b6b26543919041403121303210))).map Grid.toRows)
private def box10544_4_gram0_run0 : Option (Grid 12) := box10544_4_gram0_run0Rows.map Grid.ofRows
private theorem box10544_4_gram0_run0_eq : (box10544_4_start.bind (run row10544Orientation.signs 21 0x40312130431032104031213043103210b26565b2903140312130321082b6b26543919041403121303210)) = box10544_4_gram0_run0 := by decide +kernel

private theorem box10544_4_gram0_run : box10544_4_start.bind (run row10544Orientation.signs 21 0x40312130431032104031213043103210b26565b2903140312130321082b6b26543919041403121303210) = box10544_4_gram0_run0 :=
  box10544_4_gram0_run0_eq

private def box10544_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram0_run0 0 0 7 8 (114066519206825) false).map Grid.toRows)
private def box10544_4_gram0_left : Option (Grid 12) := box10544_4_gram0_leftRows.map Grid.ofRows
private theorem box10544_4_gram0_left_eq : splitChild? row10544Orientation.signs box10544_4_gram0_run0 0 0 7 8 (114066519206825) false = box10544_4_gram0_left := by decide +kernel

private def box10544_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram0_run0 0 0 7 8 (114066519206825) true).map Grid.toRows)
private def box10544_4_gram0_right : Option (Grid 12) := box10544_4_gram0_rightRows.map Grid.ofRows
private theorem box10544_4_gram0_right_eq : splitChild? row10544Orientation.signs box10544_4_gram0_run0 0 0 7 8 (114066519206825) true = box10544_4_gram0_right := by decide +kernel

private def box10544_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram0_left.bind (run row10544Orientation.signs 14 0xb04340314310403143106498b0734031431086b9b387708340314310))).map Grid.toRows)
private def box10544_4_gram1_run0 : Option (Grid 12) := box10544_4_gram1_run0Rows.map Grid.ofRows
private theorem box10544_4_gram1_run0_eq : (box10544_4_gram0_left.bind (run row10544Orientation.signs 14 0xb04340314310403143106498b0734031431086b9b387708340314310)) = box10544_4_gram1_run0 := by decide +kernel

private theorem box10544_4_gram1_run : box10544_4_gram0_left.bind (run row10544Orientation.signs 14 0xb04340314310403143106498b0734031431086b9b387708340314310) = box10544_4_gram1_run0 :=
  box10544_4_gram1_run0_eq

private def box10544_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram1_run0 0 0 4 7 (-100621449242564) false).map Grid.toRows)
private def box10544_4_gram1_left : Option (Grid 12) := box10544_4_gram1_leftRows.map Grid.ofRows
private theorem box10544_4_gram1_left_eq : splitChild? row10544Orientation.signs box10544_4_gram1_run0 0 0 4 7 (-100621449242564) false = box10544_4_gram1_left := by decide +kernel

private def box10544_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram1_run0 0 0 4 7 (-100621449242564) true).map Grid.toRows)
private def box10544_4_gram1_right : Option (Grid 12) := box10544_4_gram1_rightRows.map Grid.ofRows
private theorem box10544_4_gram1_right_eq : splitChild? row10544Orientation.signs box10544_4_gram1_run0 0 0 4 7 (-100621449242564) true = box10544_4_gram1_right := by decide +kernel

private theorem box10544_4_gram2_run : box10544_4_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_4_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_4_gram1_left

private def box10544_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram1_left 0 0 7 8 (68282247473649) false).map Grid.toRows)
private def box10544_4_gram2_left : Option (Grid 12) := box10544_4_gram2_leftRows.map Grid.ofRows
private theorem box10544_4_gram2_left_eq : splitChild? row10544Orientation.signs box10544_4_gram1_left 0 0 7 8 (68282247473649) false = box10544_4_gram2_left := by decide +kernel

private def box10544_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram1_left 0 0 7 8 (68282247473649) true).map Grid.toRows)
private def box10544_4_gram2_right : Option (Grid 12) := box10544_4_gram2_rightRows.map Grid.ofRows
private theorem box10544_4_gram2_right_eq : splitChild? row10544Orientation.signs box10544_4_gram1_left 0 0 7 8 (68282247473649) true = box10544_4_gram2_right := by decide +kernel

private def box10544_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram2_left.bind (run row10544Orientation.signs 25 0x729197617261213032106187219661b4869492b164b061b061206498b98660b4869487b3b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_4_gram3_run0 : Option (Grid 12) := box10544_4_gram3_run0Rows.map Grid.ofRows
private theorem box10544_4_gram3_run0_eq : (box10544_4_gram2_left.bind (run row10544Orientation.signs 25 0x729197617261213032106187219661b4869492b164b061b061206498b98660b4869487b3b183b07364b0b387b08770838173)) = box10544_4_gram3_run0 := by decide +kernel

private theorem box10544_4_gram3_run : box10544_4_gram2_left.bind (run row10544Orientation.signs 25 0x729197617261213032106187219661b4869492b164b061b061206498b98660b4869487b3b183b07364b0b387b08770838173) = box10544_4_gram3_run0 :=
  box10544_4_gram3_run0_eq

def box10544_4_gram3 : Tree 12 := .close 25 0x729197617261213032106187219661b4869492b164b061b061206498b98660b4869487b3b183b07364b0b387b08770838173
private theorem box10544_4_gram3_checked : box10544_4_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram3_run (by decide +kernel)

private def box10544_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram2_right.bind (run row10544Orientation.signs 3 0xb18364878174))).map Grid.toRows)
private def box10544_4_gram4_run0 : Option (Grid 12) := box10544_4_gram4_run0Rows.map Grid.ofRows
private theorem box10544_4_gram4_run0_eq : (box10544_4_gram2_right.bind (run row10544Orientation.signs 3 0xb18364878174)) = box10544_4_gram4_run0 := by decide +kernel

private theorem box10544_4_gram4_run : box10544_4_gram2_right.bind (run row10544Orientation.signs 3 0xb18364878174) = box10544_4_gram4_run0 :=
  box10544_4_gram4_run0_eq

private def box10544_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram4_run0 0 0 4 7 (-137516808640053) false).map Grid.toRows)
private def box10544_4_gram4_left : Option (Grid 12) := box10544_4_gram4_leftRows.map Grid.ofRows
private theorem box10544_4_gram4_left_eq : splitChild? row10544Orientation.signs box10544_4_gram4_run0 0 0 4 7 (-137516808640053) false = box10544_4_gram4_left := by decide +kernel

private def box10544_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram4_run0 0 0 4 7 (-137516808640053) true).map Grid.toRows)
private def box10544_4_gram4_right : Option (Grid 12) := box10544_4_gram4_rightRows.map Grid.ofRows
private theorem box10544_4_gram4_right_eq : splitChild? row10544Orientation.signs box10544_4_gram4_run0 0 0 4 7 (-137516808640053) true = box10544_4_gram4_right := by decide +kernel

private def box10544_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram4_left.bind (run row10544Orientation.signs 1 0x8074))).map Grid.toRows)
private def box10544_4_gram5_run0 : Option (Grid 12) := box10544_4_gram5_run0Rows.map Grid.ofRows
private theorem box10544_4_gram5_run0_eq : (box10544_4_gram4_left.bind (run row10544Orientation.signs 1 0x8074)) = box10544_4_gram5_run0 := by decide +kernel

private theorem box10544_4_gram5_run : box10544_4_gram4_left.bind (run row10544Orientation.signs 1 0x8074) = box10544_4_gram5_run0 :=
  box10544_4_gram5_run0_eq

def box10544_4_gram5 : Tree 12 := .close 1 0x8074
private theorem box10544_4_gram5_checked : box10544_4_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram5_run (by decide +kernel)

private def box10544_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram4_right.bind (run row10544Orientation.signs 14 0x649886946498869464988694649886944391649886949184b1748174))).map Grid.toRows)
private def box10544_4_gram6_run0 : Option (Grid 12) := box10544_4_gram6_run0Rows.map Grid.ofRows
private theorem box10544_4_gram6_run0_eq : (box10544_4_gram4_right.bind (run row10544Orientation.signs 14 0x649886946498869464988694649886944391649886949184b1748174)) = box10544_4_gram6_run0 := by decide +kernel

private theorem box10544_4_gram6_run : box10544_4_gram4_right.bind (run row10544Orientation.signs 14 0x649886946498869464988694649886944391649886949184b1748174) = box10544_4_gram6_run0 :=
  box10544_4_gram6_run0_eq

private def box10544_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram6_run0 0 0 7 8 (91174383340237) false).map Grid.toRows)
private def box10544_4_gram6_left : Option (Grid 12) := box10544_4_gram6_leftRows.map Grid.ofRows
private theorem box10544_4_gram6_left_eq : splitChild? row10544Orientation.signs box10544_4_gram6_run0 0 0 7 8 (91174383340237) false = box10544_4_gram6_left := by decide +kernel

private def box10544_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram6_run0 0 0 7 8 (91174383340237) true).map Grid.toRows)
private def box10544_4_gram6_right : Option (Grid 12) := box10544_4_gram6_rightRows.map Grid.ofRows
private theorem box10544_4_gram6_right_eq : splitChild? row10544Orientation.signs box10544_4_gram6_run0 0 0 7 8 (91174383340237) true = box10544_4_gram6_right := by decide +kernel

private def box10544_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram6_left.bind (run row10544Orientation.signs 20 0xb98660b48694649886946498869464988694649864b08694b183b073b9436487b387708340314310))).map Grid.toRows)
private def box10544_4_gram7_run0 : Option (Grid 12) := box10544_4_gram7_run0Rows.map Grid.ofRows
private theorem box10544_4_gram7_run0_eq : (box10544_4_gram6_left.bind (run row10544Orientation.signs 20 0xb98660b48694649886946498869464988694649864b08694b183b073b9436487b387708340314310)) = box10544_4_gram7_run0 := by decide +kernel

private theorem box10544_4_gram7_run : box10544_4_gram6_left.bind (run row10544Orientation.signs 20 0xb98660b48694649886946498869464988694649864b08694b183b073b9436487b387708340314310) = box10544_4_gram7_run0 :=
  box10544_4_gram7_run0_eq

private def box10544_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram7_run0 0 0 4 7 (-119069128941309) false).map Grid.toRows)
private def box10544_4_gram7_left : Option (Grid 12) := box10544_4_gram7_leftRows.map Grid.ofRows
private theorem box10544_4_gram7_left_eq : splitChild? row10544Orientation.signs box10544_4_gram7_run0 0 0 4 7 (-119069128941309) false = box10544_4_gram7_left := by decide +kernel

private def box10544_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram7_run0 0 0 4 7 (-119069128941309) true).map Grid.toRows)
private def box10544_4_gram7_right : Option (Grid 12) := box10544_4_gram7_rightRows.map Grid.ofRows
private theorem box10544_4_gram7_right_eq : splitChild? row10544Orientation.signs box10544_4_gram7_run0 0 0 4 7 (-119069128941309) true = box10544_4_gram7_right := by decide +kernel

private def box10544_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram7_left.bind (run row10544Orientation.signs 12 0x409880949062403192704387729697847084906292b19741))).map Grid.toRows)
private def box10544_4_gram8_run0 : Option (Grid 12) := box10544_4_gram8_run0Rows.map Grid.ofRows
private theorem box10544_4_gram8_run0_eq : (box10544_4_gram7_left.bind (run row10544Orientation.signs 12 0x409880949062403192704387729697847084906292b19741)) = box10544_4_gram8_run0 := by decide +kernel

private theorem box10544_4_gram8_run : box10544_4_gram7_left.bind (run row10544Orientation.signs 12 0x409880949062403192704387729697847084906292b19741) = box10544_4_gram8_run0 :=
  box10544_4_gram8_run0_eq

def box10544_4_gram8 : Tree 12 := .close 12 0x409880949062403192704387729697847084906292b19741
private theorem box10544_4_gram8_checked : box10544_4_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram8_run (by decide +kernel)

private theorem box10544_4_gram9_run : box10544_4_gram7_right.bind (run row10544Orientation.signs 0 0x0) = box10544_4_gram7_right :=
  run_from_zero row10544Orientation.signs 0 box10544_4_gram7_right

private def box10544_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram7_right 0 0 7 8 (79728315406943) false).map Grid.toRows)
private def box10544_4_gram9_left : Option (Grid 12) := box10544_4_gram9_leftRows.map Grid.ofRows
private theorem box10544_4_gram9_left_eq : splitChild? row10544Orientation.signs box10544_4_gram7_right 0 0 7 8 (79728315406943) false = box10544_4_gram9_left := by decide +kernel

private def box10544_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram7_right 0 0 7 8 (79728315406943) true).map Grid.toRows)
private def box10544_4_gram9_right : Option (Grid 12) := box10544_4_gram9_rightRows.map Grid.ofRows
private theorem box10544_4_gram9_right_eq : splitChild? row10544Orientation.signs box10544_4_gram7_right 0 0 7 8 (79728315406943) true = box10544_4_gram9_right := by decide +kernel

private def box10544_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram9_left.bind (run row10544Orientation.signs 7 0x40988094906292717296978492b1))).map Grid.toRows)
private def box10544_4_gram10_run0 : Option (Grid 12) := box10544_4_gram10_run0Rows.map Grid.ofRows
private theorem box10544_4_gram10_run0_eq : (box10544_4_gram9_left.bind (run row10544Orientation.signs 7 0x40988094906292717296978492b1)) = box10544_4_gram10_run0 := by decide +kernel

private theorem box10544_4_gram10_run : box10544_4_gram9_left.bind (run row10544Orientation.signs 7 0x40988094906292717296978492b1) = box10544_4_gram10_run0 :=
  box10544_4_gram10_run0_eq

def box10544_4_gram10 : Tree 12 := .close 7 0x40988094906292717296978492b1
private theorem box10544_4_gram10_checked : box10544_4_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram10_run (by decide +kernel)

private def box10544_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram9_right.bind (run row10544Orientation.signs 14 0x9062923190313240913093b842b64296b943906292b16487b3874387))).map Grid.toRows)
private def box10544_4_gram11_run0 : Option (Grid 12) := box10544_4_gram11_run0Rows.map Grid.ofRows
private theorem box10544_4_gram11_run0_eq : (box10544_4_gram9_right.bind (run row10544Orientation.signs 14 0x9062923190313240913093b842b64296b943906292b16487b3874387)) = box10544_4_gram11_run0 := by decide +kernel

private theorem box10544_4_gram11_run : box10544_4_gram9_right.bind (run row10544Orientation.signs 14 0x9062923190313240913093b842b64296b943906292b16487b3874387) = box10544_4_gram11_run0 :=
  box10544_4_gram11_run0_eq

def box10544_4_gram11 : Tree 12 := .close 14 0x9062923190313240913093b842b64296b943906292b16487b3874387
private theorem box10544_4_gram11_checked : box10544_4_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram11_run (by decide +kernel)

def box10544_4_gram9 : Tree 12 := .split 0 0x0 7 8 (79728315406943) box10544_4_gram10 box10544_4_gram11
private theorem box10544_4_gram9_checked : box10544_4_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram9_run box10544_4_gram9_left_eq box10544_4_gram9_right_eq box10544_4_gram10_checked box10544_4_gram11_checked

def box10544_4_gram7 : Tree 12 := .split 20 0xb98660b48694649886946498869464988694649864b08694b183b073b9436487b387708340314310 4 7 (-119069128941309) box10544_4_gram8 box10544_4_gram9
private theorem box10544_4_gram7_checked : box10544_4_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box10544_4_gram7_run box10544_4_gram7_left_eq box10544_4_gram7_right_eq box10544_4_gram8_checked box10544_4_gram9_checked

private def box10544_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram6_right.bind (run row10544Orientation.signs 32 0x9321329021909270217072603240971021b993b842b64296b986708686946084b183906292b1b97190318031403164986487b3874387b187b9869784918470846084867481747183))).map Grid.toRows)
private def box10544_4_gram12_run0 : Option (Grid 12) := box10544_4_gram12_run0Rows.map Grid.ofRows
private theorem box10544_4_gram12_run0_eq : (box10544_4_gram6_right.bind (run row10544Orientation.signs 32 0x9321329021909270217072603240971021b993b842b64296b986708686946084b183906292b1b97190318031403164986487b3874387b187b9869784918470846084867481747183)) = box10544_4_gram12_run0 := by decide +kernel

private def box10544_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram12_run0.bind (run row10544Orientation.signs 4 0x9321329021909270))).map Grid.toRows)
private def box10544_4_gram12_run32 : Option (Grid 12) := box10544_4_gram12_run32Rows.map Grid.ofRows
private theorem box10544_4_gram12_run32_eq : (box10544_4_gram12_run0.bind (run row10544Orientation.signs 4 0x9321329021909270)) = box10544_4_gram12_run32 := by decide +kernel

private theorem box10544_4_gram12_run : box10544_4_gram6_right.bind (run row10544Orientation.signs 36 0x9321329021909270217072603240971021b993b842b64296b986708686946084b183906292b1b97190318031403164986487b3874387b187b9869784918470846084867481747183) = box10544_4_gram12_run32 :=
  run_from_eq row10544Orientation.signs 32 4 0x9321329021909270217072603240971021b993b842b64296b986708686946084b183906292b1b97190318031403164986487b3874387b187b9869784918470846084867481747183 box10544_4_gram12_run0_eq (box10544_4_gram12_run32_eq)

def box10544_4_gram12 : Tree 12 := .close 36 0x9321329021909270217072603240971021b993b842b64296b986708686946084b183906292b1b97190318031403164986487b3874387b187b9869784918470846084867481747183
private theorem box10544_4_gram12_checked : box10544_4_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram12_run (by decide +kernel)

def box10544_4_gram6 : Tree 12 := .split 14 0x649886946498869464988694649886944391649886949184b1748174 7 8 (91174383340237) box10544_4_gram7 box10544_4_gram12
private theorem box10544_4_gram6_checked : box10544_4_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram6_run box10544_4_gram6_left_eq box10544_4_gram6_right_eq box10544_4_gram7_checked box10544_4_gram12_checked

def box10544_4_gram4 : Tree 12 := .split 3 0xb18364878174 4 7 (-137516808640053) box10544_4_gram5 box10544_4_gram6
private theorem box10544_4_gram4_checked : box10544_4_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram4_run box10544_4_gram4_left_eq box10544_4_gram4_right_eq box10544_4_gram5_checked box10544_4_gram6_checked

def box10544_4_gram2 : Tree 12 := .split 0 0x0 7 8 (68282247473649) box10544_4_gram3 box10544_4_gram4
private theorem box10544_4_gram2_checked : box10544_4_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_4_gram2_run box10544_4_gram2_left_eq box10544_4_gram2_right_eq box10544_4_gram3_checked box10544_4_gram4_checked

private theorem box10544_4_gram13_run : box10544_4_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_4_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_4_gram1_right

private def box10544_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram1_right 0 0 7 8 (68282247473649) false).map Grid.toRows)
private def box10544_4_gram13_left : Option (Grid 12) := box10544_4_gram13_leftRows.map Grid.ofRows
private theorem box10544_4_gram13_left_eq : splitChild? row10544Orientation.signs box10544_4_gram1_right 0 0 7 8 (68282247473649) false = box10544_4_gram13_left := by decide +kernel

private def box10544_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram1_right 0 0 7 8 (68282247473649) true).map Grid.toRows)
private def box10544_4_gram13_right : Option (Grid 12) := box10544_4_gram13_rightRows.map Grid.ofRows
private theorem box10544_4_gram13_right_eq : splitChild? row10544Orientation.signs box10544_4_gram1_right 0 0 7 8 (68282247473649) true = box10544_4_gram13_right := by decide +kernel

private def box10544_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram13_left.bind (run row10544Orientation.signs 24 0x926060877096907660b486949084976492b140b1b97164b0b48064988694978487b3b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_4_gram14_run0 : Option (Grid 12) := box10544_4_gram14_run0Rows.map Grid.ofRows
private theorem box10544_4_gram14_run0_eq : (box10544_4_gram13_left.bind (run row10544Orientation.signs 24 0x926060877096907660b486949084976492b140b1b97164b0b48064988694978487b3b183b07364b0b387b08770838173)) = box10544_4_gram14_run0 := by decide +kernel

private theorem box10544_4_gram14_run : box10544_4_gram13_left.bind (run row10544Orientation.signs 24 0x926060877096907660b486949084976492b140b1b97164b0b48064988694978487b3b183b07364b0b387b08770838173) = box10544_4_gram14_run0 :=
  box10544_4_gram14_run0_eq

def box10544_4_gram14 : Tree 12 := .close 24 0x926060877096907660b486949084976492b140b1b97164b0b48064988694978487b3b183b07364b0b387b08770838173
private theorem box10544_4_gram14_checked : box10544_4_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram14_run (by decide +kernel)

private theorem box10544_4_gram15_run : box10544_4_gram13_right.bind (run row10544Orientation.signs 0 0x0) = box10544_4_gram13_right :=
  run_from_zero row10544Orientation.signs 0 box10544_4_gram13_right

private def box10544_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram13_right 0 0 4 7 (-59263194585237) false).map Grid.toRows)
private def box10544_4_gram15_left : Option (Grid 12) := box10544_4_gram15_leftRows.map Grid.ofRows
private theorem box10544_4_gram15_left_eq : splitChild? row10544Orientation.signs box10544_4_gram13_right 0 0 4 7 (-59263194585237) false = box10544_4_gram15_left := by decide +kernel

private def box10544_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram13_right 0 0 4 7 (-59263194585237) true).map Grid.toRows)
private def box10544_4_gram15_right : Option (Grid 12) := box10544_4_gram15_rightRows.map Grid.ofRows
private theorem box10544_4_gram15_right_eq : splitChild? row10544Orientation.signs box10544_4_gram13_right 0 0 4 7 (-59263194585237) true = box10544_4_gram15_right := by decide +kernel

private theorem box10544_4_gram16_run : box10544_4_gram15_left.bind (run row10544Orientation.signs 0 0x0) = box10544_4_gram15_left :=
  run_from_zero row10544Orientation.signs 0 box10544_4_gram15_left

private def box10544_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram15_left 0 0 7 8 (91174383340237) false).map Grid.toRows)
private def box10544_4_gram16_left : Option (Grid 12) := box10544_4_gram16_leftRows.map Grid.ofRows
private theorem box10544_4_gram16_left_eq : splitChild? row10544Orientation.signs box10544_4_gram15_left 0 0 7 8 (91174383340237) false = box10544_4_gram16_left := by decide +kernel

private def box10544_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram15_left 0 0 7 8 (91174383340237) true).map Grid.toRows)
private def box10544_4_gram16_right : Option (Grid 12) := box10544_4_gram16_rightRows.map Grid.ofRows
private theorem box10544_4_gram16_right_eq : splitChild? row10544Orientation.signs box10544_4_gram15_left 0 0 7 8 (91174383340237) true = box10544_4_gram16_right := by decide +kernel

private def box10544_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram16_left.bind (run row10544Orientation.signs 28 0xb9868694649886946498869464988694649886946130649860b486946498869464988694649886946498869464b0b183b073b38770838173))).map Grid.toRows)
private def box10544_4_gram17_run0 : Option (Grid 12) := box10544_4_gram17_run0Rows.map Grid.ofRows
private theorem box10544_4_gram17_run0_eq : (box10544_4_gram16_left.bind (run row10544Orientation.signs 28 0xb9868694649886946498869464988694649886946130649860b486946498869464988694649886946498869464b0b183b073b38770838173)) = box10544_4_gram17_run0 := by decide +kernel

private theorem box10544_4_gram17_run : box10544_4_gram16_left.bind (run row10544Orientation.signs 28 0xb9868694649886946498869464988694649886946130649860b486946498869464988694649886946498869464b0b183b073b38770838173) = box10544_4_gram17_run0 :=
  box10544_4_gram17_run0_eq

private def box10544_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram17_run0 0 0 4 7 (-79942321913901) false).map Grid.toRows)
private def box10544_4_gram17_left : Option (Grid 12) := box10544_4_gram17_leftRows.map Grid.ofRows
private theorem box10544_4_gram17_left_eq : splitChild? row10544Orientation.signs box10544_4_gram17_run0 0 0 4 7 (-79942321913901) false = box10544_4_gram17_left := by decide +kernel

private def box10544_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram17_run0 0 0 4 7 (-79942321913901) true).map Grid.toRows)
private def box10544_4_gram17_right : Option (Grid 12) := box10544_4_gram17_rightRows.map Grid.ofRows
private theorem box10544_4_gram17_right_eq : splitChild? row10544Orientation.signs box10544_4_gram17_run0 0 0 4 7 (-79942321913901) true = box10544_4_gram17_right := by decide +kernel

private def box10544_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram17_left.bind (run row10544Orientation.signs 8 0x431040988094906292717296978492b1))).map Grid.toRows)
private def box10544_4_gram18_run0 : Option (Grid 12) := box10544_4_gram18_run0Rows.map Grid.ofRows
private theorem box10544_4_gram18_run0_eq : (box10544_4_gram17_left.bind (run row10544Orientation.signs 8 0x431040988094906292717296978492b1)) = box10544_4_gram18_run0 := by decide +kernel

private theorem box10544_4_gram18_run : box10544_4_gram17_left.bind (run row10544Orientation.signs 8 0x431040988094906292717296978492b1) = box10544_4_gram18_run0 :=
  box10544_4_gram18_run0_eq

def box10544_4_gram18 : Tree 12 := .close 8 0x431040988094906292717296978492b1
private theorem box10544_4_gram18_checked : box10544_4_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram18_run (by decide +kernel)

private def box10544_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram17_right.bind (run row10544Orientation.signs 17 0x7291927197617230213061203210219772967096907661b460b497849184817492b1))).map Grid.toRows)
private def box10544_4_gram19_run0 : Option (Grid 12) := box10544_4_gram19_run0Rows.map Grid.ofRows
private theorem box10544_4_gram19_run0_eq : (box10544_4_gram17_right.bind (run row10544Orientation.signs 17 0x7291927197617230213061203210219772967096907661b460b497849184817492b1)) = box10544_4_gram19_run0 := by decide +kernel

private theorem box10544_4_gram19_run : box10544_4_gram17_right.bind (run row10544Orientation.signs 17 0x7291927197617230213061203210219772967096907661b460b497849184817492b1) = box10544_4_gram19_run0 :=
  box10544_4_gram19_run0_eq

def box10544_4_gram19 : Tree 12 := .close 17 0x7291927197617230213061203210219772967096907661b460b497849184817492b1
private theorem box10544_4_gram19_checked : box10544_4_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram19_run (by decide +kernel)

def box10544_4_gram17 : Tree 12 := .split 28 0xb9868694649886946498869464988694649886946130649860b486946498869464988694649886946498869464b0b183b073b38770838173 4 7 (-79942321913901) box10544_4_gram18 box10544_4_gram19
private theorem box10544_4_gram17_checked : box10544_4_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box10544_4_gram17_run box10544_4_gram17_left_eq box10544_4_gram17_right_eq box10544_4_gram18_checked box10544_4_gram19_checked

private def box10544_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram16_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387))).map Grid.toRows)
private def box10544_4_gram20_run0 : Option (Grid 12) := box10544_4_gram20_run0Rows.map Grid.ofRows
private theorem box10544_4_gram20_run0_eq : (box10544_4_gram16_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387)) = box10544_4_gram20_run0 := by decide +kernel

private theorem box10544_4_gram20_run : box10544_4_gram16_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387) = box10544_4_gram20_run0 :=
  box10544_4_gram20_run0_eq

private def box10544_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram20_run0 0 0 4 7 (-79942321913901) false).map Grid.toRows)
private def box10544_4_gram20_left : Option (Grid 12) := box10544_4_gram20_leftRows.map Grid.ofRows
private theorem box10544_4_gram20_left_eq : splitChild? row10544Orientation.signs box10544_4_gram20_run0 0 0 4 7 (-79942321913901) false = box10544_4_gram20_left := by decide +kernel

private def box10544_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram20_run0 0 0 4 7 (-79942321913901) true).map Grid.toRows)
private def box10544_4_gram20_right : Option (Grid 12) := box10544_4_gram20_rightRows.map Grid.ofRows
private theorem box10544_4_gram20_right_eq : splitChild? row10544Orientation.signs box10544_4_gram20_run0 0 0 4 7 (-79942321913901) true = box10544_4_gram20_right := by decide +kernel

private def box10544_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram20_left.bind (run row10544Orientation.signs 24 0x906292319031324091309310431040984296906292b16498b98686946084649842b68694b183649864878674b1748174))).map Grid.toRows)
private def box10544_4_gram21_run0 : Option (Grid 12) := box10544_4_gram21_run0Rows.map Grid.ofRows
private theorem box10544_4_gram21_run0_eq : (box10544_4_gram20_left.bind (run row10544Orientation.signs 24 0x906292319031324091309310431040984296906292b16498b98686946084649842b68694b183649864878674b1748174)) = box10544_4_gram21_run0 := by decide +kernel

private theorem box10544_4_gram21_run : box10544_4_gram20_left.bind (run row10544Orientation.signs 24 0x906292319031324091309310431040984296906292b16498b98686946084649842b68694b183649864878674b1748174) = box10544_4_gram21_run0 :=
  box10544_4_gram21_run0_eq

def box10544_4_gram21 : Tree 12 := .close 24 0x906292319031324091309310431040984296906292b16498b98686946084649842b68694b183649864878674b1748174
private theorem box10544_4_gram21_checked : box10544_4_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram21_run (by decide +kernel)

private def box10544_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram20_right.bind (run row10544Orientation.signs 32 0x431040988094906292714031729660b49184817471838143439192714031431064987296918481747183814392b14391b97192714031431086b991848174b1837183b943814340314310403143b79784b1748174))).map Grid.toRows)
private def box10544_4_gram22_run0 : Option (Grid 12) := box10544_4_gram22_run0Rows.map Grid.ofRows
private theorem box10544_4_gram22_run0_eq : (box10544_4_gram20_right.bind (run row10544Orientation.signs 32 0x431040988094906292714031729660b49184817471838143439192714031431064987296918481747183814392b14391b97192714031431086b991848174b1837183b943814340314310403143b79784b1748174)) = box10544_4_gram22_run0 := by decide +kernel

private def box10544_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram22_run0.bind (run row10544Orientation.signs 10 0x431040988094906292714031729660b491848174))).map Grid.toRows)
private def box10544_4_gram22_run32 : Option (Grid 12) := box10544_4_gram22_run32Rows.map Grid.ofRows
private theorem box10544_4_gram22_run32_eq : (box10544_4_gram22_run0.bind (run row10544Orientation.signs 10 0x431040988094906292714031729660b491848174)) = box10544_4_gram22_run32 := by decide +kernel

private theorem box10544_4_gram22_run : box10544_4_gram20_right.bind (run row10544Orientation.signs 42 0x431040988094906292714031729660b49184817471838143439192714031431064987296918481747183814392b14391b97192714031431086b991848174b1837183b943814340314310403143b79784b1748174) = box10544_4_gram22_run32 :=
  run_from_eq row10544Orientation.signs 32 10 0x431040988094906292714031729660b49184817471838143439192714031431064987296918481747183814392b14391b97192714031431086b991848174b1837183b943814340314310403143b79784b1748174 box10544_4_gram22_run0_eq (box10544_4_gram22_run32_eq)

def box10544_4_gram22 : Tree 12 := .close 42 0x431040988094906292714031729660b49184817471838143439192714031431064987296918481747183814392b14391b97192714031431086b991848174b1837183b943814340314310403143b79784b1748174
private theorem box10544_4_gram22_checked : box10544_4_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram22_run (by decide +kernel)

def box10544_4_gram20 : Tree 12 := .split 5 0x649886b9b073b943b387 4 7 (-79942321913901) box10544_4_gram21 box10544_4_gram22
private theorem box10544_4_gram20_checked : box10544_4_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram20_run box10544_4_gram20_left_eq box10544_4_gram20_right_eq box10544_4_gram21_checked box10544_4_gram22_checked

def box10544_4_gram16 : Tree 12 := .split 0 0x0 7 8 (91174383340237) box10544_4_gram17 box10544_4_gram20
private theorem box10544_4_gram16_checked : box10544_4_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box10544_4_gram16_run box10544_4_gram16_left_eq box10544_4_gram16_right_eq box10544_4_gram17_checked box10544_4_gram20_checked

private def box10544_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram15_right.bind (run row10544Orientation.signs 7 0x80748073704340314310403143b7))).map Grid.toRows)
private def box10544_4_gram23_run0 : Option (Grid 12) := box10544_4_gram23_run0Rows.map Grid.ofRows
private theorem box10544_4_gram23_run0_eq : (box10544_4_gram15_right.bind (run row10544Orientation.signs 7 0x80748073704340314310403143b7)) = box10544_4_gram23_run0 := by decide +kernel

private theorem box10544_4_gram23_run : box10544_4_gram15_right.bind (run row10544Orientation.signs 7 0x80748073704340314310403143b7) = box10544_4_gram23_run0 :=
  box10544_4_gram23_run0_eq

def box10544_4_gram23 : Tree 12 := .close 7 0x80748073704340314310403143b7
private theorem box10544_4_gram23_checked : box10544_4_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram23_run (by decide +kernel)

def box10544_4_gram15 : Tree 12 := .split 0 0x0 4 7 (-59263194585237) box10544_4_gram16 box10544_4_gram23
private theorem box10544_4_gram15_checked : box10544_4_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram15_run box10544_4_gram15_left_eq box10544_4_gram15_right_eq box10544_4_gram16_checked box10544_4_gram23_checked

def box10544_4_gram13 : Tree 12 := .split 0 0x0 7 8 (68282247473649) box10544_4_gram14 box10544_4_gram15
private theorem box10544_4_gram13_checked : box10544_4_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram13_run box10544_4_gram13_left_eq box10544_4_gram13_right_eq box10544_4_gram14_checked box10544_4_gram15_checked

def box10544_4_gram1 : Tree 12 := .split 14 0xb04340314310403143106498b0734031431086b9b387708340314310 4 7 (-100621449242564) box10544_4_gram2 box10544_4_gram13
private theorem box10544_4_gram1_checked : box10544_4_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_4_gram1_run box10544_4_gram1_left_eq box10544_4_gram1_right_eq box10544_4_gram2_checked box10544_4_gram13_checked

private def box10544_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram0_right.bind (run row10544Orientation.signs 7 0x43104031431040314310649886b7))).map Grid.toRows)
private def box10544_4_gram24_run0 : Option (Grid 12) := box10544_4_gram24_run0Rows.map Grid.ofRows
private theorem box10544_4_gram24_run0_eq : (box10544_4_gram0_right.bind (run row10544Orientation.signs 7 0x43104031431040314310649886b7)) = box10544_4_gram24_run0 := by decide +kernel

private theorem box10544_4_gram24_run : box10544_4_gram0_right.bind (run row10544Orientation.signs 7 0x43104031431040314310649886b7) = box10544_4_gram24_run0 :=
  box10544_4_gram24_run0_eq

private def box10544_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram24_run0 0 0 4 7 (-76743359488820) false).map Grid.toRows)
private def box10544_4_gram24_left : Option (Grid 12) := box10544_4_gram24_leftRows.map Grid.ofRows
private theorem box10544_4_gram24_left_eq : splitChild? row10544Orientation.signs box10544_4_gram24_run0 0 0 4 7 (-76743359488820) false = box10544_4_gram24_left := by decide +kernel

private def box10544_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram24_run0 0 0 4 7 (-76743359488820) true).map Grid.toRows)
private def box10544_4_gram24_right : Option (Grid 12) := box10544_4_gram24_rightRows.map Grid.ofRows
private theorem box10544_4_gram24_right_eq : splitChild? row10544Orientation.signs box10544_4_gram24_run0 0 0 4 7 (-76743359488820) true = box10544_4_gram24_right := by decide +kernel

private def box10544_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram24_left.bind (run row10544Orientation.signs 22 0x2096608492314031324043b96498b38742b64296b98687948694927190316498648797849184867481747480))).map Grid.toRows)
private def box10544_4_gram25_run0 : Option (Grid 12) := box10544_4_gram25_run0Rows.map Grid.ofRows
private theorem box10544_4_gram25_run0_eq : (box10544_4_gram24_left.bind (run row10544Orientation.signs 22 0x2096608492314031324043b96498b38742b64296b98687948694927190316498648797849184867481747480)) = box10544_4_gram25_run0 := by decide +kernel

private theorem box10544_4_gram25_run : box10544_4_gram24_left.bind (run row10544Orientation.signs 22 0x2096608492314031324043b96498b38742b64296b98687948694927190316498648797849184867481747480) = box10544_4_gram25_run0 :=
  box10544_4_gram25_run0_eq

def box10544_4_gram25 : Tree 12 := .close 22 0x2096608492314031324043b96498b38742b64296b98687948694927190316498648797849184867481747480
private theorem box10544_4_gram25_checked : box10544_4_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram25_run (by decide +kernel)

private def box10544_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram24_right.bind (run row10544Orientation.signs 1 0x8794))).map Grid.toRows)
private def box10544_4_gram26_run0 : Option (Grid 12) := box10544_4_gram26_run0Rows.map Grid.ofRows
private theorem box10544_4_gram26_run0_eq : (box10544_4_gram24_right.bind (run row10544Orientation.signs 1 0x8794)) = box10544_4_gram26_run0 := by decide +kernel

private theorem box10544_4_gram26_run : box10544_4_gram24_right.bind (run row10544Orientation.signs 1 0x8794) = box10544_4_gram26_run0 :=
  box10544_4_gram26_run0_eq

private def box10544_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram26_run0 0 0 7 8 (146319053991139) false).map Grid.toRows)
private def box10544_4_gram26_left : Option (Grid 12) := box10544_4_gram26_leftRows.map Grid.ofRows
private theorem box10544_4_gram26_left_eq : splitChild? row10544Orientation.signs box10544_4_gram26_run0 0 0 7 8 (146319053991139) false = box10544_4_gram26_left := by decide +kernel

private def box10544_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram26_run0 0 0 7 8 (146319053991139) true).map Grid.toRows)
private def box10544_4_gram26_right : Option (Grid 12) := box10544_4_gram26_rightRows.map Grid.ofRows
private theorem box10544_4_gram26_right_eq : splitChild? row10544Orientation.signs box10544_4_gram26_run0 0 0 7 8 (146319053991139) true = box10544_4_gram26_right := by decide +kernel

private def box10544_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram26_left.bind (run row10544Orientation.signs 3 0xb943b3877083))).map Grid.toRows)
private def box10544_4_gram27_run0 : Option (Grid 12) := box10544_4_gram27_run0Rows.map Grid.ofRows
private theorem box10544_4_gram27_run0_eq : (box10544_4_gram26_left.bind (run row10544Orientation.signs 3 0xb943b3877083)) = box10544_4_gram27_run0 := by decide +kernel

private theorem box10544_4_gram27_run : box10544_4_gram26_left.bind (run row10544Orientation.signs 3 0xb943b3877083) = box10544_4_gram27_run0 :=
  box10544_4_gram27_run0_eq

private def box10544_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram27_run0 0 0 4 7 (-47324149708365) false).map Grid.toRows)
private def box10544_4_gram27_left : Option (Grid 12) := box10544_4_gram27_leftRows.map Grid.ofRows
private theorem box10544_4_gram27_left_eq : splitChild? row10544Orientation.signs box10544_4_gram27_run0 0 0 4 7 (-47324149708365) false = box10544_4_gram27_left := by decide +kernel

private def box10544_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram27_run0 0 0 4 7 (-47324149708365) true).map Grid.toRows)
private def box10544_4_gram27_right : Option (Grid 12) := box10544_4_gram27_rightRows.map Grid.ofRows
private theorem box10544_4_gram27_right_eq : splitChild? row10544Orientation.signs box10544_4_gram27_run0 0 0 4 7 (-47324149708365) true = box10544_4_gram27_right := by decide +kernel

private def box10544_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram27_left.bind (run row10544Orientation.signs 23 0xb4986498b98686946498869464988694906264988694608464988694927164988694718364986487978486748174))).map Grid.toRows)
private def box10544_4_gram28_run0 : Option (Grid 12) := box10544_4_gram28_run0Rows.map Grid.ofRows
private theorem box10544_4_gram28_run0_eq : (box10544_4_gram27_left.bind (run row10544Orientation.signs 23 0xb4986498b98686946498869464988694906264988694608464988694927164988694718364986487978486748174)) = box10544_4_gram28_run0 := by decide +kernel

private theorem box10544_4_gram28_run : box10544_4_gram27_left.bind (run row10544Orientation.signs 23 0xb4986498b98686946498869464988694906264988694608464988694927164988694718364986487978486748174) = box10544_4_gram28_run0 :=
  box10544_4_gram28_run0_eq

private def box10544_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram28_run0 0 0 7 8 (130192786598982) false).map Grid.toRows)
private def box10544_4_gram28_left : Option (Grid 12) := box10544_4_gram28_leftRows.map Grid.ofRows
private theorem box10544_4_gram28_left_eq : splitChild? row10544Orientation.signs box10544_4_gram28_run0 0 0 7 8 (130192786598982) false = box10544_4_gram28_left := by decide +kernel

private def box10544_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_4_gram28_run0 0 0 7 8 (130192786598982) true).map Grid.toRows)
private def box10544_4_gram28_right : Option (Grid 12) := box10544_4_gram28_rightRows.map Grid.ofRows
private theorem box10544_4_gram28_right_eq : splitChild? row10544Orientation.signs box10544_4_gram28_run0 0 0 7 8 (130192786598982) true = box10544_4_gram28_right := by decide +kernel

private def box10544_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram28_left.bind (run row10544Orientation.signs 32 0x4310409843b7809480739062709192314031324091304310421093b8b49843b790848073b943906270919271903140314310b49843b742967183b94381434031431093b8b498649843b7b9868694b94390629271403172a8b498649843b7b387b9868694))).map Grid.toRows)
private def box10544_4_gram29_run0 : Option (Grid 12) := box10544_4_gram29_run0Rows.map Grid.ofRows
private theorem box10544_4_gram29_run0_eq : (box10544_4_gram28_left.bind (run row10544Orientation.signs 32 0x4310409843b7809480739062709192314031324091304310421093b8b49843b790848073b943906270919271903140314310b49843b742967183b94381434031431093b8b498649843b7b9868694b94390629271403172a8b498649843b7b387b9868694)) = box10544_4_gram29_run0 := by decide +kernel

private def box10544_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram29_run0.bind (run row10544Orientation.signs 18 0x4310409843b7809480739062709192314031324091304310421093b8b49843b790848073))).map Grid.toRows)
private def box10544_4_gram29_run32 : Option (Grid 12) := box10544_4_gram29_run32Rows.map Grid.ofRows
private theorem box10544_4_gram29_run32_eq : (box10544_4_gram29_run0.bind (run row10544Orientation.signs 18 0x4310409843b7809480739062709192314031324091304310421093b8b49843b790848073)) = box10544_4_gram29_run32 := by decide +kernel

private theorem box10544_4_gram29_run : box10544_4_gram28_left.bind (run row10544Orientation.signs 50 0x4310409843b7809480739062709192314031324091304310421093b8b49843b790848073b943906270919271903140314310b49843b742967183b94381434031431093b8b498649843b7b9868694b94390629271403172a8b498649843b7b387b9868694) = box10544_4_gram29_run32 :=
  run_from_eq row10544Orientation.signs 32 18 0x4310409843b7809480739062709192314031324091304310421093b8b49843b790848073b943906270919271903140314310b49843b742967183b94381434031431093b8b498649843b7b9868694b94390629271403172a8b498649843b7b387b9868694 box10544_4_gram29_run0_eq (box10544_4_gram29_run32_eq)

def box10544_4_gram29 : Tree 12 := .close 50 0x4310409843b7809480739062709192314031324091304310421093b8b49843b790848073b943906270919271903140314310b49843b742967183b94381434031431093b8b498649843b7b9868694b94390629271403172a8b498649843b7b387b9868694
private theorem box10544_4_gram29_checked : box10544_4_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box10544_4_gram29_run (by decide +kernel)

private def box10544_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram28_right.bind (run row10544Orientation.signs 13 0x90848073906270919271403143b972a8b387b986978486747183))).map Grid.toRows)
private def box10544_4_gram30_run0 : Option (Grid 12) := box10544_4_gram30_run0Rows.map Grid.ofRows
private theorem box10544_4_gram30_run0_eq : (box10544_4_gram28_right.bind (run row10544Orientation.signs 13 0x90848073906270919271403143b972a8b387b986978486747183)) = box10544_4_gram30_run0 := by decide +kernel

private theorem box10544_4_gram30_run : box10544_4_gram28_right.bind (run row10544Orientation.signs 13 0x90848073906270919271403143b972a8b387b986978486747183) = box10544_4_gram30_run0 :=
  box10544_4_gram30_run0_eq

def box10544_4_gram30 : Tree 12 := .close 13 0x90848073906270919271403143b972a8b387b986978486747183
private theorem box10544_4_gram30_checked : box10544_4_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram30_run (by decide +kernel)

def box10544_4_gram28 : Tree 12 := .split 23 0xb4986498b98686946498869464988694906264988694608464988694927164988694718364986487978486748174 7 8 (130192786598982) box10544_4_gram29 box10544_4_gram30
private theorem box10544_4_gram28_checked : box10544_4_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box10544_4_gram28_run box10544_4_gram28_left_eq box10544_4_gram28_right_eq box10544_4_gram29_checked box10544_4_gram30_checked

private def box10544_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram27_right.bind (run row10544Orientation.signs 23 0x9062923121703240723021304310421090846074709370434031324043104210649890846084403186b943b742a7))).map Grid.toRows)
private def box10544_4_gram31_run0 : Option (Grid 12) := box10544_4_gram31_run0Rows.map Grid.ofRows
private theorem box10544_4_gram31_run0_eq : (box10544_4_gram27_right.bind (run row10544Orientation.signs 23 0x9062923121703240723021304310421090846074709370434031324043104210649890846084403186b943b742a7)) = box10544_4_gram31_run0 := by decide +kernel

private theorem box10544_4_gram31_run : box10544_4_gram27_right.bind (run row10544Orientation.signs 23 0x9062923121703240723021304310421090846074709370434031324043104210649890846084403186b943b742a7) = box10544_4_gram31_run0 :=
  box10544_4_gram31_run0_eq

def box10544_4_gram31 : Tree 12 := .close 23 0x9062923121703240723021304310421090846074709370434031324043104210649890846084403186b943b742a7
private theorem box10544_4_gram31_checked : box10544_4_gram31.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram31_run (by decide +kernel)

def box10544_4_gram27 : Tree 12 := .split 3 0xb943b3877083 4 7 (-47324149708365) box10544_4_gram28 box10544_4_gram31
private theorem box10544_4_gram27_checked : box10544_4_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box10544_4_gram27_run box10544_4_gram27_left_eq box10544_4_gram27_right_eq box10544_4_gram28_checked box10544_4_gram31_checked

private def box10544_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_4_gram26_right.bind (run row10544Orientation.signs 24 0x432032ba43b942b6a2964296b986ba65b2658694b9439271403143b872a8649886a765a7ba87a987a6876487b3879784))).map Grid.toRows)
private def box10544_4_gram32_run0 : Option (Grid 12) := box10544_4_gram32_run0Rows.map Grid.ofRows
private theorem box10544_4_gram32_run0_eq : (box10544_4_gram26_right.bind (run row10544Orientation.signs 24 0x432032ba43b942b6a2964296b986ba65b2658694b9439271403143b872a8649886a765a7ba87a987a6876487b3879784)) = box10544_4_gram32_run0 := by decide +kernel

private theorem box10544_4_gram32_run : box10544_4_gram26_right.bind (run row10544Orientation.signs 24 0x432032ba43b942b6a2964296b986ba65b2658694b9439271403143b872a8649886a765a7ba87a987a6876487b3879784) = box10544_4_gram32_run0 :=
  box10544_4_gram32_run0_eq

def box10544_4_gram32 : Tree 12 := .close 24 0x432032ba43b942b6a2964296b986ba65b2658694b9439271403143b872a8649886a765a7ba87a987a6876487b3879784
private theorem box10544_4_gram32_checked : box10544_4_gram32.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box10544_4_gram32_run (by decide +kernel)

def box10544_4_gram26 : Tree 12 := .split 1 0x8794 7 8 (146319053991139) box10544_4_gram27 box10544_4_gram32
private theorem box10544_4_gram26_checked : box10544_4_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram26_run box10544_4_gram26_left_eq box10544_4_gram26_right_eq box10544_4_gram27_checked box10544_4_gram32_checked

def box10544_4_gram24 : Tree 12 := .split 7 0x43104031431040314310649886b7 4 7 (-76743359488820) box10544_4_gram25 box10544_4_gram26
private theorem box10544_4_gram24_checked : box10544_4_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_4_gram24_run box10544_4_gram24_left_eq box10544_4_gram24_right_eq box10544_4_gram25_checked box10544_4_gram26_checked

def box10544_4_gram0 : Tree 12 := .split 21 0x40312130431032104031213043103210b26565b2903140312130321082b6b26543919041403121303210 7 8 (114066519206825) box10544_4_gram1 box10544_4_gram24
private theorem box10544_4_gram0_checked : box10544_4_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_4_start = true :=
  Tree.checkToFrom_split_eq box10544_4_gram0_run box10544_4_gram0_left_eq box10544_4_gram0_right_eq box10544_4_gram1_checked box10544_4_gram24_checked

def box10544_4 : CoherenceTree 12 := .box box10544_4_gram0

theorem box10544_4_checked : box10544_4.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10544_4_gram0)
    box10544_4_start_eq box10544_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
