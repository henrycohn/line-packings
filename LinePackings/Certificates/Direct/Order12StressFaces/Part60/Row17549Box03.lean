module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17549_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box17549_3_start : Option (Grid 12) := box17549_3_startRows.map Grid.ofRows
private theorem box17549_3_start_eq : (some (angleStart row17549Pattern row17549Cuts (204896190859312, 205265626766245))) = box17549_3_start := by decide +kernel

private def box17549_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_start.bind (run row17549Orientation.signs 4 0x2130321097a52130))).map Grid.toRows)
private def box17549_3_gram0_run0 : Option (Grid 12) := box17549_3_gram0_run0Rows.map Grid.ofRows
private theorem box17549_3_gram0_run0_eq : (box17549_3_start.bind (run row17549Orientation.signs 4 0x2130321097a52130)) = box17549_3_gram0_run0 := by decide +kernel

private theorem box17549_3_gram0_run : box17549_3_start.bind (run row17549Orientation.signs 4 0x2130321097a52130) = box17549_3_gram0_run0 :=
  box17549_3_gram0_run0_eq

private def box17549_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram0_run0 0 0 1 5 (113378073571005) false).map Grid.toRows)
private def box17549_3_gram0_left : Option (Grid 12) := box17549_3_gram0_leftRows.map Grid.ofRows
private theorem box17549_3_gram0_left_eq : splitChild? row17549Orientation.signs box17549_3_gram0_run0 0 0 1 5 (113378073571005) false = box17549_3_gram0_left := by decide +kernel

private def box17549_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram0_run0 0 0 1 5 (113378073571005) true).map Grid.toRows)
private def box17549_3_gram0_right : Option (Grid 12) := box17549_3_gram0_rightRows.map Grid.ofRows
private theorem box17549_3_gram0_right_eq : splitChild? row17549Orientation.signs box17549_3_gram0_run0 0 0 1 5 (113378073571005) true = box17549_3_gram0_right := by decide +kernel

private def box17549_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram0_left.bind (run row17549Orientation.signs 11 0x215442656452426564b26452426564b26452426564b2))).map Grid.toRows)
private def box17549_3_gram1_run0 : Option (Grid 12) := box17549_3_gram1_run0Rows.map Grid.ofRows
private theorem box17549_3_gram1_run0_eq : (box17549_3_gram0_left.bind (run row17549Orientation.signs 11 0x215442656452426564b26452426564b26452426564b2)) = box17549_3_gram1_run0 := by decide +kernel

private theorem box17549_3_gram1_run : box17549_3_gram0_left.bind (run row17549Orientation.signs 11 0x215442656452426564b26452426564b26452426564b2) = box17549_3_gram1_run0 :=
  box17549_3_gram1_run0_eq

private def box17549_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram1_run0 0 0 1 2 (70613455321191) false).map Grid.toRows)
private def box17549_3_gram1_left : Option (Grid 12) := box17549_3_gram1_leftRows.map Grid.ofRows
private theorem box17549_3_gram1_left_eq : splitChild? row17549Orientation.signs box17549_3_gram1_run0 0 0 1 2 (70613455321191) false = box17549_3_gram1_left := by decide +kernel

private def box17549_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram1_run0 0 0 1 2 (70613455321191) true).map Grid.toRows)
private def box17549_3_gram1_right : Option (Grid 12) := box17549_3_gram1_rightRows.map Grid.ofRows
private theorem box17549_3_gram1_right_eq : splitChild? row17549Orientation.signs box17549_3_gram1_run0 0 0 1 2 (70613455321191) true = box17549_3_gram1_right := by decide +kernel

private def box17549_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram1_left.bind (run row17549Orientation.signs 26 0xa875859385b1a85198515341852153214321324021b551b2b562516285b182b1b2614031b5218521432161b26152b14282b13241))).map Grid.toRows)
private def box17549_3_gram2_run0 : Option (Grid 12) := box17549_3_gram2_run0Rows.map Grid.ofRows
private theorem box17549_3_gram2_run0_eq : (box17549_3_gram1_left.bind (run row17549Orientation.signs 26 0xa875859385b1a85198515341852153214321324021b551b2b562516285b182b1b2614031b5218521432161b26152b14282b13241)) = box17549_3_gram2_run0 := by decide +kernel

private theorem box17549_3_gram2_run : box17549_3_gram1_left.bind (run row17549Orientation.signs 26 0xa875859385b1a85198515341852153214321324021b551b2b562516285b182b1b2614031b5218521432161b26152b14282b13241) = box17549_3_gram2_run0 :=
  box17549_3_gram2_run0_eq

def box17549_3_gram2 : Tree 12 := .close 26 0xa875859385b1a85198515341852153214321324021b551b2b562516285b182b1b2614031b5218521432161b26152b14282b13241
private theorem box17549_3_gram2_checked : box17549_3_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_3_gram2_run (by decide +kernel)

private def box17549_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210))).map Grid.toRows)
private def box17549_3_gram3_run0 : Option (Grid 12) := box17549_3_gram3_run0Rows.map Grid.ofRows
private theorem box17549_3_gram3_run0_eq : (box17549_3_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210)) = box17549_3_gram3_run0 := by decide +kernel

private theorem box17549_3_gram3_run : box17549_3_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210) = box17549_3_gram3_run0 :=
  box17549_3_gram3_run0_eq

def box17549_3_gram3 : Tree 12 := .close 6 0x652121b661b2615221303210
private theorem box17549_3_gram3_checked : box17549_3_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_3_gram3_run (by decide +kernel)

def box17549_3_gram1 : Tree 12 := .split 11 0x215442656452426564b26452426564b26452426564b2 1 2 (70613455321191) box17549_3_gram2 box17549_3_gram3
private theorem box17549_3_gram1_checked : box17549_3_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_3_gram1_run box17549_3_gram1_left_eq box17549_3_gram1_right_eq box17549_3_gram2_checked box17549_3_gram3_checked

private def box17549_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram0_right.bind (run row17549Orientation.signs 17 0x426564b26452426564b26452426564b26452426564b26452426564b26452426564b2))).map Grid.toRows)
private def box17549_3_gram4_run0 : Option (Grid 12) := box17549_3_gram4_run0Rows.map Grid.ofRows
private theorem box17549_3_gram4_run0_eq : (box17549_3_gram0_right.bind (run row17549Orientation.signs 17 0x426564b26452426564b26452426564b26452426564b26452426564b26452426564b2)) = box17549_3_gram4_run0 := by decide +kernel

private theorem box17549_3_gram4_run : box17549_3_gram0_right.bind (run row17549Orientation.signs 17 0x426564b26452426564b26452426564b26452426564b26452426564b26452426564b2) = box17549_3_gram4_run0 :=
  box17549_3_gram4_run0_eq

private def box17549_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram4_run0 0 0 1 2 (83458715433106) false).map Grid.toRows)
private def box17549_3_gram4_left : Option (Grid 12) := box17549_3_gram4_leftRows.map Grid.ofRows
private theorem box17549_3_gram4_left_eq : splitChild? row17549Orientation.signs box17549_3_gram4_run0 0 0 1 2 (83458715433106) false = box17549_3_gram4_left := by decide +kernel

private def box17549_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram4_run0 0 0 1 2 (83458715433106) true).map Grid.toRows)
private def box17549_3_gram4_right : Option (Grid 12) := box17549_3_gram4_rightRows.map Grid.ofRows
private theorem box17549_3_gram4_right_eq : splitChild? row17549Orientation.signs box17549_3_gram4_run0 0 0 1 2 (83458715433106) true = box17549_3_gram4_right := by decide +kernel

private def box17549_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram4_left.bind (run row17549Orientation.signs 14 0x32404031432132404031432132404031432132404031432140213210))).map Grid.toRows)
private def box17549_3_gram5_run0 : Option (Grid 12) := box17549_3_gram5_run0Rows.map Grid.ofRows
private theorem box17549_3_gram5_run0_eq : (box17549_3_gram4_left.bind (run row17549Orientation.signs 14 0x32404031432132404031432132404031432132404031432140213210)) = box17549_3_gram5_run0 := by decide +kernel

private theorem box17549_3_gram5_run : box17549_3_gram4_left.bind (run row17549Orientation.signs 14 0x32404031432132404031432132404031432132404031432140213210) = box17549_3_gram5_run0 :=
  box17549_3_gram5_run0_eq

private def box17549_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram5_run0 0 0 1 5 (159321850168625) false).map Grid.toRows)
private def box17549_3_gram5_left : Option (Grid 12) := box17549_3_gram5_leftRows.map Grid.ofRows
private theorem box17549_3_gram5_left_eq : splitChild? row17549Orientation.signs box17549_3_gram5_run0 0 0 1 5 (159321850168625) false = box17549_3_gram5_left := by decide +kernel

private def box17549_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram5_run0 0 0 1 5 (159321850168625) true).map Grid.toRows)
private def box17549_3_gram5_right : Option (Grid 12) := box17549_3_gram5_rightRows.map Grid.ofRows
private theorem box17549_3_gram5_right_eq : splitChild? row17549Orientation.signs box17549_3_gram5_run0 0 0 1 5 (159321850168625) true = box17549_3_gram5_right := by decide +kernel

private def box17549_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram5_left.bind (run row17549Orientation.signs 7 0xb154b521b154b521b1545341b521))).map Grid.toRows)
private def box17549_3_gram6_run0 : Option (Grid 12) := box17549_3_gram6_run0Rows.map Grid.ofRows
private theorem box17549_3_gram6_run0_eq : (box17549_3_gram5_left.bind (run row17549Orientation.signs 7 0xb154b521b154b521b1545341b521)) = box17549_3_gram6_run0 := by decide +kernel

private theorem box17549_3_gram6_run : box17549_3_gram5_left.bind (run row17549Orientation.signs 7 0xb154b521b154b521b1545341b521) = box17549_3_gram6_run0 :=
  box17549_3_gram6_run0_eq

private def box17549_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram6_run0 0 0 1 2 (50143490294874) false).map Grid.toRows)
private def box17549_3_gram6_left : Option (Grid 12) := box17549_3_gram6_leftRows.map Grid.ofRows
private theorem box17549_3_gram6_left_eq : splitChild? row17549Orientation.signs box17549_3_gram6_run0 0 0 1 2 (50143490294874) false = box17549_3_gram6_left := by decide +kernel

private def box17549_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram6_run0 0 0 1 2 (50143490294874) true).map Grid.toRows)
private def box17549_3_gram6_right : Option (Grid 12) := box17549_3_gram6_rightRows.map Grid.ofRows
private theorem box17549_3_gram6_right_eq : splitChild? row17549Orientation.signs box17549_3_gram6_run0 0 0 1 2 (50143490294874) true = box17549_3_gram6_right := by decide +kernel

private def box17549_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram6_left.bind (run row17549Orientation.signs 12 0x324121303287739582b1b261534132415321432161204210))).map Grid.toRows)
private def box17549_3_gram7_run0 : Option (Grid 12) := box17549_3_gram7_run0Rows.map Grid.ofRows
private theorem box17549_3_gram7_run0_eq : (box17549_3_gram6_left.bind (run row17549Orientation.signs 12 0x324121303287739582b1b261534132415321432161204210)) = box17549_3_gram7_run0 := by decide +kernel

private theorem box17549_3_gram7_run : box17549_3_gram6_left.bind (run row17549Orientation.signs 12 0x324121303287739582b1b261534132415321432161204210) = box17549_3_gram7_run0 :=
  box17549_3_gram7_run0_eq

def box17549_3_gram7 : Tree 12 := .close 12 0x324121303287739582b1b261534132415321432161204210
private theorem box17549_3_gram7_checked : box17549_3_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box17549_3_gram7_run (by decide +kernel)

private def box17549_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram6_right.bind (run row17549Orientation.signs 6 0x3287739582b1532182303210))).map Grid.toRows)
private def box17549_3_gram8_run0 : Option (Grid 12) := box17549_3_gram8_run0Rows.map Grid.ofRows
private theorem box17549_3_gram8_run0_eq : (box17549_3_gram6_right.bind (run row17549Orientation.signs 6 0x3287739582b1532182303210)) = box17549_3_gram8_run0 := by decide +kernel

private theorem box17549_3_gram8_run : box17549_3_gram6_right.bind (run row17549Orientation.signs 6 0x3287739582b1532182303210) = box17549_3_gram8_run0 :=
  box17549_3_gram8_run0_eq

def box17549_3_gram8 : Tree 12 := .close 6 0x3287739582b1532182303210
private theorem box17549_3_gram8_checked : box17549_3_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box17549_3_gram8_run (by decide +kernel)

def box17549_3_gram6 : Tree 12 := .split 7 0xb154b521b154b521b1545341b521 1 2 (50143490294874) box17549_3_gram7 box17549_3_gram8
private theorem box17549_3_gram6_checked : box17549_3_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_3_gram6_run box17549_3_gram6_left_eq box17549_3_gram6_right_eq box17549_3_gram7_checked box17549_3_gram8_checked

private def box17549_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram5_right.bind (run row17549Orientation.signs 14 0x403143213240b0834031432132408072b342b14282b1402170952154))).map Grid.toRows)
private def box17549_3_gram9_run0 : Option (Grid 12) := box17549_3_gram9_run0Rows.map Grid.ofRows
private theorem box17549_3_gram9_run0_eq : (box17549_3_gram5_right.bind (run row17549Orientation.signs 14 0x403143213240b0834031432132408072b342b14282b1402170952154)) = box17549_3_gram9_run0 := by decide +kernel

private theorem box17549_3_gram9_run : box17549_3_gram5_right.bind (run row17549Orientation.signs 14 0x403143213240b0834031432132408072b342b14282b1402170952154) = box17549_3_gram9_run0 :=
  box17549_3_gram9_run0_eq

private def box17549_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram9_run0 0 0 1 2 (53243999563951) false).map Grid.toRows)
private def box17549_3_gram9_left : Option (Grid 12) := box17549_3_gram9_leftRows.map Grid.ofRows
private theorem box17549_3_gram9_left_eq : splitChild? row17549Orientation.signs box17549_3_gram9_run0 0 0 1 2 (53243999563951) false = box17549_3_gram9_left := by decide +kernel

private def box17549_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_3_gram9_run0 0 0 1 2 (53243999563951) true).map Grid.toRows)
private def box17549_3_gram9_right : Option (Grid 12) := box17549_3_gram9_rightRows.map Grid.ofRows
private theorem box17549_3_gram9_right_eq : splitChild? row17549Orientation.signs box17549_3_gram9_run0 0 0 1 2 (53243999563951) true = box17549_3_gram9_right := by decide +kernel

private def box17549_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram9_left.bind (run row17549Orientation.signs 32 0xb1727132b78171a4b783a143b14274324321324073b8b795a3957395b5642154425364b26452b2614031b321532143214021b960324053102154b0834253b342b1425142b042b261534132414031b32153214321502140213240612051204210))).map Grid.toRows)
private def box17549_3_gram10_run0 : Option (Grid 12) := box17549_3_gram10_run0Rows.map Grid.ofRows
private theorem box17549_3_gram10_run0_eq : (box17549_3_gram9_left.bind (run row17549Orientation.signs 32 0xb1727132b78171a4b783a143b14274324321324073b8b795a3957395b5642154425364b26452b2614031b321532143214021b960324053102154b0834253b342b1425142b042b261534132414031b32153214321502140213240612051204210)) = box17549_3_gram10_run0 := by decide +kernel

private def box17549_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram10_run0.bind (run row17549Orientation.signs 16 0xb1727132b78171a4b783a143b14274324321324073b8b795a3957395b5642154))).map Grid.toRows)
private def box17549_3_gram10_run32 : Option (Grid 12) := box17549_3_gram10_run32Rows.map Grid.ofRows
private theorem box17549_3_gram10_run32_eq : (box17549_3_gram10_run0.bind (run row17549Orientation.signs 16 0xb1727132b78171a4b783a143b14274324321324073b8b795a3957395b5642154)) = box17549_3_gram10_run32 := by decide +kernel

private theorem box17549_3_gram10_run : box17549_3_gram9_left.bind (run row17549Orientation.signs 48 0xb1727132b78171a4b783a143b14274324321324073b8b795a3957395b5642154425364b26452b2614031b321532143214021b960324053102154b0834253b342b1425142b042b261534132414031b32153214321502140213240612051204210) = box17549_3_gram10_run32 :=
  run_from_eq row17549Orientation.signs 32 16 0xb1727132b78171a4b783a143b14274324321324073b8b795a3957395b5642154425364b26452b2614031b321532143214021b960324053102154b0834253b342b1425142b042b261534132414031b32153214321502140213240612051204210 box17549_3_gram10_run0_eq (box17549_3_gram10_run32_eq)

def box17549_3_gram10 : Tree 12 := .close 48 0xb1727132b78171a4b783a143b14274324321324073b8b795a3957395b5642154425364b26452b2614031b321532143214021b960324053102154b0834253b342b1425142b042b261534132414031b32153214321502140213240612051204210
private theorem box17549_3_gram10_checked : box17549_3_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box17549_3_gram10_run (by decide +kernel)

private def box17549_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram9_right.bind (run row17549Orientation.signs 32 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375b732b78173b871a47182b732743282b173b8b732b96073b8b083a143b342b142b732b021a395b08342537382803282b1a3418231b32153214321532071203210))).map Grid.toRows)
private def box17549_3_gram11_run0 : Option (Grid 12) := box17549_3_gram11_run0Rows.map Grid.ofRows
private theorem box17549_3_gram11_run0_eq : (box17549_3_gram9_right.bind (run row17549Orientation.signs 32 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375b732b78173b871a47182b732743282b173b8b732b96073b8b083a143b342b142b732b021a395b08342537382803282b1a3418231b32153214321532071203210)) = box17549_3_gram11_run0 := by decide +kernel

private def box17549_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram11_run0.bind (run row17549Orientation.signs 32 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375))).map Grid.toRows)
private def box17549_3_gram11_run32 : Option (Grid 12) := box17549_3_gram11_run32Rows.map Grid.ofRows
private theorem box17549_3_gram11_run32_eq : (box17549_3_gram11_run0.bind (run row17549Orientation.signs 32 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375)) = box17549_3_gram11_run32 := by decide +kernel

private def box17549_3_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram11_run32.bind (run row17549Orientation.signs 14 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b960))).map Grid.toRows)
private def box17549_3_gram11_run64 : Option (Grid 12) := box17549_3_gram11_run64Rows.map Grid.ofRows
private theorem box17549_3_gram11_run64_eq : (box17549_3_gram11_run32.bind (run row17549Orientation.signs 14 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b960)) = box17549_3_gram11_run64 := by decide +kernel

private theorem box17549_3_gram11_run : box17549_3_gram9_right.bind (run row17549Orientation.signs 78 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375b732b78173b871a47182b732743282b173b8b732b96073b8b083a143b342b142b732b021a395b08342537382803282b1a3418231b32153214321532071203210) = box17549_3_gram11_run64 :=
  run_from_eq row17549Orientation.signs 32 46 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375b732b78173b871a47182b732743282b173b8b732b96073b8b083a143b342b142b732b021a395b08342537382803282b1a3418231b32153214321532071203210 box17549_3_gram11_run0_eq (run_from_eq row17549Orientation.signs 32 14 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375 box17549_3_gram11_run32_eq (box17549_3_gram11_run64_eq))

def box17549_3_gram11 : Tree 12 := .close 78 0xb971b721b96071b9b09797a59173975371b270b2b1427532b781b96073b891b7b09797a571a4425371b270b2753274327032b781b72173b8539797a571a49753a143753274327132b72173b8a37571a4a143b7327432713273b8a375b732b78173b871a47182b732743282b173b8b732b96073b8b083a143b342b142b732b021a395b08342537382803282b1a3418231b32153214321532071203210
private theorem box17549_3_gram11_checked : box17549_3_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box17549_3_gram11_run (by decide +kernel)

def box17549_3_gram9 : Tree 12 := .split 14 0x403143213240b0834031432132408072b342b14282b1402170952154 1 2 (53243999563951) box17549_3_gram10 box17549_3_gram11
private theorem box17549_3_gram9_checked : box17549_3_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_3_gram9_run box17549_3_gram9_left_eq box17549_3_gram9_right_eq box17549_3_gram10_checked box17549_3_gram11_checked

def box17549_3_gram5 : Tree 12 := .split 14 0x32404031432132404031432132404031432132404031432140213210 1 5 (159321850168625) box17549_3_gram6 box17549_3_gram9
private theorem box17549_3_gram5_checked : box17549_3_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_3_gram5_run box17549_3_gram5_left_eq box17549_3_gram5_right_eq box17549_3_gram6_checked box17549_3_gram9_checked

private def box17549_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_3_gram4_right.bind (run row17549Orientation.signs 7 0x21b882312130321082b121303210))).map Grid.toRows)
private def box17549_3_gram12_run0 : Option (Grid 12) := box17549_3_gram12_run0Rows.map Grid.ofRows
private theorem box17549_3_gram12_run0_eq : (box17549_3_gram4_right.bind (run row17549Orientation.signs 7 0x21b882312130321082b121303210)) = box17549_3_gram12_run0 := by decide +kernel

private theorem box17549_3_gram12_run : box17549_3_gram4_right.bind (run row17549Orientation.signs 7 0x21b882312130321082b121303210) = box17549_3_gram12_run0 :=
  box17549_3_gram12_run0_eq

def box17549_3_gram12 : Tree 12 := .close 7 0x21b882312130321082b121303210
private theorem box17549_3_gram12_checked : box17549_3_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box17549_3_gram12_run (by decide +kernel)

def box17549_3_gram4 : Tree 12 := .split 17 0x426564b26452426564b26452426564b26452426564b26452426564b26452426564b2 1 2 (83458715433106) box17549_3_gram5 box17549_3_gram12
private theorem box17549_3_gram4_checked : box17549_3_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_3_gram4_run box17549_3_gram4_left_eq box17549_3_gram4_right_eq box17549_3_gram5_checked box17549_3_gram12_checked

def box17549_3_gram0 : Tree 12 := .split 4 0x2130321097a52130 1 5 (113378073571005) box17549_3_gram1 box17549_3_gram4
private theorem box17549_3_gram0_checked : box17549_3_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_3_start = true :=
  Tree.checkToFrom_split_eq box17549_3_gram0_run box17549_3_gram0_left_eq box17549_3_gram0_right_eq box17549_3_gram1_checked box17549_3_gram4_checked

def box17549_3 : CoherenceTree 12 := .box box17549_3_gram0

theorem box17549_3_checked : box17549_3.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box17549_3_gram0)
    box17549_3_start_eq box17549_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
