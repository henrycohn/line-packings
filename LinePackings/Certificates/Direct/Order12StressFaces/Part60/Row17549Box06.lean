module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17549_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17549_6_start : Option (Grid 12) := box17549_6_startRows.map Grid.ofRows
private theorem box17549_6_start_eq : (some (angleStart row17549Pattern row17549Cuts (206004498580110, 206373934487043))) = box17549_6_start := by decide +kernel

private def box17549_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_start.bind (run row17549Orientation.signs 4 0x2130321097a52130))).map Grid.toRows)
private def box17549_6_gram0_run0 : Option (Grid 12) := box17549_6_gram0_run0Rows.map Grid.ofRows
private theorem box17549_6_gram0_run0_eq : (box17549_6_start.bind (run row17549Orientation.signs 4 0x2130321097a52130)) = box17549_6_gram0_run0 := by decide +kernel

private theorem box17549_6_gram0_run : box17549_6_start.bind (run row17549Orientation.signs 4 0x2130321097a52130) = box17549_6_gram0_run0 :=
  box17549_6_gram0_run0_eq

private def box17549_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram0_run0 0 0 1 5 (115447380884958) false).map Grid.toRows)
private def box17549_6_gram0_left : Option (Grid 12) := box17549_6_gram0_leftRows.map Grid.ofRows
private theorem box17549_6_gram0_left_eq : splitChild? row17549Orientation.signs box17549_6_gram0_run0 0 0 1 5 (115447380884958) false = box17549_6_gram0_left := by decide +kernel

private def box17549_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram0_run0 0 0 1 5 (115447380884958) true).map Grid.toRows)
private def box17549_6_gram0_right : Option (Grid 12) := box17549_6_gram0_rightRows.map Grid.ofRows
private theorem box17549_6_gram0_right_eq : splitChild? row17549Orientation.signs box17549_6_gram0_run0 0 0 1 5 (115447380884958) true = box17549_6_gram0_right := by decide +kernel

private def box17549_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram0_left.bind (run row17549Orientation.signs 18 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b2))).map Grid.toRows)
private def box17549_6_gram1_run0 : Option (Grid 12) := box17549_6_gram1_run0Rows.map Grid.ofRows
private theorem box17549_6_gram1_run0_eq : (box17549_6_gram0_left.bind (run row17549Orientation.signs 18 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b2)) = box17549_6_gram1_run0 := by decide +kernel

private theorem box17549_6_gram1_run : box17549_6_gram0_left.bind (run row17549Orientation.signs 18 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b2) = box17549_6_gram1_run0 :=
  box17549_6_gram1_run0_eq

private def box17549_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram1_run0 0 0 1 2 (74304679892845) false).map Grid.toRows)
private def box17549_6_gram1_left : Option (Grid 12) := box17549_6_gram1_leftRows.map Grid.ofRows
private theorem box17549_6_gram1_left_eq : splitChild? row17549Orientation.signs box17549_6_gram1_run0 0 0 1 2 (74304679892845) false = box17549_6_gram1_left := by decide +kernel

private def box17549_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram1_run0 0 0 1 2 (74304679892845) true).map Grid.toRows)
private def box17549_6_gram1_right : Option (Grid 12) := box17549_6_gram1_rightRows.map Grid.ofRows
private theorem box17549_6_gram1_right_eq : splitChild? row17549Orientation.signs box17549_6_gram1_run0 0 0 1 2 (74304679892845) true = box17549_6_gram1_right := by decide +kernel

private def box17549_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram1_left.bind (run row17549Orientation.signs 32 0x2165619351b26342b142b2613241b5214321631021b64265425364b261b251b2645261526052b26153415041403143219150324050b621b54265b154b054425364b251b2b56251626152b261b061534150414031b5214321324021b661b2645261524031432140213210))).map Grid.toRows)
private def box17549_6_gram2_run0 : Option (Grid 12) := box17549_6_gram2_run0Rows.map Grid.ofRows
private theorem box17549_6_gram2_run0_eq : (box17549_6_gram1_left.bind (run row17549Orientation.signs 32 0x2165619351b26342b142b2613241b5214321631021b64265425364b261b251b2645261526052b26153415041403143219150324050b621b54265b154b054425364b251b2b56251626152b261b061534150414031b5214321324021b661b2645261524031432140213210)) = box17549_6_gram2_run0 := by decide +kernel

private def box17549_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram2_run0.bind (run row17549Orientation.signs 21 0x2165619351b26342b142b2613241b5214321631021b64265425364b261b251b2645261526052b2615341))).map Grid.toRows)
private def box17549_6_gram2_run32 : Option (Grid 12) := box17549_6_gram2_run32Rows.map Grid.ofRows
private theorem box17549_6_gram2_run32_eq : (box17549_6_gram2_run0.bind (run row17549Orientation.signs 21 0x2165619351b26342b142b2613241b5214321631021b64265425364b261b251b2645261526052b2615341)) = box17549_6_gram2_run32 := by decide +kernel

private theorem box17549_6_gram2_run : box17549_6_gram1_left.bind (run row17549Orientation.signs 53 0x2165619351b26342b142b2613241b5214321631021b64265425364b261b251b2645261526052b26153415041403143219150324050b621b54265b154b054425364b251b2b56251626152b261b061534150414031b5214321324021b661b2645261524031432140213210) = box17549_6_gram2_run32 :=
  run_from_eq row17549Orientation.signs 32 21 0x2165619351b26342b142b2613241b5214321631021b64265425364b261b251b2645261526052b26153415041403143219150324050b621b54265b154b054425364b251b2b56251626152b261b061534150414031b5214321324021b661b2645261524031432140213210 box17549_6_gram2_run0_eq (box17549_6_gram2_run32_eq)

def box17549_6_gram2 : Tree 12 := .close 53 0x2165619351b26342b142b2613241b5214321631021b64265425364b261b251b2645261526052b26153415041403143219150324050b621b54265b154b054425364b251b2b56251626152b261b061534150414031b5214321324021b661b2645261524031432140213210
private theorem box17549_6_gram2_checked : box17549_6_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_6_gram2_run (by decide +kernel)

private def box17549_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210))).map Grid.toRows)
private def box17549_6_gram3_run0 : Option (Grid 12) := box17549_6_gram3_run0Rows.map Grid.ofRows
private theorem box17549_6_gram3_run0_eq : (box17549_6_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210)) = box17549_6_gram3_run0 := by decide +kernel

private theorem box17549_6_gram3_run : box17549_6_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210) = box17549_6_gram3_run0 :=
  box17549_6_gram3_run0_eq

def box17549_6_gram3 : Tree 12 := .close 6 0x652121b661b2615221303210
private theorem box17549_6_gram3_checked : box17549_6_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_6_gram3_run (by decide +kernel)

def box17549_6_gram1 : Tree 12 := .split 18 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b2 1 2 (74304679892845) box17549_6_gram2 box17549_6_gram3
private theorem box17549_6_gram1_checked : box17549_6_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_6_gram1_run box17549_6_gram1_left_eq box17549_6_gram1_right_eq box17549_6_gram2_checked box17549_6_gram3_checked

private def box17549_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram0_right.bind (run row17549Orientation.signs 20 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265))).map Grid.toRows)
private def box17549_6_gram4_run0 : Option (Grid 12) := box17549_6_gram4_run0Rows.map Grid.ofRows
private theorem box17549_6_gram4_run0_eq : (box17549_6_gram0_right.bind (run row17549Orientation.signs 20 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265)) = box17549_6_gram4_run0 := by decide +kernel

private theorem box17549_6_gram4_run : box17549_6_gram0_right.bind (run row17549Orientation.signs 20 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265) = box17549_6_gram4_run0 :=
  box17549_6_gram4_run0_eq

private def box17549_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram4_run0 0 0 1 2 (85889272239705) false).map Grid.toRows)
private def box17549_6_gram4_left : Option (Grid 12) := box17549_6_gram4_leftRows.map Grid.ofRows
private theorem box17549_6_gram4_left_eq : splitChild? row17549Orientation.signs box17549_6_gram4_run0 0 0 1 2 (85889272239705) false = box17549_6_gram4_left := by decide +kernel

private def box17549_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram4_run0 0 0 1 2 (85889272239705) true).map Grid.toRows)
private def box17549_6_gram4_right : Option (Grid 12) := box17549_6_gram4_rightRows.map Grid.ofRows
private theorem box17549_6_gram4_right_eq : splitChild? row17549Orientation.signs box17549_6_gram4_run0 0 0 1 2 (85889272239705) true = box17549_6_gram4_right := by decide +kernel

private def box17549_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram4_left.bind (run row17549Orientation.signs 14 0x40314321324040314321324040314321324040314321645232414021))).map Grid.toRows)
private def box17549_6_gram5_run0 : Option (Grid 12) := box17549_6_gram5_run0Rows.map Grid.ofRows
private theorem box17549_6_gram5_run0_eq : (box17549_6_gram4_left.bind (run row17549Orientation.signs 14 0x40314321324040314321324040314321324040314321645232414021)) = box17549_6_gram5_run0 := by decide +kernel

private theorem box17549_6_gram5_run : box17549_6_gram4_left.bind (run row17549Orientation.signs 14 0x40314321324040314321324040314321324040314321645232414021) = box17549_6_gram5_run0 :=
  box17549_6_gram5_run0_eq

private def box17549_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram5_run0 0 0 1 5 (160910657686000) false).map Grid.toRows)
private def box17549_6_gram5_left : Option (Grid 12) := box17549_6_gram5_leftRows.map Grid.ofRows
private theorem box17549_6_gram5_left_eq : splitChild? row17549Orientation.signs box17549_6_gram5_run0 0 0 1 5 (160910657686000) false = box17549_6_gram5_left := by decide +kernel

private def box17549_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram5_run0 0 0 1 5 (160910657686000) true).map Grid.toRows)
private def box17549_6_gram5_right : Option (Grid 12) := box17549_6_gram5_rightRows.map Grid.ofRows
private theorem box17549_6_gram5_right_eq : splitChild? row17549Orientation.signs box17549_6_gram5_run0 0 0 1 5 (160910657686000) true = box17549_6_gram5_right := by decide +kernel

private def box17549_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram5_left.bind (run row17549Orientation.signs 7 0xb154b5217095b15461525341b521))).map Grid.toRows)
private def box17549_6_gram6_run0 : Option (Grid 12) := box17549_6_gram6_run0Rows.map Grid.ofRows
private theorem box17549_6_gram6_run0_eq : (box17549_6_gram5_left.bind (run row17549Orientation.signs 7 0xb154b5217095b15461525341b521)) = box17549_6_gram6_run0 := by decide +kernel

private theorem box17549_6_gram6_run : box17549_6_gram5_left.bind (run row17549Orientation.signs 7 0xb154b5217095b15461525341b521) = box17549_6_gram6_run0 :=
  box17549_6_gram6_run0_eq

private def box17549_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram6_run0 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box17549_6_gram6_left : Option (Grid 12) := box17549_6_gram6_leftRows.map Grid.ofRows
private theorem box17549_6_gram6_left_eq : splitChild? row17549Orientation.signs box17549_6_gram6_run0 0 0 1 2 (52976690162841) false = box17549_6_gram6_left := by decide +kernel

private def box17549_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram6_run0 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box17549_6_gram6_right : Option (Grid 12) := box17549_6_gram6_rightRows.map Grid.ofRows
private theorem box17549_6_gram6_right_eq : splitChild? row17549Orientation.signs box17549_6_gram6_run0 0 0 1 2 (52976690162841) true = box17549_6_gram6_right := by decide +kernel

private def box17549_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram6_left.bind (run row17549Orientation.signs 32 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321432132408430421073b8a39585b4b154843282b1b26153414031b521b321432184304210b1546152803282b1b26132414031b521532143214021324061204210))).map Grid.toRows)
private def box17549_6_gram7_run0 : Option (Grid 12) := box17549_6_gram7_run0Rows.map Grid.ofRows
private theorem box17549_6_gram7_run0_eq : (box17549_6_gram6_left.bind (run row17549Orientation.signs 32 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321432132408430421073b8a39585b4b154843282b1b26153414031b521b321432184304210b1546152803282b1b26132414031b521532143214021324061204210)) = box17549_6_gram7_run0 := by decide +kernel

private def box17549_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram7_run0.bind (run row17549Orientation.signs 32 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321))).map Grid.toRows)
private def box17549_6_gram7_run32 : Option (Grid 12) := box17549_6_gram7_run32Rows.map Grid.ofRows
private theorem box17549_6_gram7_run32_eq : (box17549_6_gram7_run0.bind (run row17549Orientation.signs 32 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321)) = box17549_6_gram7_run32 := by decide +kernel

private def box17549_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram7_run32.bind (run row17549Orientation.signs 15 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721))).map Grid.toRows)
private def box17549_6_gram7_run64 : Option (Grid 12) := box17549_6_gram7_run64Rows.map Grid.ofRows
private theorem box17549_6_gram7_run64_eq : (box17549_6_gram7_run32.bind (run row17549Orientation.signs 15 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721)) = box17549_6_gram7_run64 := by decide +kernel

private theorem box17549_6_gram7_run : box17549_6_gram6_left.bind (run row17549Orientation.signs 79 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321432132408430421073b8a39585b4b154843282b1b26153414031b521b321432184304210b1546152803282b1b26132414031b521532143214021324061204210) = box17549_6_gram7_run64 :=
  run_from_eq row17549Orientation.signs 32 47 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321432132408430421073b8a39585b4b154843282b1b26153414031b521b321432184304210b1546152803282b1b26132414031b521532143214021324061204210 box17549_6_gram7_run0_eq (run_from_eq row17549Orientation.signs 32 15 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321 box17549_6_gram7_run32_eq (box17549_6_gram7_run64_eq))

def box17549_6_gram7 : Tree 12 := .close 79 0xa273a243a372421073b83287a39573a4a243743282b1b78153414031b721b32143213240421073b8a39571a4a1437432713253414031b721b32143213240421073b871a4b154a1437142b732743273957385854385b153414031b521b321432132408430421073b8a39585b4b154843282b1b26153414031b521b321432184304210b1546152803282b1b26132414031b521532143214021324061204210
private theorem box17549_6_gram7_checked : box17549_6_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box17549_6_gram7_run (by decide +kernel)

private def box17549_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram6_right.bind (run row17549Orientation.signs 32 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b5218521b3214321426585b464b27382718264528432713282b1b2618430a39573954265b15464b26152803282b1b261a34182314031b52153214321402171203210))).map Grid.toRows)
private def box17549_6_gram8_run0 : Option (Grid 12) := box17549_6_gram8_run0Rows.map Grid.ofRows
private theorem box17549_6_gram8_run0_eq : (box17549_6_gram6_right.bind (run row17549Orientation.signs 32 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b5218521b3214321426585b464b27382718264528432713282b1b2618430a39573954265b15464b26152803282b1b261a34182314031b52153214321402171203210)) = box17549_6_gram8_run0 := by decide +kernel

private def box17549_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram8_run0.bind (run row17549Orientation.signs 32 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b521))).map Grid.toRows)
private def box17549_6_gram8_run32 : Option (Grid 12) := box17549_6_gram8_run32Rows.map Grid.ofRows
private theorem box17549_6_gram8_run32_eq : (box17549_6_gram8_run0.bind (run row17549Orientation.signs 32 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b521)) = box17549_6_gram8_run32 := by decide +kernel

private def box17549_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram8_run32.bind (run row17549Orientation.signs 28 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a4))).map Grid.toRows)
private def box17549_6_gram8_run64 : Option (Grid 12) := box17549_6_gram8_run64Rows.map Grid.ofRows
private theorem box17549_6_gram8_run64_eq : (box17549_6_gram8_run32.bind (run row17549Orientation.signs 28 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a4)) = box17549_6_gram8_run64 := by decide +kernel

private theorem box17549_6_gram8_run : box17549_6_gram6_right.bind (run row17549Orientation.signs 92 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b5218521b3214321426585b464b27382718264528432713282b1b2618430a39573954265b15464b26152803282b1b261a34182314031b52153214321402171203210) = box17549_6_gram8_run64 :=
  run_from_eq row17549Orientation.signs 32 60 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b5218521b3214321426585b464b27382718264528432713282b1b2618430a39573954265b15464b26152803282b1b261a34182314031b52153214321402171203210 box17549_6_gram8_run0_eq (run_from_eq row17549Orientation.signs 32 28 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b521 box17549_6_gram8_run32_eq (box17549_6_gram8_run64_eq))

def box17549_6_gram8 : Tree 12 := .close 92 0x328773a474a3a3727432432173b83287426573a4a24364b26452b342b732743273b8426573a464b2a3726452b342b732743273b8426573a464b26452b342b732743273b8739542659753a24364b26452b342b73273b8426564b26452b73273b8426564b26452b7327385426564b2645285b1b781b721b5218521b3214321426585b464b27382718264528432713282b1b2618430a39573954265b15464b26152803282b1b261a34182314031b52153214321402171203210
private theorem box17549_6_gram8_checked : box17549_6_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box17549_6_gram8_run (by decide +kernel)

def box17549_6_gram6 : Tree 12 := .split 7 0xb154b5217095b15461525341b521 1 2 (52976690162841) box17549_6_gram7 box17549_6_gram8
private theorem box17549_6_gram6_checked : box17549_6_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_6_gram6_run box17549_6_gram6_left_eq box17549_6_gram6_right_eq box17549_6_gram7_checked box17549_6_gram8_checked

private def box17549_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram5_right.bind (run row17549Orientation.signs 3 0x403143212154))).map Grid.toRows)
private def box17549_6_gram9_run0 : Option (Grid 12) := box17549_6_gram9_run0Rows.map Grid.ofRows
private theorem box17549_6_gram9_run0_eq : (box17549_6_gram5_right.bind (run row17549Orientation.signs 3 0x403143212154)) = box17549_6_gram9_run0 := by decide +kernel

private theorem box17549_6_gram9_run : box17549_6_gram5_right.bind (run row17549Orientation.signs 3 0x403143212154) = box17549_6_gram9_run0 :=
  box17549_6_gram9_run0_eq

private def box17549_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram9_run0 0 0 1 2 (55634449895703) false).map Grid.toRows)
private def box17549_6_gram9_left : Option (Grid 12) := box17549_6_gram9_leftRows.map Grid.ofRows
private theorem box17549_6_gram9_left_eq : splitChild? row17549Orientation.signs box17549_6_gram9_run0 0 0 1 2 (55634449895703) false = box17549_6_gram9_left := by decide +kernel

private def box17549_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram9_run0 0 0 1 2 (55634449895703) true).map Grid.toRows)
private def box17549_6_gram9_right : Option (Grid 12) := box17549_6_gram9_rightRows.map Grid.ofRows
private theorem box17549_6_gram9_right_eq : splitChild? row17549Orientation.signs box17549_6_gram9_run0 0 0 1 2 (55634449895703) true = box17549_6_gram9_right := by decide +kernel

private def box17549_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram9_left.bind (run row17549Orientation.signs 32 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b14251425341403153214321502140213240215442535142403153214321402132405310215442537152514253413241403153214321502140213240612051204210))).map Grid.toRows)
private def box17549_6_gram10_run0 : Option (Grid 12) := box17549_6_gram10_run0Rows.map Grid.ofRows
private theorem box17549_6_gram10_run0_eq : (box17549_6_gram9_left.bind (run row17549Orientation.signs 32 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b14251425341403153214321502140213240215442535142403153214321402132405310215442537152514253413241403153214321502140213240612051204210)) = box17549_6_gram10_run0 := by decide +kernel

private def box17549_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram10_run0.bind (run row17549Orientation.signs 32 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b142))).map Grid.toRows)
private def box17549_6_gram10_run32 : Option (Grid 12) := box17549_6_gram10_run32Rows.map Grid.ofRows
private theorem box17549_6_gram10_run32_eq : (box17549_6_gram10_run0.bind (run row17549Orientation.signs 32 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b142)) = box17549_6_gram10_run32 := by decide +kernel

private def box17549_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram10_run32.bind (run row17549Orientation.signs 22 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b564))).map Grid.toRows)
private def box17549_6_gram10_run64 : Option (Grid 12) := box17549_6_gram10_run64Rows.map Grid.ofRows
private theorem box17549_6_gram10_run64_eq : (box17549_6_gram10_run32.bind (run row17549Orientation.signs 22 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b564)) = box17549_6_gram10_run64 := by decide +kernel

private theorem box17549_6_gram10_run : box17549_6_gram9_left.bind (run row17549Orientation.signs 86 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b14251425341403153214321502140213240215442535142403153214321402132405310215442537152514253413241403153214321502140213240612051204210) = box17549_6_gram10_run64 :=
  run_from_eq row17549Orientation.signs 32 54 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b14251425341403153214321502140213240215442535142403153214321402132405310215442537152514253413241403153214321502140213240612051204210 box17549_6_gram10_run0_eq (run_from_eq row17549Orientation.signs 32 22 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b142 box17549_6_gram10_run32_eq (box17549_6_gram10_run64_eq))

def box17549_6_gram10 : Tree 12 := .close 86 0xb1a7ba8484b271b2a872b1428432b781b2818271a241b72171a44253b142743271324321324073b8b765b5642154425364b26452b342b26153414031b721532143214021324071a421544253a143b1425142743282b1b26153414031432132407420a395709521544253b14251425341403153214321502140213240215442535142403153214321402132405310215442537152514253413241403153214321502140213240612051204210
private theorem box17549_6_gram10_checked : box17549_6_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box17549_6_gram10_run (by decide +kernel)

private def box17549_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram9_right.bind (run row17549Orientation.signs 6 0x713270328231432171203210))).map Grid.toRows)
private def box17549_6_gram11_run0 : Option (Grid 12) := box17549_6_gram11_run0Rows.map Grid.ofRows
private theorem box17549_6_gram11_run0_eq : (box17549_6_gram9_right.bind (run row17549Orientation.signs 6 0x713270328231432171203210)) = box17549_6_gram11_run0 := by decide +kernel

private theorem box17549_6_gram11_run : box17549_6_gram9_right.bind (run row17549Orientation.signs 6 0x713270328231432171203210) = box17549_6_gram11_run0 :=
  box17549_6_gram11_run0_eq

private def box17549_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram11_run0 0 0 1 5 (183642296086521) false).map Grid.toRows)
private def box17549_6_gram11_left : Option (Grid 12) := box17549_6_gram11_leftRows.map Grid.ofRows
private theorem box17549_6_gram11_left_eq : splitChild? row17549Orientation.signs box17549_6_gram11_run0 0 0 1 5 (183642296086521) false = box17549_6_gram11_left := by decide +kernel

private def box17549_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram11_run0 0 0 1 5 (183642296086521) true).map Grid.toRows)
private def box17549_6_gram11_right : Option (Grid 12) := box17549_6_gram11_rightRows.map Grid.ofRows
private theorem box17549_6_gram11_right_eq : splitChild? row17549Orientation.signs box17549_6_gram11_run0 0 0 1 5 (183642296086521) true = box17549_6_gram11_right := by decide +kernel

private def box17549_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram11_left.bind (run row17549Orientation.signs 32 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b7327532743273b897a57395b73275327132b78173b897a57395b7659753b7327532713273b8b73273b8b7327382b34282b1b261a395b15442536152b52153215310))).map Grid.toRows)
private def box17549_6_gram12_run0 : Option (Grid 12) := box17549_6_gram12_run0Rows.map Grid.ofRows
private theorem box17549_6_gram12_run0_eq : (box17549_6_gram11_left.bind (run row17549Orientation.signs 32 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b7327532743273b897a57395b73275327132b78173b897a57395b7659753b7327532713273b8b73273b8b7327382b34282b1b261a395b15442536152b52153215310)) = box17549_6_gram12_run0 := by decide +kernel

private def box17549_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram12_run0.bind (run row17549Orientation.signs 32 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b732))).map Grid.toRows)
private def box17549_6_gram12_run32 : Option (Grid 12) := box17549_6_gram12_run32Rows.map Grid.ofRows
private theorem box17549_6_gram12_run32_eq : (box17549_6_gram12_run0.bind (run row17549Orientation.signs 32 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b732)) = box17549_6_gram12_run32 := by decide +kernel

private def box17549_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram12_run32.bind (run row17549Orientation.signs 4 0x7364769364939473))).map Grid.toRows)
private def box17549_6_gram12_run64 : Option (Grid 12) := box17549_6_gram12_run64Rows.map Grid.ofRows
private theorem box17549_6_gram12_run64_eq : (box17549_6_gram12_run32.bind (run row17549Orientation.signs 4 0x7364769364939473)) = box17549_6_gram12_run64 := by decide +kernel

private theorem box17549_6_gram12_run : box17549_6_gram11_left.bind (run row17549Orientation.signs 68 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b7327532743273b897a57395b73275327132b78173b897a57395b7659753b7327532713273b8b73273b8b7327382b34282b1b261a395b15442536152b52153215310) = box17549_6_gram12_run64 :=
  run_from_eq row17549Orientation.signs 32 36 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b7327532743273b897a57395b73275327132b78173b897a57395b7659753b7327532713273b8b73273b8b7327382b34282b1b261a395b15442536152b52153215310 box17549_6_gram12_run0_eq (run_from_eq row17549Orientation.signs 32 4 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b732 box17549_6_gram12_run32_eq (box17549_6_gram12_run64_eq))

def box17549_6_gram12 : Tree 12 := .close 68 0x7364769364939473975394537453645263527532743276b1b7815321432173a973b85397328797a57395a37571a49573975374534253b732753273b8a1b7539797a57395ba74b7327532743273b897a57395b73275327132b78173b897a57395b7659753b7327532713273b8b73273b8b7327382b34282b1b261a395b15442536152b52153215310
private theorem box17549_6_gram12_checked : box17549_6_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box17549_6_gram12_run (by decide +kernel)

private def box17549_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram11_right.bind (run row17549Orientation.signs 4 0xb142425353105021))).map Grid.toRows)
private def box17549_6_gram13_run0 : Option (Grid 12) := box17549_6_gram13_run0Rows.map Grid.ofRows
private theorem box17549_6_gram13_run0_eq : (box17549_6_gram11_right.bind (run row17549Orientation.signs 4 0xb142425353105021)) = box17549_6_gram13_run0 := by decide +kernel

private theorem box17549_6_gram13_run : box17549_6_gram11_right.bind (run row17549Orientation.signs 4 0xb142425353105021) = box17549_6_gram13_run0 :=
  box17549_6_gram13_run0_eq

private def box17549_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram13_run0 0 0 1 2 (70761861067704) false).map Grid.toRows)
private def box17549_6_gram13_left : Option (Grid 12) := box17549_6_gram13_leftRows.map Grid.ofRows
private theorem box17549_6_gram13_left_eq : splitChild? row17549Orientation.signs box17549_6_gram13_run0 0 0 1 2 (70761861067704) false = box17549_6_gram13_left := by decide +kernel

private def box17549_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_6_gram13_run0 0 0 1 2 (70761861067704) true).map Grid.toRows)
private def box17549_6_gram13_right : Option (Grid 12) := box17549_6_gram13_rightRows.map Grid.ofRows
private theorem box17549_6_gram13_right_eq : splitChild? row17549Orientation.signs box17549_6_gram13_run0 0 0 1 2 (70761861067704) true = box17549_6_gram13_right := by decide +kernel

private def box17549_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram13_left.bind (run row17549Orientation.signs 32 0xa693a672a3726352634276b1b781a241b721321073b8a39571a421544253a243a143718264526152b342b1425142b732743282b1b781b761b2615310321073b8a395215442536152b342b142514271328231b721b32153214321502171203210))).map Grid.toRows)
private def box17549_6_gram14_run0 : Option (Grid 12) := box17549_6_gram14_run0Rows.map Grid.ofRows
private theorem box17549_6_gram14_run0_eq : (box17549_6_gram13_left.bind (run row17549Orientation.signs 32 0xa693a672a3726352634276b1b781a241b721321073b8a39571a421544253a243a143718264526152b342b1425142b732743282b1b781b761b2615310321073b8a395215442536152b342b142514271328231b721b32153214321502171203210)) = box17549_6_gram14_run0 := by decide +kernel

private def box17549_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram14_run0.bind (run row17549Orientation.signs 16 0xa693a672a3726352634276b1b781a241b721321073b8a39571a421544253a243))).map Grid.toRows)
private def box17549_6_gram14_run32 : Option (Grid 12) := box17549_6_gram14_run32Rows.map Grid.ofRows
private theorem box17549_6_gram14_run32_eq : (box17549_6_gram14_run0.bind (run row17549Orientation.signs 16 0xa693a672a3726352634276b1b781a241b721321073b8a39571a421544253a243)) = box17549_6_gram14_run32 := by decide +kernel

private theorem box17549_6_gram14_run : box17549_6_gram13_left.bind (run row17549Orientation.signs 48 0xa693a672a3726352634276b1b781a241b721321073b8a39571a421544253a243a143718264526152b342b1425142b732743282b1b781b761b2615310321073b8a395215442536152b342b142514271328231b721b32153214321502171203210) = box17549_6_gram14_run32 :=
  run_from_eq row17549Orientation.signs 32 16 0xa693a672a3726352634276b1b781a241b721321073b8a39571a421544253a243a143718264526152b342b1425142b732743282b1b781b761b2615310321073b8a395215442536152b342b142514271328231b721b32153214321502171203210 box17549_6_gram14_run0_eq (box17549_6_gram14_run32_eq)

def box17549_6_gram14 : Tree 12 := .close 48 0xa693a672a3726352634276b1b781a241b721321073b8a39571a421544253a243a143718264526152b342b1425142b732743282b1b781b761b2615310321073b8a395215442536152b342b142514271328231b721b32153214321502171203210
private theorem box17549_6_gram14_checked : box17549_6_gram14.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box17549_6_gram14_run (by decide +kernel)

private def box17549_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram13_right.bind (run row17549Orientation.signs 32 0x769397536342753276b1b7817621532173b897a573a5a39571a4a143a372645263526152b3425142b73275327432b781a2414253a243a14373827182b34282b18231532143213210))).map Grid.toRows)
private def box17549_6_gram15_run0 : Option (Grid 12) := box17549_6_gram15_run0Rows.map Grid.ofRows
private theorem box17549_6_gram15_run0_eq : (box17549_6_gram13_right.bind (run row17549Orientation.signs 32 0x769397536342753276b1b7817621532173b897a573a5a39571a4a143a372645263526152b3425142b73275327432b781a2414253a243a14373827182b34282b18231532143213210)) = box17549_6_gram15_run0 := by decide +kernel

private def box17549_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram15_run0.bind (run row17549Orientation.signs 4 0x7693975363427532))).map Grid.toRows)
private def box17549_6_gram15_run32 : Option (Grid 12) := box17549_6_gram15_run32Rows.map Grid.ofRows
private theorem box17549_6_gram15_run32_eq : (box17549_6_gram15_run0.bind (run row17549Orientation.signs 4 0x7693975363427532)) = box17549_6_gram15_run32 := by decide +kernel

private theorem box17549_6_gram15_run : box17549_6_gram13_right.bind (run row17549Orientation.signs 36 0x769397536342753276b1b7817621532173b897a573a5a39571a4a143a372645263526152b3425142b73275327432b781a2414253a243a14373827182b34282b18231532143213210) = box17549_6_gram15_run32 :=
  run_from_eq row17549Orientation.signs 32 4 0x769397536342753276b1b7817621532173b897a573a5a39571a4a143a372645263526152b3425142b73275327432b781a2414253a243a14373827182b34282b18231532143213210 box17549_6_gram15_run0_eq (box17549_6_gram15_run32_eq)

def box17549_6_gram15 : Tree 12 := .close 36 0x769397536342753276b1b7817621532173b897a573a5a39571a4a143a372645263526152b3425142b73275327432b781a2414253a243a14373827182b34282b18231532143213210
private theorem box17549_6_gram15_checked : box17549_6_gram15.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box17549_6_gram15_run (by decide +kernel)

def box17549_6_gram13 : Tree 12 := .split 4 0xb142425353105021 1 2 (70761861067704) box17549_6_gram14 box17549_6_gram15
private theorem box17549_6_gram13_checked : box17549_6_gram13.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box17549_6_gram13_run box17549_6_gram13_left_eq box17549_6_gram13_right_eq box17549_6_gram14_checked box17549_6_gram15_checked

def box17549_6_gram11 : Tree 12 := .split 6 0x713270328231432171203210 1 5 (183642296086521) box17549_6_gram12 box17549_6_gram13
private theorem box17549_6_gram11_checked : box17549_6_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box17549_6_gram11_run box17549_6_gram11_left_eq box17549_6_gram11_right_eq box17549_6_gram12_checked box17549_6_gram13_checked

def box17549_6_gram9 : Tree 12 := .split 3 0x403143212154 1 2 (55634449895703) box17549_6_gram10 box17549_6_gram11
private theorem box17549_6_gram9_checked : box17549_6_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_6_gram9_run box17549_6_gram9_left_eq box17549_6_gram9_right_eq box17549_6_gram10_checked box17549_6_gram11_checked

def box17549_6_gram5 : Tree 12 := .split 14 0x40314321324040314321324040314321324040314321645232414021 1 5 (160910657686000) box17549_6_gram6 box17549_6_gram9
private theorem box17549_6_gram5_checked : box17549_6_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_6_gram5_run box17549_6_gram5_left_eq box17549_6_gram5_right_eq box17549_6_gram6_checked box17549_6_gram9_checked

private def box17549_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_6_gram4_right.bind (run row17549Orientation.signs 31 0x814384b243b281b2b38284b182b142b1b281823184214321b120321021b8b083b382b3428132803282b1b2818231b3214321213032102130321021303210))).map Grid.toRows)
private def box17549_6_gram16_run0 : Option (Grid 12) := box17549_6_gram16_run0Rows.map Grid.ofRows
private theorem box17549_6_gram16_run0_eq : (box17549_6_gram4_right.bind (run row17549Orientation.signs 31 0x814384b243b281b2b38284b182b142b1b281823184214321b120321021b8b083b382b3428132803282b1b2818231b3214321213032102130321021303210)) = box17549_6_gram16_run0 := by decide +kernel

private theorem box17549_6_gram16_run : box17549_6_gram4_right.bind (run row17549Orientation.signs 31 0x814384b243b281b2b38284b182b142b1b281823184214321b120321021b8b083b382b3428132803282b1b2818231b3214321213032102130321021303210) = box17549_6_gram16_run0 :=
  box17549_6_gram16_run0_eq

def box17549_6_gram16 : Tree 12 := .close 31 0x814384b243b281b2b38284b182b142b1b281823184214321b120321021b8b083b382b3428132803282b1b2818231b3214321213032102130321021303210
private theorem box17549_6_gram16_checked : box17549_6_gram16.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box17549_6_gram16_run (by decide +kernel)

def box17549_6_gram4 : Tree 12 := .split 20 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265 1 2 (85889272239705) box17549_6_gram5 box17549_6_gram16
private theorem box17549_6_gram4_checked : box17549_6_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_6_gram4_run box17549_6_gram4_left_eq box17549_6_gram4_right_eq box17549_6_gram5_checked box17549_6_gram16_checked

def box17549_6_gram0 : Tree 12 := .split 4 0x2130321097a52130 1 5 (115447380884958) box17549_6_gram1 box17549_6_gram4
private theorem box17549_6_gram0_checked : box17549_6_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_6_start = true :=
  Tree.checkToFrom_split_eq box17549_6_gram0_run box17549_6_gram0_left_eq box17549_6_gram0_right_eq box17549_6_gram1_checked box17549_6_gram4_checked

def box17549_6 : CoherenceTree 12 := .box box17549_6_gram0

theorem box17549_6_checked : box17549_6.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17549_6_gram0)
    box17549_6_start_eq box17549_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
