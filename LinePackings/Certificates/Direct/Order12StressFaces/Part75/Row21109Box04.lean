module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21109_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21109_4_start : Option (Grid 12) := box21109_4_startRows.map Grid.ofRows
private theorem box21109_4_start_eq : (some (angleStart row21109Pattern row21109Cuts (206373934487043, 206743370393976))) = box21109_4_start := by decide +kernel

private def box21109_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_start.bind (run row21109Orientation.signs 32 0xb3a5b58380435481b3a5b58384535481b3a5b583845354324231843021303210b3a5b375b593849398538051502121303210748595a342532153904332606340213063103210))).map Grid.toRows)
private def box21109_4_gram0_run0 : Option (Grid 12) := box21109_4_gram0_run0Rows.map Grid.ofRows
private theorem box21109_4_gram0_run0_eq : (box21109_4_start.bind (run row21109Orientation.signs 32 0xb3a5b58380435481b3a5b58384535481b3a5b583845354324231843021303210b3a5b375b593849398538051502121303210748595a342532153904332606340213063103210)) = box21109_4_gram0_run0 := by decide +kernel

private def box21109_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram0_run0.bind (run row21109Orientation.signs 3 0xb3a5b5838043))).map Grid.toRows)
private def box21109_4_gram0_run32 : Option (Grid 12) := box21109_4_gram0_run32Rows.map Grid.ofRows
private theorem box21109_4_gram0_run32_eq : (box21109_4_gram0_run0.bind (run row21109Orientation.signs 3 0xb3a5b5838043)) = box21109_4_gram0_run32 := by decide +kernel

private theorem box21109_4_gram0_run : box21109_4_start.bind (run row21109Orientation.signs 35 0xb3a5b58380435481b3a5b58384535481b3a5b583845354324231843021303210b3a5b375b593849398538051502121303210748595a342532153904332606340213063103210) = box21109_4_gram0_run32 :=
  run_from_eq row21109Orientation.signs 32 3 0xb3a5b58380435481b3a5b58384535481b3a5b583845354324231843021303210b3a5b375b593849398538051502121303210748595a342532153904332606340213063103210 box21109_4_gram0_run0_eq (box21109_4_gram0_run32_eq)

private def box21109_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram0_run32 0 0 0 7 (143600076012939) false).map Grid.toRows)
private def box21109_4_gram0_left : Option (Grid 12) := box21109_4_gram0_leftRows.map Grid.ofRows
private theorem box21109_4_gram0_left_eq : splitChild? row21109Orientation.signs box21109_4_gram0_run32 0 0 0 7 (143600076012939) false = box21109_4_gram0_left := by decide +kernel

private def box21109_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram0_run32 0 0 0 7 (143600076012939) true).map Grid.toRows)
private def box21109_4_gram0_right : Option (Grid 12) := box21109_4_gram0_rightRows.map Grid.ofRows
private theorem box21109_4_gram0_right_eq : splitChild? row21109Orientation.signs box21109_4_gram0_run32 0 0 0 7 (143600076012939) true = box21109_4_gram0_right := by decide +kernel

private def box21109_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram0_left.bind (run row21109Orientation.signs 19 0x409790b6749674957694b0936072904176909640954075409340913070b990b790877054b083))).map Grid.toRows)
private def box21109_4_gram1_run0 : Option (Grid 12) := box21109_4_gram1_run0Rows.map Grid.ofRows
private theorem box21109_4_gram1_run0_eq : (box21109_4_gram0_left.bind (run row21109Orientation.signs 19 0x409790b6749674957694b0936072904176909640954075409340913070b990b790877054b083)) = box21109_4_gram1_run0 := by decide +kernel

private theorem box21109_4_gram1_run : box21109_4_gram0_left.bind (run row21109Orientation.signs 19 0x409790b6749674957694b0936072904176909640954075409340913070b990b790877054b083) = box21109_4_gram1_run0 :=
  box21109_4_gram1_run0_eq

def box21109_4_gram1 : Tree 12 := .close 19 0x409790b6749674957694b0936072904176909640954075409340913070b990b790877054b083
private theorem box21109_4_gram1_checked : box21109_4_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21109_4_gram1_run (by decide +kernel)

private theorem box21109_4_gram2_run : box21109_4_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_4_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_4_gram0_right

private def box21109_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram0_right 0 0 1 2 (81964124993125) false).map Grid.toRows)
private def box21109_4_gram2_left : Option (Grid 12) := box21109_4_gram2_leftRows.map Grid.ofRows
private theorem box21109_4_gram2_left_eq : splitChild? row21109Orientation.signs box21109_4_gram0_right 0 0 1 2 (81964124993125) false = box21109_4_gram2_left := by decide +kernel

private def box21109_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram0_right 0 0 1 2 (81964124993125) true).map Grid.toRows)
private def box21109_4_gram2_right : Option (Grid 12) := box21109_4_gram2_rightRows.map Grid.ofRows
private theorem box21109_4_gram2_right_eq : splitChild? row21109Orientation.signs box21109_4_gram0_right 0 0 1 2 (81964124993125) true = box21109_4_gram2_right := by decide +kernel

private def box21109_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram2_left.bind (run row21109Orientation.signs 32 0x654363406052a054b08365438043a432423153215021634054103210b3a5b1a57385b583a4538453425321536052a1325321502154103210b3a5b583a25321536543532150216340321021536052532132102153654353215410321021535321502132102153))).map Grid.toRows)
private def box21109_4_gram3_run0 : Option (Grid 12) := box21109_4_gram3_run0Rows.map Grid.ofRows
private theorem box21109_4_gram3_run0_eq : (box21109_4_gram2_left.bind (run row21109Orientation.signs 32 0x654363406052a054b08365438043a432423153215021634054103210b3a5b1a57385b583a4538453425321536052a1325321502154103210b3a5b583a25321536543532150216340321021536052532132102153654353215410321021535321502132102153)) = box21109_4_gram3_run0 := by decide +kernel

private def box21109_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram3_run0.bind (run row21109Orientation.signs 19 0x654363406052a054b08365438043a432423153215021634054103210b3a5b1a57385b583a453))).map Grid.toRows)
private def box21109_4_gram3_run32 : Option (Grid 12) := box21109_4_gram3_run32Rows.map Grid.ofRows
private theorem box21109_4_gram3_run32_eq : (box21109_4_gram3_run0.bind (run row21109Orientation.signs 19 0x654363406052a054b08365438043a432423153215021634054103210b3a5b1a57385b583a453)) = box21109_4_gram3_run32 := by decide +kernel

private theorem box21109_4_gram3_run : box21109_4_gram2_left.bind (run row21109Orientation.signs 51 0x654363406052a054b08365438043a432423153215021634054103210b3a5b1a57385b583a4538453425321536052a1325321502154103210b3a5b583a25321536543532150216340321021536052532132102153654353215410321021535321502132102153) = box21109_4_gram3_run32 :=
  run_from_eq row21109Orientation.signs 32 19 0x654363406052a054b08365438043a432423153215021634054103210b3a5b1a57385b583a4538453425321536052a1325321502154103210b3a5b583a25321536543532150216340321021536052532132102153654353215410321021535321502132102153 box21109_4_gram3_run0_eq (box21109_4_gram3_run32_eq)

private def box21109_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram3_run32 0 0 0 7 (175171723203457) false).map Grid.toRows)
private def box21109_4_gram3_left : Option (Grid 12) := box21109_4_gram3_leftRows.map Grid.ofRows
private theorem box21109_4_gram3_left_eq : splitChild? row21109Orientation.signs box21109_4_gram3_run32 0 0 0 7 (175171723203457) false = box21109_4_gram3_left := by decide +kernel

private def box21109_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram3_run32 0 0 0 7 (175171723203457) true).map Grid.toRows)
private def box21109_4_gram3_right : Option (Grid 12) := box21109_4_gram3_rightRows.map Grid.ofRows
private theorem box21109_4_gram3_right_eq : splitChild? row21109Orientation.signs box21109_4_gram3_run32 0 0 0 7 (175171723203457) true = box21109_4_gram3_right := by decide +kernel

private def box21109_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram3_left.bind (run row21109Orientation.signs 29 0x846086ba60a9a6b890b7a054a093b0836052a690a4909640934086baa6b890b7b396b096a05465439041a690a490964086406340913090b76052))).map Grid.toRows)
private def box21109_4_gram4_run0 : Option (Grid 12) := box21109_4_gram4_run0Rows.map Grid.ofRows
private theorem box21109_4_gram4_run0_eq : (box21109_4_gram3_left.bind (run row21109Orientation.signs 29 0x846086ba60a9a6b890b7a054a093b0836052a690a4909640934086baa6b890b7b396b096a05465439041a690a490964086406340913090b76052)) = box21109_4_gram4_run0 := by decide +kernel

private theorem box21109_4_gram4_run : box21109_4_gram3_left.bind (run row21109Orientation.signs 29 0x846086ba60a9a6b890b7a054a093b0836052a690a4909640934086baa6b890b7b396b096a05465439041a690a490964086406340913090b76052) = box21109_4_gram4_run0 :=
  box21109_4_gram4_run0_eq

def box21109_4_gram4 : Tree 12 := .close 29 0x846086ba60a9a6b890b7a054a093b0836052a690a4909640934086baa6b890b7b396b096a05465439041a690a490964086406340913090b76052
private theorem box21109_4_gram4_checked : box21109_4_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box21109_4_gram4_run (by decide +kernel)

private def box21109_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram3_right.bind (run row21109Orientation.signs 2 0x61406052))).map Grid.toRows)
private def box21109_4_gram5_run0 : Option (Grid 12) := box21109_4_gram5_run0Rows.map Grid.ofRows
private theorem box21109_4_gram5_run0_eq : (box21109_4_gram3_right.bind (run row21109Orientation.signs 2 0x61406052)) = box21109_4_gram5_run0 := by decide +kernel

private theorem box21109_4_gram5_run : box21109_4_gram3_right.bind (run row21109Orientation.signs 2 0x61406052) = box21109_4_gram5_run0 :=
  box21109_4_gram5_run0_eq

private def box21109_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram5_run0 0 0 0 7 (190957546798716) false).map Grid.toRows)
private def box21109_4_gram5_left : Option (Grid 12) := box21109_4_gram5_leftRows.map Grid.ofRows
private theorem box21109_4_gram5_left_eq : splitChild? row21109Orientation.signs box21109_4_gram5_run0 0 0 0 7 (190957546798716) false = box21109_4_gram5_left := by decide +kernel

private def box21109_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram5_run0 0 0 0 7 (190957546798716) true).map Grid.toRows)
private def box21109_4_gram5_right : Option (Grid 12) := box21109_4_gram5_rightRows.map Grid.ofRows
private theorem box21109_4_gram5_right_eq : splitChild? row21109Orientation.signs box21109_4_gram5_run0 0 0 0 7 (190957546798716) true = box21109_4_gram5_right := by decide +kernel

private def box21109_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram5_left.bind (run row21109Orientation.signs 2 0x964090b7))).map Grid.toRows)
private def box21109_4_gram6_run0 : Option (Grid 12) := box21109_4_gram6_run0Rows.map Grid.ofRows
private theorem box21109_4_gram6_run0_eq : (box21109_4_gram5_left.bind (run row21109Orientation.signs 2 0x964090b7)) = box21109_4_gram6_run0 := by decide +kernel

private theorem box21109_4_gram6_run : box21109_4_gram5_left.bind (run row21109Orientation.signs 2 0x964090b7) = box21109_4_gram6_run0 :=
  box21109_4_gram6_run0_eq

private def box21109_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram6_run0 0 0 1 2 (66585502687715) false).map Grid.toRows)
private def box21109_4_gram6_left : Option (Grid 12) := box21109_4_gram6_leftRows.map Grid.ofRows
private theorem box21109_4_gram6_left_eq : splitChild? row21109Orientation.signs box21109_4_gram6_run0 0 0 1 2 (66585502687715) false = box21109_4_gram6_left := by decide +kernel

private def box21109_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram6_run0 0 0 1 2 (66585502687715) true).map Grid.toRows)
private def box21109_4_gram6_right : Option (Grid 12) := box21109_4_gram6_rightRows.map Grid.ofRows
private theorem box21109_4_gram6_right_eq : splitChild? row21109Orientation.signs box21109_4_gram6_run0 0 0 1 2 (66585502687715) true = box21109_4_gram6_right := by decide +kernel

private def box21109_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram6_left.bind (run row21109Orientation.signs 23 0x908790b680b6b096b0769076985495a3b083845380536052654276b18671b7615431423176215321502171203210))).map Grid.toRows)
private def box21109_4_gram7_run0 : Option (Grid 12) := box21109_4_gram7_run0Rows.map Grid.ofRows
private theorem box21109_4_gram7_run0_eq : (box21109_4_gram6_left.bind (run row21109Orientation.signs 23 0x908790b680b6b096b0769076985495a3b083845380536052654276b18671b7615431423176215321502171203210)) = box21109_4_gram7_run0 := by decide +kernel

private theorem box21109_4_gram7_run : box21109_4_gram6_left.bind (run row21109Orientation.signs 23 0x908790b680b6b096b0769076985495a3b083845380536052654276b18671b7615431423176215321502171203210) = box21109_4_gram7_run0 :=
  box21109_4_gram7_run0_eq

def box21109_4_gram7 : Tree 12 := .close 23 0x908790b680b6b096b0769076985495a3b083845380536052654276b18671b7615431423176215321502171203210
private theorem box21109_4_gram7_checked : box21109_4_gram7.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box21109_4_gram7_run (by decide +kernel)

private def box21109_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram6_right.bind (run row21109Orientation.signs 32 0x60a9a6b890b7b096b084b064a054b490b460a460964086baa6b89076605286b176b18671a6215410b486b1a5a054b5836543a432a132813286718271762153215021712042103210))).map Grid.toRows)
private def box21109_4_gram8_run0 : Option (Grid 12) := box21109_4_gram8_run0Rows.map Grid.ofRows
private theorem box21109_4_gram8_run0_eq : (box21109_4_gram6_right.bind (run row21109Orientation.signs 32 0x60a9a6b890b7b096b084b064a054b490b460a460964086baa6b89076605286b176b18671a6215410b486b1a5a054b5836543a432a132813286718271762153215021712042103210)) = box21109_4_gram8_run0 := by decide +kernel

private def box21109_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram8_run0.bind (run row21109Orientation.signs 4 0x60a9a6b890b7b096))).map Grid.toRows)
private def box21109_4_gram8_run32 : Option (Grid 12) := box21109_4_gram8_run32Rows.map Grid.ofRows
private theorem box21109_4_gram8_run32_eq : (box21109_4_gram8_run0.bind (run row21109Orientation.signs 4 0x60a9a6b890b7b096)) = box21109_4_gram8_run32 := by decide +kernel

private theorem box21109_4_gram8_run : box21109_4_gram6_right.bind (run row21109Orientation.signs 36 0x60a9a6b890b7b096b084b064a054b490b460a460964086baa6b89076605286b176b18671a6215410b486b1a5a054b5836543a432a132813286718271762153215021712042103210) = box21109_4_gram8_run32 :=
  run_from_eq row21109Orientation.signs 32 4 0x60a9a6b890b7b096b084b064a054b490b460a460964086baa6b89076605286b176b18671a6215410b486b1a5a054b5836543a432a132813286718271762153215021712042103210 box21109_4_gram8_run0_eq (box21109_4_gram8_run32_eq)

def box21109_4_gram8 : Tree 12 := .close 36 0x60a9a6b890b7b096b084b064a054b490b460a460964086baa6b89076605286b176b18671a6215410b486b1a5a054b5836543a432a132813286718271762153215021712042103210
private theorem box21109_4_gram8_checked : box21109_4_gram8.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box21109_4_gram8_run (by decide +kernel)

def box21109_4_gram6 : Tree 12 := .split 2 0x964090b7 1 2 (66585502687715) box21109_4_gram7 box21109_4_gram8
private theorem box21109_4_gram6_checked : box21109_4_gram6.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box21109_4_gram6_run box21109_4_gram6_left_eq box21109_4_gram6_right_eq box21109_4_gram7_checked box21109_4_gram8_checked

private def box21109_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram5_right.bind (run row21109Orientation.signs 32 0x4097908790b6b09690b4b07490748074985495a37453b043984196b0b46096407340914074b9a3b891b790b7b476b07690b4b074b3a2b052813276b1b2718271b261b32174b9b476b176b1a5b46276b1b571b271b261b176b1a5b5767453762173207120))).map Grid.toRows)
private def box21109_4_gram9_run0 : Option (Grid 12) := box21109_4_gram9_run0Rows.map Grid.ofRows
private theorem box21109_4_gram9_run0_eq : (box21109_4_gram5_right.bind (run row21109Orientation.signs 32 0x4097908790b6b09690b4b07490748074985495a37453b043984196b0b46096407340914074b9a3b891b790b7b476b07690b4b074b3a2b052813276b1b2718271b261b32174b9b476b176b1a5b46276b1b571b271b261b176b1a5b5767453762173207120)) = box21109_4_gram9_run0 := by decide +kernel

private def box21109_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram9_run0.bind (run row21109Orientation.signs 18 0x4097908790b6b09690b4b07490748074985495a37453b043984196b0b460964073409140))).map Grid.toRows)
private def box21109_4_gram9_run32 : Option (Grid 12) := box21109_4_gram9_run32Rows.map Grid.ofRows
private theorem box21109_4_gram9_run32_eq : (box21109_4_gram9_run0.bind (run row21109Orientation.signs 18 0x4097908790b6b09690b4b07490748074985495a37453b043984196b0b460964073409140)) = box21109_4_gram9_run32 := by decide +kernel

private theorem box21109_4_gram9_run : box21109_4_gram5_right.bind (run row21109Orientation.signs 50 0x4097908790b6b09690b4b07490748074985495a37453b043984196b0b46096407340914074b9a3b891b790b7b476b07690b4b074b3a2b052813276b1b2718271b261b32174b9b476b176b1a5b46276b1b571b271b261b176b1a5b5767453762173207120) = box21109_4_gram9_run32 :=
  run_from_eq row21109Orientation.signs 32 18 0x4097908790b6b09690b4b07490748074985495a37453b043984196b0b46096407340914074b9a3b891b790b7b476b07690b4b074b3a2b052813276b1b2718271b261b32174b9b476b176b1a5b46276b1b571b271b261b176b1a5b5767453762173207120 box21109_4_gram9_run0_eq (box21109_4_gram9_run32_eq)

def box21109_4_gram9 : Tree 12 := .close 50 0x4097908790b6b09690b4b07490748074985495a37453b043984196b0b46096407340914074b9a3b891b790b7b476b07690b4b074b3a2b052813276b1b2718271b261b32174b9b476b176b1a5b46276b1b571b271b261b176b1a5b5767453762173207120
private theorem box21109_4_gram9_checked : box21109_4_gram9.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box21109_4_gram9_run (by decide +kernel)

def box21109_4_gram5 : Tree 12 := .split 2 0x61406052 0 7 (190957546798716) box21109_4_gram6 box21109_4_gram9
private theorem box21109_4_gram5_checked : box21109_4_gram5.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box21109_4_gram5_run box21109_4_gram5_left_eq box21109_4_gram5_right_eq box21109_4_gram6_checked box21109_4_gram9_checked

def box21109_4_gram3 : Tree 12 := .split 51 0x654363406052a054b08365438043a432423153215021634054103210b3a5b1a57385b583a4538453425321536052a1325321502154103210b3a5b583a25321536543532150216340321021536052532132102153654353215410321021535321502132102153 0 7 (175171723203457) box21109_4_gram4 box21109_4_gram5
private theorem box21109_4_gram3_checked : box21109_4_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box21109_4_gram3_run box21109_4_gram3_left_eq box21109_4_gram3_right_eq box21109_4_gram4_checked box21109_4_gram5_checked

private def box21109_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram2_right.bind (run row21109Orientation.signs 20 0x65438043a13253215021213042103210b3a5738592a3b58342315321213032108453a25321303210))).map Grid.toRows)
private def box21109_4_gram10_run0 : Option (Grid 12) := box21109_4_gram10_run0Rows.map Grid.ofRows
private theorem box21109_4_gram10_run0_eq : (box21109_4_gram2_right.bind (run row21109Orientation.signs 20 0x65438043a13253215021213042103210b3a5738592a3b58342315321213032108453a25321303210)) = box21109_4_gram10_run0 := by decide +kernel

private theorem box21109_4_gram10_run : box21109_4_gram2_right.bind (run row21109Orientation.signs 20 0x65438043a13253215021213042103210b3a5738592a3b58342315321213032108453a25321303210) = box21109_4_gram10_run0 :=
  box21109_4_gram10_run0_eq

private def box21109_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram10_run0 0 0 0 7 (175171723203457) false).map Grid.toRows)
private def box21109_4_gram10_left : Option (Grid 12) := box21109_4_gram10_leftRows.map Grid.ofRows
private theorem box21109_4_gram10_left_eq : splitChild? row21109Orientation.signs box21109_4_gram10_run0 0 0 0 7 (175171723203457) false = box21109_4_gram10_left := by decide +kernel

private def box21109_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram10_run0 0 0 0 7 (175171723203457) true).map Grid.toRows)
private def box21109_4_gram10_right : Option (Grid 12) := box21109_4_gram10_rightRows.map Grid.ofRows
private theorem box21109_4_gram10_right_eq : splitChild? row21109Orientation.signs box21109_4_gram10_run0 0 0 0 7 (175171723203457) true = box21109_4_gram10_right := by decide +kernel

private def box21109_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram10_left.bind (run row21109Orientation.signs 32 0xb094b084b0646072b46276b1b261b490b290b1406140b7a890b7b497b297b09692a3b093b083b173a25376929072a732713296407420b7a873a890b7b397b1a5a793b083927390726052a73265217321745061407120))).map Grid.toRows)
private def box21109_4_gram11_run0 : Option (Grid 12) := box21109_4_gram11_run0Rows.map Grid.ofRows
private theorem box21109_4_gram11_run0_eq : (box21109_4_gram10_left.bind (run row21109Orientation.signs 32 0xb094b084b0646072b46276b1b261b490b290b1406140b7a890b7b497b297b09692a3b093b083b173a25376929072a732713296407420b7a873a890b7b397b1a5a793b083927390726052a73265217321745061407120)) = box21109_4_gram11_run0 := by decide +kernel

private def box21109_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram11_run0.bind (run row21109Orientation.signs 11 0xb094b084b0646072b46276b1b261b490b290b1406140))).map Grid.toRows)
private def box21109_4_gram11_run32 : Option (Grid 12) := box21109_4_gram11_run32Rows.map Grid.ofRows
private theorem box21109_4_gram11_run32_eq : (box21109_4_gram11_run0.bind (run row21109Orientation.signs 11 0xb094b084b0646072b46276b1b261b490b290b1406140)) = box21109_4_gram11_run32 := by decide +kernel

private theorem box21109_4_gram11_run : box21109_4_gram10_left.bind (run row21109Orientation.signs 43 0xb094b084b0646072b46276b1b261b490b290b1406140b7a890b7b497b297b09692a3b093b083b173a25376929072a732713296407420b7a873a890b7b397b1a5a793b083927390726052a73265217321745061407120) = box21109_4_gram11_run32 :=
  run_from_eq row21109Orientation.signs 32 11 0xb094b084b0646072b46276b1b261b490b290b1406140b7a890b7b497b297b09692a3b093b083b173a25376929072a732713296407420b7a873a890b7b397b1a5a793b083927390726052a73265217321745061407120 box21109_4_gram11_run0_eq (box21109_4_gram11_run32_eq)

def box21109_4_gram11 : Tree 12 := .close 43 0xb094b084b0646072b46276b1b261b490b290b1406140b7a890b7b497b297b09692a3b093b083b173a25376929072a732713296407420b7a873a890b7b397b1a5a793b083927390726052a73265217321745061407120
private theorem box21109_4_gram11_checked : box21109_4_gram11.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box21109_4_gram11_run (by decide +kernel)

private def box21109_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram10_right.bind (run row21109Orientation.signs 11 0x6140605265436340b3a5b5836052b3a5652161407320))).map Grid.toRows)
private def box21109_4_gram12_run0 : Option (Grid 12) := box21109_4_gram12_run0Rows.map Grid.ofRows
private theorem box21109_4_gram12_run0_eq : (box21109_4_gram10_right.bind (run row21109Orientation.signs 11 0x6140605265436340b3a5b5836052b3a5652161407320)) = box21109_4_gram12_run0 := by decide +kernel

private theorem box21109_4_gram12_run : box21109_4_gram10_right.bind (run row21109Orientation.signs 11 0x6140605265436340b3a5b5836052b3a5652161407320) = box21109_4_gram12_run0 :=
  box21109_4_gram12_run0_eq

private def box21109_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram12_run0 0 0 0 7 (190957546798716) false).map Grid.toRows)
private def box21109_4_gram12_left : Option (Grid 12) := box21109_4_gram12_leftRows.map Grid.ofRows
private theorem box21109_4_gram12_left_eq : splitChild? row21109Orientation.signs box21109_4_gram12_run0 0 0 0 7 (190957546798716) false = box21109_4_gram12_left := by decide +kernel

private def box21109_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram12_run0 0 0 0 7 (190957546798716) true).map Grid.toRows)
private def box21109_4_gram12_right : Option (Grid 12) := box21109_4_gram12_rightRows.map Grid.ofRows
private theorem box21109_4_gram12_right_eq : splitChild? row21109Orientation.signs box21109_4_gram12_run0 0 0 0 7 (190957546798716) true = box21109_4_gram12_right := by decide +kernel

private def box21109_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram12_left.bind (run row21109Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box21109_4_gram13_run0 : Option (Grid 12) := box21109_4_gram13_run0Rows.map Grid.ofRows
private theorem box21109_4_gram13_run0_eq : (box21109_4_gram12_left.bind (run row21109Orientation.signs 1 0xb1a5)) = box21109_4_gram13_run0 := by decide +kernel

private theorem box21109_4_gram13_run : box21109_4_gram12_left.bind (run row21109Orientation.signs 1 0xb1a5) = box21109_4_gram13_run0 :=
  box21109_4_gram13_run0_eq

private def box21109_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram13_run0 0 0 1 2 (92144080685503) false).map Grid.toRows)
private def box21109_4_gram13_left : Option (Grid 12) := box21109_4_gram13_leftRows.map Grid.ofRows
private theorem box21109_4_gram13_left_eq : splitChild? row21109Orientation.signs box21109_4_gram13_run0 0 0 1 2 (92144080685503) false = box21109_4_gram13_left := by decide +kernel

private def box21109_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram13_run0 0 0 1 2 (92144080685503) true).map Grid.toRows)
private def box21109_4_gram13_right : Option (Grid 12) := box21109_4_gram13_rightRows.map Grid.ofRows
private theorem box21109_4_gram13_right_eq : splitChild? row21109Orientation.signs box21109_4_gram13_run0 0 0 1 2 (92144080685503) true = box21109_4_gram13_right := by decide +kernel

private def box21109_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram13_left.bind (run row21109Orientation.signs 32 0xb096b0769076b084b06490546072b462b03276b1b271b261762196406140b7a8b4979087b1a59854a793b583b2839573b1738453745360526542a7327532a13282716521732153215021712042103210))).map Grid.toRows)
private def box21109_4_gram14_run0 : Option (Grid 12) := box21109_4_gram14_run0Rows.map Grid.ofRows
private theorem box21109_4_gram14_run0_eq : (box21109_4_gram13_left.bind (run row21109Orientation.signs 32 0xb096b0769076b084b06490546072b462b03276b1b271b261762196406140b7a8b4979087b1a59854a793b583b2839573b1738453745360526542a7327532a13282716521732153215021712042103210)) = box21109_4_gram14_run0 := by decide +kernel

private def box21109_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram14_run0.bind (run row21109Orientation.signs 8 0xb096b0769076b084b06490546072b462))).map Grid.toRows)
private def box21109_4_gram14_run32 : Option (Grid 12) := box21109_4_gram14_run32Rows.map Grid.ofRows
private theorem box21109_4_gram14_run32_eq : (box21109_4_gram14_run0.bind (run row21109Orientation.signs 8 0xb096b0769076b084b06490546072b462)) = box21109_4_gram14_run32 := by decide +kernel

private theorem box21109_4_gram14_run : box21109_4_gram13_left.bind (run row21109Orientation.signs 40 0xb096b0769076b084b06490546072b462b03276b1b271b261762196406140b7a8b4979087b1a59854a793b583b2839573b1738453745360526542a7327532a13282716521732153215021712042103210) = box21109_4_gram14_run32 :=
  run_from_eq row21109Orientation.signs 32 8 0xb096b0769076b084b06490546072b462b03276b1b271b261762196406140b7a8b4979087b1a59854a793b583b2839573b1738453745360526542a7327532a13282716521732153215021712042103210 box21109_4_gram14_run0_eq (box21109_4_gram14_run32_eq)

def box21109_4_gram14 : Tree 12 := .close 40 0xb096b0769076b084b06490546072b462b03276b1b271b261762196406140b7a8b4979087b1a59854a793b583b2839573b1738453745360526542a7327532a13282716521732153215021712042103210
private theorem box21109_4_gram14_checked : box21109_4_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box21109_4_gram14_run (by decide +kernel)

private def box21109_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram13_right.bind (run row21109Orientation.signs 12 0x724074204210749595a39573753273215321213071203210))).map Grid.toRows)
private def box21109_4_gram15_run0 : Option (Grid 12) := box21109_4_gram15_run0Rows.map Grid.ofRows
private theorem box21109_4_gram15_run0_eq : (box21109_4_gram13_right.bind (run row21109Orientation.signs 12 0x724074204210749595a39573753273215321213071203210)) = box21109_4_gram15_run0 := by decide +kernel

private theorem box21109_4_gram15_run : box21109_4_gram13_right.bind (run row21109Orientation.signs 12 0x724074204210749595a39573753273215321213071203210) = box21109_4_gram15_run0 :=
  box21109_4_gram15_run0_eq

def box21109_4_gram15 : Tree 12 := .close 12 0x724074204210749595a39573753273215321213071203210
private theorem box21109_4_gram15_checked : box21109_4_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box21109_4_gram15_run (by decide +kernel)

def box21109_4_gram13 : Tree 12 := .split 1 0xb1a5 1 2 (92144080685503) box21109_4_gram14 box21109_4_gram15
private theorem box21109_4_gram13_checked : box21109_4_gram13.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box21109_4_gram13_run box21109_4_gram13_left_eq box21109_4_gram13_right_eq box21109_4_gram14_checked box21109_4_gram15_checked

private def box21109_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram12_right.bind (run row21109Orientation.signs 4 0xb175753273207120))).map Grid.toRows)
private def box21109_4_gram16_run0 : Option (Grid 12) := box21109_4_gram16_run0Rows.map Grid.ofRows
private theorem box21109_4_gram16_run0_eq : (box21109_4_gram12_right.bind (run row21109Orientation.signs 4 0xb175753273207120)) = box21109_4_gram16_run0 := by decide +kernel

private theorem box21109_4_gram16_run : box21109_4_gram12_right.bind (run row21109Orientation.signs 4 0xb175753273207120) = box21109_4_gram16_run0 :=
  box21109_4_gram16_run0_eq

private def box21109_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram16_run0 0 0 1 2 (92144080685503) false).map Grid.toRows)
private def box21109_4_gram16_left : Option (Grid 12) := box21109_4_gram16_leftRows.map Grid.ofRows
private theorem box21109_4_gram16_left_eq : splitChild? row21109Orientation.signs box21109_4_gram16_run0 0 0 1 2 (92144080685503) false = box21109_4_gram16_left := by decide +kernel

private def box21109_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_4_gram16_run0 0 0 1 2 (92144080685503) true).map Grid.toRows)
private def box21109_4_gram16_right : Option (Grid 12) := box21109_4_gram16_rightRows.map Grid.ofRows
private theorem box21109_4_gram16_right_eq : splitChild? row21109Orientation.signs box21109_4_gram16_run0 0 0 1 2 (92144080685503) true = box21109_4_gram16_right := by decide +kernel

private def box21109_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram16_left.bind (run row21109Orientation.signs 32 0xb794b462746276b1b271b761b26176216140b7a8b497b176b1a5b583745360526542a7328532a1328271a7514231762165217321532150217420712042103210))).map Grid.toRows)
private def box21109_4_gram17_run0 : Option (Grid 12) := box21109_4_gram17_run0Rows.map Grid.ofRows
private theorem box21109_4_gram17_run0_eq : (box21109_4_gram16_left.bind (run row21109Orientation.signs 32 0xb794b462746276b1b271b761b26176216140b7a8b497b176b1a5b583745360526542a7328532a1328271a7514231762165217321532150217420712042103210)) = box21109_4_gram17_run0 := by decide +kernel

private theorem box21109_4_gram17_run : box21109_4_gram16_left.bind (run row21109Orientation.signs 32 0xb794b462746276b1b271b761b26176216140b7a8b497b176b1a5b583745360526542a7328532a1328271a7514231762165217321532150217420712042103210) = box21109_4_gram17_run0 :=
  box21109_4_gram17_run0_eq

def box21109_4_gram17 : Tree 12 := .close 32 0xb794b462746276b1b271b761b26176216140b7a8b497b176b1a5b583745360526542a7328532a1328271a7514231762165217321532150217420712042103210
private theorem box21109_4_gram17_checked : box21109_4_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box21109_4_gram17_run (by decide +kernel)

private def box21109_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram16_right.bind (run row21109Orientation.signs 32 0xb094b064b462b0526052b271b261654061402130712042103210b7a8b4979087b17674959875b175985495a3a793b17365426042a7327532843280328271805154314231762173215321502121307420712042103210))).map Grid.toRows)
private def box21109_4_gram18_run0 : Option (Grid 12) := box21109_4_gram18_run0Rows.map Grid.ofRows
private theorem box21109_4_gram18_run0_eq : (box21109_4_gram16_right.bind (run row21109Orientation.signs 32 0xb094b064b462b0526052b271b261654061402130712042103210b7a8b4979087b17674959875b175985495a3a793b17365426042a7327532843280328271805154314231762173215321502121307420712042103210)) = box21109_4_gram18_run0 := by decide +kernel

private def box21109_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_4_gram18_run0.bind (run row21109Orientation.signs 11 0xb094b064b462b0526052b271b2616540614021307120))).map Grid.toRows)
private def box21109_4_gram18_run32 : Option (Grid 12) := box21109_4_gram18_run32Rows.map Grid.ofRows
private theorem box21109_4_gram18_run32_eq : (box21109_4_gram18_run0.bind (run row21109Orientation.signs 11 0xb094b064b462b0526052b271b2616540614021307120)) = box21109_4_gram18_run32 := by decide +kernel

private theorem box21109_4_gram18_run : box21109_4_gram16_right.bind (run row21109Orientation.signs 43 0xb094b064b462b0526052b271b261654061402130712042103210b7a8b4979087b17674959875b175985495a3a793b17365426042a7327532843280328271805154314231762173215321502121307420712042103210) = box21109_4_gram18_run32 :=
  run_from_eq row21109Orientation.signs 32 11 0xb094b064b462b0526052b271b261654061402130712042103210b7a8b4979087b17674959875b175985495a3a793b17365426042a7327532843280328271805154314231762173215321502121307420712042103210 box21109_4_gram18_run0_eq (box21109_4_gram18_run32_eq)

def box21109_4_gram18 : Tree 12 := .close 43 0xb094b064b462b0526052b271b261654061402130712042103210b7a8b4979087b17674959875b175985495a3a793b17365426042a7327532843280328271805154314231762173215321502121307420712042103210
private theorem box21109_4_gram18_checked : box21109_4_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box21109_4_gram18_run (by decide +kernel)

def box21109_4_gram16 : Tree 12 := .split 4 0xb175753273207120 1 2 (92144080685503) box21109_4_gram17 box21109_4_gram18
private theorem box21109_4_gram16_checked : box21109_4_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box21109_4_gram16_run box21109_4_gram16_left_eq box21109_4_gram16_right_eq box21109_4_gram17_checked box21109_4_gram18_checked

def box21109_4_gram12 : Tree 12 := .split 11 0x6140605265436340b3a5b5836052b3a5652161407320 0 7 (190957546798716) box21109_4_gram13 box21109_4_gram16
private theorem box21109_4_gram12_checked : box21109_4_gram12.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box21109_4_gram12_run box21109_4_gram12_left_eq box21109_4_gram12_right_eq box21109_4_gram13_checked box21109_4_gram16_checked

def box21109_4_gram10 : Tree 12 := .split 20 0x65438043a13253215021213042103210b3a5738592a3b58342315321213032108453a25321303210 0 7 (175171723203457) box21109_4_gram11 box21109_4_gram12
private theorem box21109_4_gram10_checked : box21109_4_gram10.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21109_4_gram10_run box21109_4_gram10_left_eq box21109_4_gram10_right_eq box21109_4_gram11_checked box21109_4_gram12_checked

def box21109_4_gram2 : Tree 12 := .split 0 0x0 1 2 (81964124993125) box21109_4_gram3 box21109_4_gram10
private theorem box21109_4_gram2_checked : box21109_4_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_4_gram2_run box21109_4_gram2_left_eq box21109_4_gram2_right_eq box21109_4_gram3_checked box21109_4_gram10_checked

def box21109_4_gram0 : Tree 12 := .split 35 0xb3a5b58380435481b3a5b58384535481b3a5b583845354324231843021303210b3a5b375b593849398538051502121303210748595a342532153904332606340213063103210 0 7 (143600076012939) box21109_4_gram1 box21109_4_gram2
private theorem box21109_4_gram0_checked : box21109_4_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_4_start = true :=
  Tree.checkToFrom_split_eq box21109_4_gram0_run box21109_4_gram0_left_eq box21109_4_gram0_right_eq box21109_4_gram1_checked box21109_4_gram2_checked

def box21109_4 : CoherenceTree 12 := .box box21109_4_gram0

theorem box21109_4_checked : box21109_4.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21109_4_gram0)
    box21109_4_start_eq box21109_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
