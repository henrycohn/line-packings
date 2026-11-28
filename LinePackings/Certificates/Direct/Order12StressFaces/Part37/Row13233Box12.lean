module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13233_12_start : Option (Grid 12) := box13233_12_startRows.map Grid.ofRows
private theorem box13233_12_start_eq : (some (angleStart row13233Pattern row13233Cuts (208221114021707, 208590549928640))) = box13233_12_start := by decide +kernel

private def box13233_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_start.bind (run row13233Orientation.signs 5 0x213032102130a9b69174))).map Grid.toRows)
private def box13233_12_gram0_run0 : Option (Grid 12) := box13233_12_gram0_run0Rows.map Grid.ofRows
private theorem box13233_12_gram0_run0_eq : (box13233_12_start.bind (run row13233Orientation.signs 5 0x213032102130a9b69174)) = box13233_12_gram0_run0 := by decide +kernel

private theorem box13233_12_gram0_run : box13233_12_start.bind (run row13233Orientation.signs 5 0x213032102130a9b69174) = box13233_12_gram0_run0 :=
  box13233_12_gram0_run0_eq

private def box13233_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram0_run0 0 0 4 8 (112755368637840) false).map Grid.toRows)
private def box13233_12_gram0_left : Option (Grid 12) := box13233_12_gram0_leftRows.map Grid.ofRows
private theorem box13233_12_gram0_left_eq : splitChild? row13233Orientation.signs box13233_12_gram0_run0 0 0 4 8 (112755368637840) false = box13233_12_gram0_left := by decide +kernel

private def box13233_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram0_run0 0 0 4 8 (112755368637840) true).map Grid.toRows)
private def box13233_12_gram0_right : Option (Grid 12) := box13233_12_gram0_rightRows.map Grid.ofRows
private theorem box13233_12_gram0_right_eq : splitChild? row13233Orientation.signs box13233_12_gram0_run0 0 0 4 8 (112755368637840) true = box13233_12_gram0_right := by decide +kernel

private def box13233_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram0_left.bind (run row13233Orientation.signs 1 0x8194))).map Grid.toRows)
private def box13233_12_gram1_run0 : Option (Grid 12) := box13233_12_gram1_run0Rows.map Grid.ofRows
private theorem box13233_12_gram1_run0_eq : (box13233_12_gram0_left.bind (run row13233Orientation.signs 1 0x8194)) = box13233_12_gram1_run0 := by decide +kernel

private theorem box13233_12_gram1_run : box13233_12_gram0_left.bind (run row13233Orientation.signs 1 0x8194) = box13233_12_gram1_run0 :=
  box13233_12_gram1_run0_eq

private def box13233_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram1_run0 0 0 8 10 (-104702738867983) false).map Grid.toRows)
private def box13233_12_gram1_left : Option (Grid 12) := box13233_12_gram1_leftRows.map Grid.ofRows
private theorem box13233_12_gram1_left_eq : splitChild? row13233Orientation.signs box13233_12_gram1_run0 0 0 8 10 (-104702738867983) false = box13233_12_gram1_left := by decide +kernel

private def box13233_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram1_run0 0 0 8 10 (-104702738867983) true).map Grid.toRows)
private def box13233_12_gram1_right : Option (Grid 12) := box13233_12_gram1_rightRows.map Grid.ofRows
private theorem box13233_12_gram1_right_eq : splitChild? row13233Orientation.signs box13233_12_gram1_run0 0 0 8 10 (-104702738867983) true = box13233_12_gram1_right := by decide +kernel

private def box13233_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_12_gram2_run0 : Option (Grid 12) := box13233_12_gram2_run0Rows.map Grid.ofRows
private theorem box13233_12_gram2_run0_eq : (box13233_12_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_12_gram2_run0 := by decide +kernel

private theorem box13233_12_gram2_run : box13233_12_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_12_gram2_run0 :=
  box13233_12_gram2_run0_eq

def box13233_12_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_12_gram2_checked : box13233_12_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram2_run (by decide +kernel)

private theorem box13233_12_gram3_run : box13233_12_gram1_right.bind (run row13233Orientation.signs 0 0x0) = box13233_12_gram1_right :=
  run_from_zero row13233Orientation.signs 0 box13233_12_gram1_right

private def box13233_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram1_right 0 0 4 8 (69671765061149) false).map Grid.toRows)
private def box13233_12_gram3_left : Option (Grid 12) := box13233_12_gram3_leftRows.map Grid.ofRows
private theorem box13233_12_gram3_left_eq : splitChild? row13233Orientation.signs box13233_12_gram1_right 0 0 4 8 (69671765061149) false = box13233_12_gram3_left := by decide +kernel

private def box13233_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram1_right 0 0 4 8 (69671765061149) true).map Grid.toRows)
private def box13233_12_gram3_right : Option (Grid 12) := box13233_12_gram3_rightRows.map Grid.ofRows
private theorem box13233_12_gram3_right_eq : splitChild? row13233Orientation.signs box13233_12_gram1_right 0 0 4 8 (69671765061149) true = box13233_12_gram3_right := by decide +kernel

private def box13233_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram3_left.bind (run row13233Orientation.signs 9 0x837474834310403143104031431040314387))).map Grid.toRows)
private def box13233_12_gram4_run0 : Option (Grid 12) := box13233_12_gram4_run0Rows.map Grid.ofRows
private theorem box13233_12_gram4_run0_eq : (box13233_12_gram3_left.bind (run row13233Orientation.signs 9 0x837474834310403143104031431040314387)) = box13233_12_gram4_run0 := by decide +kernel

private theorem box13233_12_gram4_run : box13233_12_gram3_left.bind (run row13233Orientation.signs 9 0x837474834310403143104031431040314387) = box13233_12_gram4_run0 :=
  box13233_12_gram4_run0_eq

def box13233_12_gram4 : Tree 12 := .close 9 0x837474834310403143104031431040314387
private theorem box13233_12_gram4_checked : box13233_12_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram4_run (by decide +kernel)

private def box13233_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387))).map Grid.toRows)
private def box13233_12_gram5_run0 : Option (Grid 12) := box13233_12_gram5_run0Rows.map Grid.ofRows
private theorem box13233_12_gram5_run0_eq : (box13233_12_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387)) = box13233_12_gram5_run0 := by decide +kernel

private theorem box13233_12_gram5_run : box13233_12_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387) = box13233_12_gram5_run0 :=
  box13233_12_gram5_run0_eq

private def box13233_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram5_run0 0 0 8 10 (-65645450176221) false).map Grid.toRows)
private def box13233_12_gram5_left : Option (Grid 12) := box13233_12_gram5_leftRows.map Grid.ofRows
private theorem box13233_12_gram5_left_eq : splitChild? row13233Orientation.signs box13233_12_gram5_run0 0 0 8 10 (-65645450176221) false = box13233_12_gram5_left := by decide +kernel

private def box13233_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram5_run0 0 0 8 10 (-65645450176221) true).map Grid.toRows)
private def box13233_12_gram5_right : Option (Grid 12) := box13233_12_gram5_rightRows.map Grid.ofRows
private theorem box13233_12_gram5_right_eq : splitChild? row13233Orientation.signs box13233_12_gram5_run0 0 0 8 10 (-65645450176221) true = box13233_12_gram5_right := by decide +kernel

private def box13233_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram5_left.bind (run row13233Orientation.signs 6 0x80414031431081a781a3a387))).map Grid.toRows)
private def box13233_12_gram6_run0 : Option (Grid 12) := box13233_12_gram6_run0Rows.map Grid.ofRows
private theorem box13233_12_gram6_run0_eq : (box13233_12_gram5_left.bind (run row13233Orientation.signs 6 0x80414031431081a781a3a387)) = box13233_12_gram6_run0 := by decide +kernel

private theorem box13233_12_gram6_run : box13233_12_gram5_left.bind (run row13233Orientation.signs 6 0x80414031431081a781a3a387) = box13233_12_gram6_run0 :=
  box13233_12_gram6_run0_eq

def box13233_12_gram6 : Tree 12 := .close 6 0x80414031431081a781a3a387
private theorem box13233_12_gram6_checked : box13233_12_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram6_run (by decide +kernel)

private def box13233_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram5_right.bind (run row13233Orientation.signs 8 0x4310a041403143104031431040314310))).map Grid.toRows)
private def box13233_12_gram7_run0 : Option (Grid 12) := box13233_12_gram7_run0Rows.map Grid.ofRows
private theorem box13233_12_gram7_run0_eq : (box13233_12_gram5_right.bind (run row13233Orientation.signs 8 0x4310a041403143104031431040314310)) = box13233_12_gram7_run0 := by decide +kernel

private theorem box13233_12_gram7_run : box13233_12_gram5_right.bind (run row13233Orientation.signs 8 0x4310a041403143104031431040314310) = box13233_12_gram7_run0 :=
  box13233_12_gram7_run0_eq

private def box13233_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram7_run0 0 0 4 8 (91213566849494) false).map Grid.toRows)
private def box13233_12_gram7_left : Option (Grid 12) := box13233_12_gram7_leftRows.map Grid.ofRows
private theorem box13233_12_gram7_left_eq : splitChild? row13233Orientation.signs box13233_12_gram7_run0 0 0 4 8 (91213566849494) false = box13233_12_gram7_left := by decide +kernel

private def box13233_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram7_run0 0 0 4 8 (91213566849494) true).map Grid.toRows)
private def box13233_12_gram7_right : Option (Grid 12) := box13233_12_gram7_rightRows.map Grid.ofRows
private theorem box13233_12_gram7_right_eq : splitChild? row13233Orientation.signs box13233_12_gram7_run0 0 0 4 8 (91213566849494) true = box13233_12_gram7_right := by decide +kernel

private def box13233_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram7_left.bind (run row13233Orientation.signs 32 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4978490847084a874b074a07474838073704340314310b0a74387b7a47084748380737043403143104387a0847084748370838043403143104031b7a84387b8a4))).map Grid.toRows)
private def box13233_12_gram8_run0 : Option (Grid 12) := box13233_12_gram8_run0Rows.map Grid.ofRows
private theorem box13233_12_gram8_run0_eq : (box13233_12_gram7_left.bind (run row13233Orientation.signs 32 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4978490847084a874b074a07474838073704340314310b0a74387b7a47084748380737043403143104387a0847084748370838043403143104031b7a84387b8a4)) = box13233_12_gram8_run0 := by decide +kernel

private def box13233_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram8_run0.bind (run row13233Orientation.signs 32 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4))).map Grid.toRows)
private def box13233_12_gram8_run32 : Option (Grid 12) := box13233_12_gram8_run32Rows.map Grid.ofRows
private theorem box13233_12_gram8_run32_eq : (box13233_12_gram8_run0.bind (run row13233Orientation.signs 32 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4)) = box13233_12_gram8_run32 := by decide +kernel

private def box13233_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram8_run32.bind (run row13233Orientation.signs 1 0x9721))).map Grid.toRows)
private def box13233_12_gram8_run64 : Option (Grid 12) := box13233_12_gram8_run64Rows.map Grid.ofRows
private theorem box13233_12_gram8_run64_eq : (box13233_12_gram8_run32.bind (run row13233Orientation.signs 1 0x9721)) = box13233_12_gram8_run64 := by decide +kernel

private theorem box13233_12_gram8_run : box13233_12_gram7_left.bind (run row13233Orientation.signs 65 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4978490847084a874b074a07474838073704340314310b0a74387b7a47084748380737043403143104387a0847084748370838043403143104031b7a84387b8a4) = box13233_12_gram8_run64 :=
  run_from_eq row13233Orientation.signs 32 33 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4978490847084a874b074a07474838073704340314310b0a74387b7a47084748380737043403143104387a0847084748370838043403143104031b7a84387b8a4 box13233_12_gram8_run0_eq (run_from_eq row13233Orientation.signs 32 1 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4 box13233_12_gram8_run32_eq (box13233_12_gram8_run64_eq))

def box13233_12_gram8 : Tree 12 := .close 65 0x9721729021303210219792a690a6a0b49784918490847084a974b07474838473807381437043a971403172a0a260a23072307130431060b9b0a7a3874387a0b4b7a4978490847084a874b074a07474838073704340314310b0a74387b7a47084748380737043403143104387a0847084748370838043403143104031b7a84387b8a4
private theorem box13233_12_gram8_checked : box13233_12_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram8_run (by decide +kernel)

private def box13233_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram7_right.bind (run row13233Orientation.signs 1 0x64a8))).map Grid.toRows)
private def box13233_12_gram9_run0 : Option (Grid 12) := box13233_12_gram9_run0Rows.map Grid.ofRows
private theorem box13233_12_gram9_run0_eq : (box13233_12_gram7_right.bind (run row13233Orientation.signs 1 0x64a8)) = box13233_12_gram9_run0 := by decide +kernel

private theorem box13233_12_gram9_run : box13233_12_gram7_right.bind (run row13233Orientation.signs 1 0x64a8) = box13233_12_gram9_run0 :=
  box13233_12_gram9_run0_eq

private def box13233_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram9_run0 0 0 8 10 (-46116805830340) false).map Grid.toRows)
private def box13233_12_gram9_left : Option (Grid 12) := box13233_12_gram9_leftRows.map Grid.ofRows
private theorem box13233_12_gram9_left_eq : splitChild? row13233Orientation.signs box13233_12_gram9_run0 0 0 8 10 (-46116805830340) false = box13233_12_gram9_left := by decide +kernel

private def box13233_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram9_run0 0 0 8 10 (-46116805830340) true).map Grid.toRows)
private def box13233_12_gram9_right : Option (Grid 12) := box13233_12_gram9_rightRows.map Grid.ofRows
private theorem box13233_12_gram9_right_eq : splitChild? row13233Orientation.signs box13233_12_gram9_run0 0 0 8 10 (-46116805830340) true = box13233_12_gram9_right := by decide +kernel

private def box13233_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_12_gram10_run0 : Option (Grid 12) := box13233_12_gram10_run0Rows.map Grid.ofRows
private theorem box13233_12_gram10_run0_eq : (box13233_12_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_12_gram10_run0 := by decide +kernel

private theorem box13233_12_gram10_run : box13233_12_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_12_gram10_run0 :=
  box13233_12_gram10_run0_eq

def box13233_12_gram10 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_12_gram10_checked : box13233_12_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram10_run (by decide +kernel)

private def box13233_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram9_right.bind (run row13233Orientation.signs 8 0x4031431040314310403143a8b3a7a387))).map Grid.toRows)
private def box13233_12_gram11_run0 : Option (Grid 12) := box13233_12_gram11_run0Rows.map Grid.ofRows
private theorem box13233_12_gram11_run0_eq : (box13233_12_gram9_right.bind (run row13233Orientation.signs 8 0x4031431040314310403143a8b3a7a387)) = box13233_12_gram11_run0 := by decide +kernel

private theorem box13233_12_gram11_run : box13233_12_gram9_right.bind (run row13233Orientation.signs 8 0x4031431040314310403143a8b3a7a387) = box13233_12_gram11_run0 :=
  box13233_12_gram11_run0_eq

private def box13233_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram11_run0 0 0 4 8 (101984467743667) false).map Grid.toRows)
private def box13233_12_gram11_left : Option (Grid 12) := box13233_12_gram11_leftRows.map Grid.ofRows
private theorem box13233_12_gram11_left_eq : splitChild? row13233Orientation.signs box13233_12_gram11_run0 0 0 4 8 (101984467743667) false = box13233_12_gram11_left := by decide +kernel

private def box13233_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram11_run0 0 0 4 8 (101984467743667) true).map Grid.toRows)
private def box13233_12_gram11_right : Option (Grid 12) := box13233_12_gram11_rightRows.map Grid.ofRows
private theorem box13233_12_gram11_right_eq : splitChild? row13233Orientation.signs box13233_12_gram11_run0 0 0 4 8 (101984467743667) true = box13233_12_gram11_right := by decide +kernel

private def box13233_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram11_left.bind (run row13233Orientation.signs 25 0x409890a6a086a09480946084804340314310438790a6a0846084748380434031431086b964b964a94387b9a4b8a48694a984))).map Grid.toRows)
private def box13233_12_gram12_run0 : Option (Grid 12) := box13233_12_gram12_run0Rows.map Grid.ofRows
private theorem box13233_12_gram12_run0_eq : (box13233_12_gram11_left.bind (run row13233Orientation.signs 25 0x409890a6a086a09480946084804340314310438790a6a0846084748380434031431086b964b964a94387b9a4b8a48694a984)) = box13233_12_gram12_run0 := by decide +kernel

private theorem box13233_12_gram12_run : box13233_12_gram11_left.bind (run row13233Orientation.signs 25 0x409890a6a086a09480946084804340314310438790a6a0846084748380434031431086b964b964a94387b9a4b8a48694a984) = box13233_12_gram12_run0 :=
  box13233_12_gram12_run0_eq

def box13233_12_gram12 : Tree 12 := .close 25 0x409890a6a086a09480946084804340314310438790a6a0846084748380434031431086b964b964a94387b9a4b8a48694a984
private theorem box13233_12_gram12_checked : box13233_12_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram12_run (by decide +kernel)

private def box13233_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram11_right.bind (run row13233Orientation.signs 32 0xb296b285b9a492b3b25382a032a0a290a94090a6a296a0969286a086b285a094a3849384908460848043b341403182a0431064a890a6a2969286a086b1949184a084608481a3814380434031431086b964b964a9b3a843a892a6b9a4b8a48694a98440314310))).map Grid.toRows)
private def box13233_12_gram13_run0 : Option (Grid 12) := box13233_12_gram13_run0Rows.map Grid.ofRows
private theorem box13233_12_gram13_run0_eq : (box13233_12_gram11_right.bind (run row13233Orientation.signs 32 0xb296b285b9a492b3b25382a032a0a290a94090a6a296a0969286a086b285a094a3849384908460848043b341403182a0431064a890a6a2969286a086b1949184a084608481a3814380434031431086b964b964a9b3a843a892a6b9a4b8a48694a98440314310)) = box13233_12_gram13_run0 := by decide +kernel

private def box13233_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram13_run0.bind (run row13233Orientation.signs 19 0xb296b285b9a492b3b25382a032a0a290a94090a6a296a0969286a086b285a094a38493849084))).map Grid.toRows)
private def box13233_12_gram13_run32 : Option (Grid 12) := box13233_12_gram13_run32Rows.map Grid.ofRows
private theorem box13233_12_gram13_run32_eq : (box13233_12_gram13_run0.bind (run row13233Orientation.signs 19 0xb296b285b9a492b3b25382a032a0a290a94090a6a296a0969286a086b285a094a38493849084)) = box13233_12_gram13_run32 := by decide +kernel

private theorem box13233_12_gram13_run : box13233_12_gram11_right.bind (run row13233Orientation.signs 51 0xb296b285b9a492b3b25382a032a0a290a94090a6a296a0969286a086b285a094a3849384908460848043b341403182a0431064a890a6a2969286a086b1949184a084608481a3814380434031431086b964b964a9b3a843a892a6b9a4b8a48694a98440314310) = box13233_12_gram13_run32 :=
  run_from_eq row13233Orientation.signs 32 19 0xb296b285b9a492b3b25382a032a0a290a94090a6a296a0969286a086b285a094a3849384908460848043b341403182a0431064a890a6a2969286a086b1949184a084608481a3814380434031431086b964b964a9b3a843a892a6b9a4b8a48694a98440314310 box13233_12_gram13_run0_eq (box13233_12_gram13_run32_eq)

def box13233_12_gram13 : Tree 12 := .close 51 0xb296b285b9a492b3b25382a032a0a290a94090a6a296a0969286a086b285a094a3849384908460848043b341403182a0431064a890a6a2969286a086b1949184a084608481a3814380434031431086b964b964a9b3a843a892a6b9a4b8a48694a98440314310
private theorem box13233_12_gram13_checked : box13233_12_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box13233_12_gram13_run (by decide +kernel)

def box13233_12_gram11 : Tree 12 := .split 8 0x4031431040314310403143a8b3a7a387 4 8 (101984467743667) box13233_12_gram12 box13233_12_gram13
private theorem box13233_12_gram11_checked : box13233_12_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram11_run box13233_12_gram11_left_eq box13233_12_gram11_right_eq box13233_12_gram12_checked box13233_12_gram13_checked

def box13233_12_gram9 : Tree 12 := .split 1 0x64a8 8 10 (-46116805830340) box13233_12_gram10 box13233_12_gram11
private theorem box13233_12_gram9_checked : box13233_12_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram9_run box13233_12_gram9_left_eq box13233_12_gram9_right_eq box13233_12_gram10_checked box13233_12_gram11_checked

def box13233_12_gram7 : Tree 12 := .split 8 0x4310a041403143104031431040314310 4 8 (91213566849494) box13233_12_gram8 box13233_12_gram9
private theorem box13233_12_gram7_checked : box13233_12_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram7_run box13233_12_gram7_left_eq box13233_12_gram7_right_eq box13233_12_gram8_checked box13233_12_gram9_checked

def box13233_12_gram5 : Tree 12 := .split 3 0x904140314387 8 10 (-65645450176221) box13233_12_gram6 box13233_12_gram7
private theorem box13233_12_gram5_checked : box13233_12_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram5_run box13233_12_gram5_left_eq box13233_12_gram5_right_eq box13233_12_gram6_checked box13233_12_gram7_checked

def box13233_12_gram3 : Tree 12 := .split 0 0x0 4 8 (69671765061149) box13233_12_gram4 box13233_12_gram5
private theorem box13233_12_gram3_checked : box13233_12_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram3_run box13233_12_gram3_left_eq box13233_12_gram3_right_eq box13233_12_gram4_checked box13233_12_gram5_checked

def box13233_12_gram1 : Tree 12 := .split 1 0x8194 8 10 (-104702738867983) box13233_12_gram2 box13233_12_gram3
private theorem box13233_12_gram1_checked : box13233_12_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_12_gram1_run box13233_12_gram1_left_eq box13233_12_gram1_right_eq box13233_12_gram2_checked box13233_12_gram3_checked

private def box13233_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram0_right.bind (run row13233Orientation.signs 1 0x5487))).map Grid.toRows)
private def box13233_12_gram14_run0 : Option (Grid 12) := box13233_12_gram14_run0Rows.map Grid.ofRows
private theorem box13233_12_gram14_run0_eq : (box13233_12_gram0_right.bind (run row13233Orientation.signs 1 0x5487)) = box13233_12_gram14_run0 := by decide +kernel

private theorem box13233_12_gram14_run : box13233_12_gram0_right.bind (run row13233Orientation.signs 1 0x5487) = box13233_12_gram14_run0 :=
  box13233_12_gram14_run0_eq

private def box13233_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram14_run0 0 0 8 10 (-84577951003150) false).map Grid.toRows)
private def box13233_12_gram14_left : Option (Grid 12) := box13233_12_gram14_leftRows.map Grid.ofRows
private theorem box13233_12_gram14_left_eq : splitChild? row13233Orientation.signs box13233_12_gram14_run0 0 0 8 10 (-84577951003150) false = box13233_12_gram14_left := by decide +kernel

private def box13233_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram14_run0 0 0 8 10 (-84577951003150) true).map Grid.toRows)
private def box13233_12_gram14_right : Option (Grid 12) := box13233_12_gram14_rightRows.map Grid.ofRows
private theorem box13233_12_gram14_right_eq : splitChild? row13233Orientation.signs box13233_12_gram14_run0 0 0 8 10 (-84577951003150) true = box13233_12_gram14_right := by decide +kernel

private def box13233_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram14_left.bind (run row13233Orientation.signs 7 0x918393a1a38791a481a4a894a984))).map Grid.toRows)
private def box13233_12_gram15_run0 : Option (Grid 12) := box13233_12_gram15_run0Rows.map Grid.ofRows
private theorem box13233_12_gram15_run0_eq : (box13233_12_gram14_left.bind (run row13233Orientation.signs 7 0x918393a1a38791a481a4a894a984)) = box13233_12_gram15_run0 := by decide +kernel

private theorem box13233_12_gram15_run : box13233_12_gram14_left.bind (run row13233Orientation.signs 7 0x918393a1a38791a481a4a894a984) = box13233_12_gram15_run0 :=
  box13233_12_gram15_run0_eq

def box13233_12_gram15 : Tree 12 := .close 7 0x918393a1a38791a481a4a894a984
private theorem box13233_12_gram15_checked : box13233_12_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram15_run (by decide +kernel)

private theorem box13233_12_gram16_run : box13233_12_gram14_right.bind (run row13233Orientation.signs 0 0x0) = box13233_12_gram14_right :=
  run_from_zero row13233Orientation.signs 0 box13233_12_gram14_right

private def box13233_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram14_right 0 0 8 10 (-55583056243804) false).map Grid.toRows)
private def box13233_12_gram16_left : Option (Grid 12) := box13233_12_gram16_leftRows.map Grid.ofRows
private theorem box13233_12_gram16_left_eq : splitChild? row13233Orientation.signs box13233_12_gram14_right 0 0 8 10 (-55583056243804) false = box13233_12_gram16_left := by decide +kernel

private def box13233_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram14_right 0 0 8 10 (-55583056243804) true).map Grid.toRows)
private def box13233_12_gram16_right : Option (Grid 12) := box13233_12_gram16_rightRows.map Grid.ofRows
private theorem box13233_12_gram16_right_eq : splitChild? row13233Orientation.signs box13233_12_gram14_right 0 0 8 10 (-55583056243804) true = box13233_12_gram16_right := by decide +kernel

private def box13233_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_12_gram17_run0 : Option (Grid 12) := box13233_12_gram17_run0Rows.map Grid.ofRows
private theorem box13233_12_gram17_run0_eq : (box13233_12_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_12_gram17_run0 := by decide +kernel

private theorem box13233_12_gram17_run : box13233_12_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_12_gram17_run0 :=
  box13233_12_gram17_run0_eq

def box13233_12_gram17 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_12_gram17_checked : box13233_12_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram17_run (by decide +kernel)

private def box13233_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_12_gram18_run0 : Option (Grid 12) := box13233_12_gram18_run0Rows.map Grid.ofRows
private theorem box13233_12_gram18_run0_eq : (box13233_12_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_12_gram18_run0 := by decide +kernel

private theorem box13233_12_gram18_run : box13233_12_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_12_gram18_run0 :=
  box13233_12_gram18_run0_eq

private def box13233_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram18_run0 0 0 4 8 (135569331309400) false).map Grid.toRows)
private def box13233_12_gram18_left : Option (Grid 12) := box13233_12_gram18_leftRows.map Grid.ofRows
private theorem box13233_12_gram18_left_eq : splitChild? row13233Orientation.signs box13233_12_gram18_run0 0 0 4 8 (135569331309400) false = box13233_12_gram18_left := by decide +kernel

private def box13233_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram18_run0 0 0 4 8 (135569331309400) true).map Grid.toRows)
private def box13233_12_gram18_right : Option (Grid 12) := box13233_12_gram18_rightRows.map Grid.ofRows
private theorem box13233_12_gram18_right_eq : splitChild? row13233Orientation.signs box13233_12_gram18_run0 0 0 4 8 (135569331309400) true = box13233_12_gram18_right := by decide +kernel

private theorem box13233_12_gram19_run : box13233_12_gram18_left.bind (run row13233Orientation.signs 0 0x0) = box13233_12_gram18_left :=
  run_from_zero row13233Orientation.signs 0 box13233_12_gram18_left

private def box13233_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram18_left 0 0 8 10 (-41085608864131) false).map Grid.toRows)
private def box13233_12_gram19_left : Option (Grid 12) := box13233_12_gram19_leftRows.map Grid.ofRows
private theorem box13233_12_gram19_left_eq : splitChild? row13233Orientation.signs box13233_12_gram18_left 0 0 8 10 (-41085608864131) false = box13233_12_gram19_left := by decide +kernel

private def box13233_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram18_left 0 0 8 10 (-41085608864131) true).map Grid.toRows)
private def box13233_12_gram19_right : Option (Grid 12) := box13233_12_gram19_rightRows.map Grid.ofRows
private theorem box13233_12_gram19_right_eq : splitChild? row13233Orientation.signs box13233_12_gram18_left 0 0 8 10 (-41085608864131) true = box13233_12_gram19_right := by decide +kernel

private def box13233_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_12_gram20_run0 : Option (Grid 12) := box13233_12_gram20_run0Rows.map Grid.ofRows
private theorem box13233_12_gram20_run0_eq : (box13233_12_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_12_gram20_run0 := by decide +kernel

private theorem box13233_12_gram20_run : box13233_12_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_12_gram20_run0 :=
  box13233_12_gram20_run0_eq

def box13233_12_gram20 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_12_gram20_checked : box13233_12_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram20_run (by decide +kernel)

private def box13233_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram19_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_12_gram21_run0 : Option (Grid 12) := box13233_12_gram21_run0Rows.map Grid.ofRows
private theorem box13233_12_gram21_run0_eq : (box13233_12_gram19_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_12_gram21_run0 := by decide +kernel

private theorem box13233_12_gram21_run : box13233_12_gram19_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_12_gram21_run0 :=
  box13233_12_gram21_run0_eq

private def box13233_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram21_run0 0 0 4 8 (124162349973620) false).map Grid.toRows)
private def box13233_12_gram21_left : Option (Grid 12) := box13233_12_gram21_leftRows.map Grid.ofRows
private theorem box13233_12_gram21_left_eq : splitChild? row13233Orientation.signs box13233_12_gram21_run0 0 0 4 8 (124162349973620) false = box13233_12_gram21_left := by decide +kernel

private def box13233_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_12_gram21_run0 0 0 4 8 (124162349973620) true).map Grid.toRows)
private def box13233_12_gram21_right : Option (Grid 12) := box13233_12_gram21_rightRows.map Grid.ofRows
private theorem box13233_12_gram21_right_eq : splitChild? row13233Orientation.signs box13233_12_gram21_run0 0 0 4 8 (124162349973620) true = box13233_12_gram21_right := by decide +kernel

private def box13233_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram21_left.bind (run row13233Orientation.signs 32 0x409890a6a0948094804390629231403132a0934021304310321021a990a6a296a0969286a08693849184a0849084608481a3814380434031431086b9b6a864a8a0419041403186b943a892a6b9a4b8a4a984))).map Grid.toRows)
private def box13233_12_gram22_run0 : Option (Grid 12) := box13233_12_gram22_run0Rows.map Grid.ofRows
private theorem box13233_12_gram22_run0_eq : (box13233_12_gram21_left.bind (run row13233Orientation.signs 32 0x409890a6a0948094804390629231403132a0934021304310321021a990a6a296a0969286a08693849184a0849084608481a3814380434031431086b9b6a864a8a0419041403186b943a892a6b9a4b8a4a984)) = box13233_12_gram22_run0 := by decide +kernel

private def box13233_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram22_run0.bind (run row13233Orientation.signs 9 0x409890a6a0948094804390629231403132a0))).map Grid.toRows)
private def box13233_12_gram22_run32 : Option (Grid 12) := box13233_12_gram22_run32Rows.map Grid.ofRows
private theorem box13233_12_gram22_run32_eq : (box13233_12_gram22_run0.bind (run row13233Orientation.signs 9 0x409890a6a0948094804390629231403132a0)) = box13233_12_gram22_run32 := by decide +kernel

private theorem box13233_12_gram22_run : box13233_12_gram21_left.bind (run row13233Orientation.signs 41 0x409890a6a0948094804390629231403132a0934021304310321021a990a6a296a0969286a08693849184a0849084608481a3814380434031431086b9b6a864a8a0419041403186b943a892a6b9a4b8a4a984) = box13233_12_gram22_run32 :=
  run_from_eq row13233Orientation.signs 32 9 0x409890a6a0948094804390629231403132a0934021304310321021a990a6a296a0969286a08693849184a0849084608481a3814380434031431086b9b6a864a8a0419041403186b943a892a6b9a4b8a4a984 box13233_12_gram22_run0_eq (box13233_12_gram22_run32_eq)

def box13233_12_gram22 : Tree 12 := .close 41 0x409890a6a0948094804390629231403132a0934021304310321021a990a6a296a0969286a08693849184a0849084608481a3814380434031431086b9b6a864a8a0419041403186b943a892a6b9a4b8a4a984
private theorem box13233_12_gram22_checked : box13233_12_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box13233_12_gram22_run (by decide +kernel)

private def box13233_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram21_right.bind (run row13233Orientation.signs 32 0x4098809480a3906292619231a0314031a321a180213061204310321021a961a8a2969286a0869384a18491846184608481a380a38143a031403182a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984))).map Grid.toRows)
private def box13233_12_gram23_run0 : Option (Grid 12) := box13233_12_gram23_run0Rows.map Grid.ofRows
private theorem box13233_12_gram23_run0_eq : (box13233_12_gram21_right.bind (run row13233Orientation.signs 32 0x4098809480a3906292619231a0314031a321a180213061204310321021a961a8a2969286a0869384a18491846184608481a380a38143a031403182a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984)) = box13233_12_gram23_run0 := by decide +kernel

private def box13233_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram23_run0.bind (run row13233Orientation.signs 20 0x4098809480a3906292619231a0314031a321a180213061204310321021a961a8a2969286a0869384))).map Grid.toRows)
private def box13233_12_gram23_run32 : Option (Grid 12) := box13233_12_gram23_run32Rows.map Grid.ofRows
private theorem box13233_12_gram23_run32_eq : (box13233_12_gram23_run0.bind (run row13233Orientation.signs 20 0x4098809480a3906292619231a0314031a321a180213061204310321021a961a8a2969286a0869384)) = box13233_12_gram23_run32 := by decide +kernel

private theorem box13233_12_gram23_run : box13233_12_gram21_right.bind (run row13233Orientation.signs 52 0x4098809480a3906292619231a0314031a321a180213061204310321021a961a8a2969286a0869384a18491846184608481a380a38143a031403182a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984) = box13233_12_gram23_run32 :=
  run_from_eq row13233Orientation.signs 32 20 0x4098809480a3906292619231a0314031a321a180213061204310321021a961a8a2969286a0869384a18491846184608481a380a38143a031403182a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984 box13233_12_gram23_run0_eq (box13233_12_gram23_run32_eq)

def box13233_12_gram23 : Tree 12 := .close 52 0x4098809480a3906292619231a0314031a321a180213061204310321021a961a8a2969286a0869384a18491846184608481a380a38143a031403182a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984
private theorem box13233_12_gram23_checked : box13233_12_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box13233_12_gram23_run (by decide +kernel)

def box13233_12_gram21 : Tree 12 := .split 1 0xa387 4 8 (124162349973620) box13233_12_gram22 box13233_12_gram23
private theorem box13233_12_gram21_checked : box13233_12_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram21_run box13233_12_gram21_left_eq box13233_12_gram21_right_eq box13233_12_gram22_checked box13233_12_gram23_checked

def box13233_12_gram19 : Tree 12 := .split 0 0x0 8 10 (-41085608864131) box13233_12_gram20 box13233_12_gram21
private theorem box13233_12_gram19_checked : box13233_12_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box13233_12_gram19_run box13233_12_gram19_left_eq box13233_12_gram19_right_eq box13233_12_gram20_checked box13233_12_gram21_checked

private def box13233_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram18_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143a0314031431054ba4385a5b4b1a4a0414031431054baa9b86398b1a74385a5b4b9a49384a1834031a9b854874387b3854385b8a481a4a984b784a5847584a084))).map Grid.toRows)
private def box13233_12_gram24_run0 : Option (Grid 12) := box13233_12_gram24_run0Rows.map Grid.ofRows
private theorem box13233_12_gram24_run0_eq : (box13233_12_gram18_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143a0314031431054ba4385a5b4b1a4a0414031431054baa9b86398b1a74385a5b4b9a49384a1834031a9b854874387b3854385b8a481a4a984b784a5847584a084)) = box13233_12_gram24_run0 := by decide +kernel

private def box13233_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram24_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143))).map Grid.toRows)
private def box13233_12_gram24_run32 : Option (Grid 12) := box13233_12_gram24_run32Rows.map Grid.ofRows
private theorem box13233_12_gram24_run32_eq : (box13233_12_gram24_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143)) = box13233_12_gram24_run32 := by decide +kernel

private def box13233_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_12_gram24_run32.bind (run row13233Orientation.signs 6 0x3210219792a632a6a2859285))).map Grid.toRows)
private def box13233_12_gram24_run64 : Option (Grid 12) := box13233_12_gram24_run64Rows.map Grid.ofRows
private theorem box13233_12_gram24_run64_eq : (box13233_12_gram24_run32.bind (run row13233Orientation.signs 6 0x3210219792a632a6a2859285)) = box13233_12_gram24_run64 := by decide +kernel

private theorem box13233_12_gram24_run : box13233_12_gram18_right.bind (run row13233Orientation.signs 70 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143a0314031431054ba4385a5b4b1a4a0414031431054baa9b86398b1a74385a5b4b9a49384a1834031a9b854874387b3854385b8a481a4a984b784a5847584a084) = box13233_12_gram24_run64 :=
  run_from_eq row13233Orientation.signs 32 38 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143a0314031431054ba4385a5b4b1a4a0414031431054baa9b86398b1a74385a5b4b9a49384a1834031a9b854874387b3854385b8a481a4a984b784a5847584a084 box13233_12_gram24_run0_eq (run_from_eq row13233Orientation.signs 32 6 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143 box13233_12_gram24_run32_eq (box13233_12_gram24_run64_eq))

def box13233_12_gram24 : Tree 12 := .close 70 0x3210219792a632a6a28592857285a5b49184a3548254a9b381a3718342502130431054ba63b963b842a8a5b4b9a49384538450845043b341403132a0431054ba86b94385a285a5b495438143a0314031431054ba4385a5b4b1a4a0414031431054baa9b86398b1a74385a5b4b9a49384a1834031a9b854874387b3854385b8a481a4a984b784a5847584a084
private theorem box13233_12_gram24_checked : box13233_12_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box13233_12_gram24_run (by decide +kernel)

def box13233_12_gram18 : Tree 12 := .split 2 0x84baa387 4 8 (135569331309400) box13233_12_gram19 box13233_12_gram24
private theorem box13233_12_gram18_checked : box13233_12_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram18_run box13233_12_gram18_left_eq box13233_12_gram18_right_eq box13233_12_gram19_checked box13233_12_gram24_checked

def box13233_12_gram16 : Tree 12 := .split 0 0x0 8 10 (-55583056243804) box13233_12_gram17 box13233_12_gram18
private theorem box13233_12_gram16_checked : box13233_12_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram16_run box13233_12_gram16_left_eq box13233_12_gram16_right_eq box13233_12_gram17_checked box13233_12_gram18_checked

def box13233_12_gram14 : Tree 12 := .split 1 0x5487 8 10 (-84577951003150) box13233_12_gram15 box13233_12_gram16
private theorem box13233_12_gram14_checked : box13233_12_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_12_gram14_run box13233_12_gram14_left_eq box13233_12_gram14_right_eq box13233_12_gram15_checked box13233_12_gram16_checked

def box13233_12_gram0 : Tree 12 := .split 5 0x213032102130a9b69174 4 8 (112755368637840) box13233_12_gram1 box13233_12_gram14
private theorem box13233_12_gram0_checked : box13233_12_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_12_start = true :=
  Tree.checkToFrom_split_eq box13233_12_gram0_run box13233_12_gram0_left_eq box13233_12_gram0_right_eq box13233_12_gram1_checked box13233_12_gram14_checked

def box13233_12 : CoherenceTree 12 := .box box13233_12_gram0

theorem box13233_12_checked : box13233_12.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13233_12_gram0)
    box13233_12_start_eq box13233_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
