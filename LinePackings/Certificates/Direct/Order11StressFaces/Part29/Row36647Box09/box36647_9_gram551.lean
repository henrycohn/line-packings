module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram550_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_9_gram551_run0 : Option (Grid 11) := box36647_9_gram551_run0Rows.map Grid.ofRows
private theorem box36647_9_gram551_run0_eq : (box36647_9_gram550_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265)) = box36647_9_gram551_run0 := by decide +kernel

private def box36647_9_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram551_run0.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2))).map Grid.toRows)
private def box36647_9_gram551_run8 : Option (Grid 11) := box36647_9_gram551_run8Rows.map Grid.ofRows
private theorem box36647_9_gram551_run8_eq : (box36647_9_gram551_run0.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2)) = box36647_9_gram551_run8 := by decide +kernel

private theorem box36647_9_gram551_run : box36647_9_gram550_left.bind (run row36647Orientation.signs 12 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265) = box36647_9_gram551_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265 box36647_9_gram551_run0_eq (box36647_9_gram551_run8_eq)

private def box36647_9_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram551_run8 0 0 4 5 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram551_left : Option (Grid 11) := box36647_9_gram551_leftRows.map Grid.ofRows
private theorem box36647_9_gram551_left_eq : splitChild? row36647Orientation.signs box36647_9_gram551_run8 0 0 4 5 (123071375937892) false = box36647_9_gram551_left := by decide +kernel

private def box36647_9_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram551_run8 0 0 4 5 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram551_right : Option (Grid 11) := box36647_9_gram551_rightRows.map Grid.ofRows
private theorem box36647_9_gram551_right_eq : splitChild? row36647Orientation.signs box36647_9_gram551_run8 0 0 4 5 (123071375937892) true = box36647_9_gram551_right := by decide +kernel

private theorem box36647_9_gram552_run : box36647_9_gram551_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram551_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram551_left

private def box36647_9_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram551_left 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram552_left : Option (Grid 11) := box36647_9_gram552_leftRows.map Grid.ofRows
private theorem box36647_9_gram552_left_eq : splitChild? row36647Orientation.signs box36647_9_gram551_left 0 0 4 6 (-173368048372835) false = box36647_9_gram552_left := by decide +kernel

private def box36647_9_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram551_left 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram552_right : Option (Grid 11) := box36647_9_gram552_rightRows.map Grid.ofRows
private theorem box36647_9_gram552_right_eq : splitChild? row36647Orientation.signs box36647_9_gram551_left 0 0 4 6 (-173368048372835) true = box36647_9_gram552_right := by decide +kernel

private def box36647_9_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram552_left.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a6426561949864915482a642a6a496a46586949564))).map Grid.toRows)
private def box36647_9_gram553_run0 : Option (Grid 11) := box36647_9_gram553_run0Rows.map Grid.ofRows
private theorem box36647_9_gram553_run0_eq : (box36647_9_gram552_left.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a6426561949864915482a642a6a496a46586949564)) = box36647_9_gram553_run0 := by decide +kernel

private def box36647_9_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram553_run0.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a642656194))).map Grid.toRows)
private def box36647_9_gram553_run8 : Option (Grid 11) := box36647_9_gram553_run8Rows.map Grid.ofRows
private theorem box36647_9_gram553_run8_eq : (box36647_9_gram553_run0.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a642656194)) = box36647_9_gram553_run8 := by decide +kernel

private def box36647_9_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram553_run8.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021))).map Grid.toRows)
private def box36647_9_gram553_run16 : Option (Grid 11) := box36647_9_gram553_run16Rows.map Grid.ofRows
private theorem box36647_9_gram553_run16_eq : (box36647_9_gram553_run8.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021)) = box36647_9_gram553_run16 := by decide +kernel

private def box36647_9_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram553_run16.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a14051))).map Grid.toRows)
private def box36647_9_gram553_run24 : Option (Grid 11) := box36647_9_gram553_run24Rows.map Grid.ofRows
private theorem box36647_9_gram553_run24_eq : (box36647_9_gram553_run16.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a14051)) = box36647_9_gram553_run24 := by decide +kernel

private def box36647_9_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram553_run24.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042))).map Grid.toRows)
private def box36647_9_gram553_run32 : Option (Grid 11) := box36647_9_gram553_run32Rows.map Grid.ofRows
private theorem box36647_9_gram553_run32_eq : (box36647_9_gram553_run24.bind (run row36647Orientation.signs 8 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042)) = box36647_9_gram553_run32 := by decide +kernel

private def box36647_9_gram553_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram553_run32.bind (run row36647Orientation.signs 8 0x2074748340738743704343827082437287328230321070838742318031203210))).map Grid.toRows)
private def box36647_9_gram553_run40 : Option (Grid 11) := box36647_9_gram553_run40Rows.map Grid.ofRows
private theorem box36647_9_gram553_run40_eq : (box36647_9_gram553_run32.bind (run row36647Orientation.signs 8 0x2074748340738743704343827082437287328230321070838742318031203210)) = box36647_9_gram553_run40 := by decide +kernel

private def box36647_9_gram553_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram553_run40.bind (run row36647Orientation.signs 8 0x20747483407387437043438270824372))).map Grid.toRows)
private def box36647_9_gram553_run48 : Option (Grid 11) := box36647_9_gram553_run48Rows.map Grid.ofRows
private theorem box36647_9_gram553_run48_eq : (box36647_9_gram553_run40.bind (run row36647Orientation.signs 8 0x20747483407387437043438270824372)) = box36647_9_gram553_run48 := by decide +kernel

private theorem box36647_9_gram553_run : box36647_9_gram552_left.bind (run row36647Orientation.signs 56 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a6426561949864915482a642a6a496a46586949564) = box36647_9_gram553_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a6426561949864915482a642a6a496a46586949564 box36647_9_gram553_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a642656194 box36647_9_gram553_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021 box36647_9_gram553_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a14051 box36647_9_gram553_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042 box36647_9_gram553_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x2074748340738743704343827082437287328230321070838742318031203210 box36647_9_gram553_run40_eq (box36647_9_gram553_run48_eq))))))

def box36647_9_gram553 : Tree 11 := .close 56 0x207474834073874370434382708243728732823032107083874231803120321082a981a980a98073a062984287427042312082a97492984290a160a140a1405182a992a6a06260525042a96190515021a1652165a9646154425121a6426561949864915482a642a6a496a46586949564
private theorem box36647_9_gram553_checked : box36647_9_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram552_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram553_run (by decide +kernel)

private def box36647_9_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram552_right.bind (run row36647Orientation.signs 4 0x6541619491549564))).map Grid.toRows)
private def box36647_9_gram554_run0 : Option (Grid 11) := box36647_9_gram554_run0Rows.map Grid.ofRows
private theorem box36647_9_gram554_run0_eq : (box36647_9_gram552_right.bind (run row36647Orientation.signs 4 0x6541619491549564)) = box36647_9_gram554_run0 := by decide +kernel

private theorem box36647_9_gram554_run : box36647_9_gram552_right.bind (run row36647Orientation.signs 4 0x6541619491549564) = box36647_9_gram554_run0 :=
  box36647_9_gram554_run0_eq

def box36647_9_gram554 : Tree 11 := .close 4 0x6541619491549564
private theorem box36647_9_gram554_checked : box36647_9_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram552_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram554_run (by decide +kernel)

def box36647_9_gram552 : Tree 11 := .split 0 0x0 4 6 (-173368048372835) box36647_9_gram553 box36647_9_gram554
private theorem box36647_9_gram552_checked : box36647_9_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram551_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram552_run box36647_9_gram552_left_eq box36647_9_gram552_right_eq box36647_9_gram553_checked box36647_9_gram554_checked

private def box36647_9_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram551_right.bind (run row36647Orientation.signs 3 0x6194915465a2))).map Grid.toRows)
private def box36647_9_gram555_run0 : Option (Grid 11) := box36647_9_gram555_run0Rows.map Grid.ofRows
private theorem box36647_9_gram555_run0_eq : (box36647_9_gram551_right.bind (run row36647Orientation.signs 3 0x6194915465a2)) = box36647_9_gram555_run0 := by decide +kernel

private theorem box36647_9_gram555_run : box36647_9_gram551_right.bind (run row36647Orientation.signs 3 0x6194915465a2) = box36647_9_gram555_run0 :=
  box36647_9_gram555_run0_eq

private def box36647_9_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram555_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram555_left : Option (Grid 11) := box36647_9_gram555_leftRows.map Grid.ofRows
private theorem box36647_9_gram555_left_eq : splitChild? row36647Orientation.signs box36647_9_gram555_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram555_left := by decide +kernel

private def box36647_9_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram555_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram555_right : Option (Grid 11) := box36647_9_gram555_rightRows.map Grid.ofRows
private theorem box36647_9_gram555_right_eq : splitChild? row36647Orientation.signs box36647_9_gram555_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram555_right := by decide +kernel

private def box36647_9_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram555_left.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a986a491a4a964986442a6a496a4658694))).map Grid.toRows)
private def box36647_9_gram556_run0 : Option (Grid 11) := box36647_9_gram556_run0Rows.map Grid.ofRows
private theorem box36647_9_gram556_run0_eq : (box36647_9_gram555_left.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a986a491a4a964986442a6a496a4658694)) = box36647_9_gram556_run0 := by decide +kernel

private def box36647_9_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram556_run0.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a9))).map Grid.toRows)
private def box36647_9_gram556_run8 : Option (Grid 11) := box36647_9_gram556_run8Rows.map Grid.ofRows
private theorem box36647_9_gram556_run8_eq : (box36647_9_gram556_run0.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a9)) = box36647_9_gram556_run8 := by decide +kernel

private def box36647_9_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram556_run8.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a165))).map Grid.toRows)
private def box36647_9_gram556_run16 : Option (Grid 11) := box36647_9_gram556_run16Rows.map Grid.ofRows
private theorem box36647_9_gram556_run16_eq : (box36647_9_gram556_run8.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a165)) = box36647_9_gram556_run16 := by decide +kernel

private def box36647_9_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram556_run16.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a9))).map Grid.toRows)
private def box36647_9_gram556_run24 : Option (Grid 11) := box36647_9_gram556_run24Rows.map Grid.ofRows
private theorem box36647_9_gram556_run24_eq : (box36647_9_gram556_run16.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a9)) = box36647_9_gram556_run24 := by decide +kernel

private def box36647_9_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram556_run24.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a9))).map Grid.toRows)
private def box36647_9_gram556_run32 : Option (Grid 11) := box36647_9_gram556_run32Rows.map Grid.ofRows
private theorem box36647_9_gram556_run32_eq : (box36647_9_gram556_run24.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a9)) = box36647_9_gram556_run32 := by decide +kernel

private def box36647_9_gram556_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram556_run32.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a0848073))).map Grid.toRows)
private def box36647_9_gram556_run40 : Option (Grid 11) := box36647_9_gram556_run40Rows.map Grid.ofRows
private theorem box36647_9_gram556_run40_eq : (box36647_9_gram556_run32.bind (run row36647Orientation.signs 8 0x80738042704240a1a48082a9a098a0848073)) = box36647_9_gram556_run40 := by decide +kernel

private def box36647_9_gram556_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram556_run40.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_9_gram556_run48 : Option (Grid 11) := box36647_9_gram556_run48Rows.map Grid.ofRows
private theorem box36647_9_gram556_run48_eq : (box36647_9_gram556_run40.bind (run row36647Orientation.signs 1 0x8073)) = box36647_9_gram556_run48 := by decide +kernel

private theorem box36647_9_gram556_run : box36647_9_gram555_left.bind (run row36647Orientation.signs 49 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a986a491a4a964986442a6a496a4658694) = box36647_9_gram556_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a986a491a4a964986442a6a496a4658694 box36647_9_gram556_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a9 box36647_9_gram556_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a165 box36647_9_gram556_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a9 box36647_9_gram556_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a9 box36647_9_gram556_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x80738042704240a1a48082a9a098a0848073 box36647_9_gram556_run40_eq (box36647_9_gram556_run48_eq))))))

def box36647_9_gram556 : Tree 11 := .close 49 0x80738042704240a1a48082a9a098a084807398428742704282a974927482984282a98792984282a99842a04240a1405182a992a692a4a0626052a96142515021a16521656154618481a921a66184986481a986a491a4a964986442a6a496a4658694
private theorem box36647_9_gram556_checked : box36647_9_gram556.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram555_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram556_run (by decide +kernel)

private def box36647_9_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram555_right.bind (run row36647Orientation.signs 4 0x6541615461949164))).map Grid.toRows)
private def box36647_9_gram557_run0 : Option (Grid 11) := box36647_9_gram557_run0Rows.map Grid.ofRows
private theorem box36647_9_gram557_run0_eq : (box36647_9_gram555_right.bind (run row36647Orientation.signs 4 0x6541615461949164)) = box36647_9_gram557_run0 := by decide +kernel

private theorem box36647_9_gram557_run : box36647_9_gram555_right.bind (run row36647Orientation.signs 4 0x6541615461949164) = box36647_9_gram557_run0 :=
  box36647_9_gram557_run0_eq

def box36647_9_gram557 : Tree 11 := .close 4 0x6541615461949164
private theorem box36647_9_gram557_checked : box36647_9_gram557.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram555_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram557_run (by decide +kernel)

def box36647_9_gram555 : Tree 11 := .split 3 0x6194915465a2 4 6 (-173368048372835) box36647_9_gram556 box36647_9_gram557
private theorem box36647_9_gram555_checked : box36647_9_gram555.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram551_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram555_run box36647_9_gram555_left_eq box36647_9_gram555_right_eq box36647_9_gram556_checked box36647_9_gram557_checked

def box36647_9_gram551 : Tree 11 := .split 12 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265 4 5 (123071375937892) box36647_9_gram552 box36647_9_gram555
theorem box36647_9_gram551_checked : box36647_9_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram550_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram551_run box36647_9_gram551_left_eq box36647_9_gram551_right_eq box36647_9_gram552_checked box36647_9_gram555_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
