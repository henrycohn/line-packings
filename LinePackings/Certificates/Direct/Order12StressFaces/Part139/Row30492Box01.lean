module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30492 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30492_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30492Pattern row30492Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30492_1_start : Option (Grid 12) := box30492_1_startRows.map Grid.ofRows
private theorem box30492_1_start_eq : (some (angleStart row30492Pattern row30492Cuts (204526754952379, 204896190859312))) = box30492_1_start := by decide +kernel

private def box30492_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_start.bind (run row30492Orientation.signs 6 0x7130b5a8b184a85454813160))).map Grid.toRows)
private def box30492_1_gram0_run0 : Option (Grid 12) := box30492_1_gram0_run0Rows.map Grid.ofRows
private theorem box30492_1_gram0_run0_eq : (box30492_1_start.bind (run row30492Orientation.signs 6 0x7130b5a8b184a85454813160)) = box30492_1_gram0_run0 := by decide +kernel

private theorem box30492_1_gram0_run : box30492_1_start.bind (run row30492Orientation.signs 6 0x7130b5a8b184a85454813160) = box30492_1_gram0_run0 :=
  box30492_1_gram0_run0_eq

private def box30492_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_1_gram0_run0 0 0 6 8 (-123574500143394) false).map Grid.toRows)
private def box30492_1_gram0_left : Option (Grid 12) := box30492_1_gram0_leftRows.map Grid.ofRows
private theorem box30492_1_gram0_left_eq : splitChild? row30492Orientation.signs box30492_1_gram0_run0 0 0 6 8 (-123574500143394) false = box30492_1_gram0_left := by decide +kernel

private def box30492_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_1_gram0_run0 0 0 6 8 (-123574500143394) true).map Grid.toRows)
private def box30492_1_gram0_right : Option (Grid 12) := box30492_1_gram0_rightRows.map Grid.ofRows
private theorem box30492_1_gram0_right_eq : splitChild? row30492Orientation.signs box30492_1_gram0_run0 0 0 6 8 (-123574500143394) true = box30492_1_gram0_right := by decide +kernel

private def box30492_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram0_left.bind (run row30492Orientation.signs 3 0xb072b297a154))).map Grid.toRows)
private def box30492_1_gram1_run0 : Option (Grid 12) := box30492_1_gram1_run0Rows.map Grid.ofRows
private theorem box30492_1_gram1_run0_eq : (box30492_1_gram0_left.bind (run row30492Orientation.signs 3 0xb072b297a154)) = box30492_1_gram1_run0 := by decide +kernel

private theorem box30492_1_gram1_run : box30492_1_gram0_left.bind (run row30492Orientation.signs 3 0xb072b297a154) = box30492_1_gram1_run0 :=
  box30492_1_gram1_run0_eq

private def box30492_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_1_gram1_run0 0 0 6 8 (-164235345501353) false).map Grid.toRows)
private def box30492_1_gram1_left : Option (Grid 12) := box30492_1_gram1_leftRows.map Grid.ofRows
private theorem box30492_1_gram1_left_eq : splitChild? row30492Orientation.signs box30492_1_gram1_run0 0 0 6 8 (-164235345501353) false = box30492_1_gram1_left := by decide +kernel

private def box30492_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_1_gram1_run0 0 0 6 8 (-164235345501353) true).map Grid.toRows)
private def box30492_1_gram1_right : Option (Grid 12) := box30492_1_gram1_rightRows.map Grid.ofRows
private theorem box30492_1_gram1_right_eq : splitChild? row30492Orientation.signs box30492_1_gram1_run0 0 0 6 8 (-164235345501353) true = box30492_1_gram1_right := by decide +kernel

private def box30492_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram1_left.bind (run row30492Orientation.signs 24 0x6532539832b7b386b685b285826586b295b2b582b372b56295b8b5a83298b29792b69586b685b285a8658265b562b680))).map Grid.toRows)
private def box30492_1_gram2_run0 : Option (Grid 12) := box30492_1_gram2_run0Rows.map Grid.ofRows
private theorem box30492_1_gram2_run0_eq : (box30492_1_gram1_left.bind (run row30492Orientation.signs 24 0x6532539832b7b386b685b285826586b295b2b582b372b56295b8b5a83298b29792b69586b685b285a8658265b562b680)) = box30492_1_gram2_run0 := by decide +kernel

private theorem box30492_1_gram2_run : box30492_1_gram1_left.bind (run row30492Orientation.signs 24 0x6532539832b7b386b685b285826586b295b2b582b372b56295b8b5a83298b29792b69586b685b285a8658265b562b680) = box30492_1_gram2_run0 :=
  box30492_1_gram2_run0_eq

def box30492_1_gram2 : Tree 12 := .close 24 0x6532539832b7b386b685b285826586b295b2b582b372b56295b8b5a83298b29792b69586b685b285a8658265b562b680
private theorem box30492_1_gram2_checked : box30492_1_gram2.checkToFrom row30492Orientation.signs (fun _ => false) box30492_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30492_1_gram2_run (by decide +kernel)

private def box30492_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram1_right.bind (run row30492Orientation.signs 32 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8a9b7a375a1545063a753765371536153b982b082b562a3613160a3b854a8b3985398b297a386b1636153b982b6829582a86231606398539832989586a2868265))).map Grid.toRows)
private def box30492_1_gram3_run0 : Option (Grid 12) := box30492_1_gram3_run0Rows.map Grid.ofRows
private theorem box30492_1_gram3_run0_eq : (box30492_1_gram1_right.bind (run row30492Orientation.signs 32 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8a9b7a375a1545063a753765371536153b982b082b562a3613160a3b854a8b3985398b297a386b1636153b982b6829582a86231606398539832989586a2868265)) = box30492_1_gram3_run0 := by decide +kernel

private def box30492_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram3_run0.bind (run row30492Orientation.signs 32 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8))).map Grid.toRows)
private def box30492_1_gram3_run32 : Option (Grid 12) := box30492_1_gram3_run32Rows.map Grid.ofRows
private theorem box30492_1_gram3_run32_eq : (box30492_1_gram3_run0.bind (run row30492Orientation.signs 32 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8)) = box30492_1_gram3_run32 := by decide +kernel

private def box30492_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram3_run32.bind (run row30492Orientation.signs 7 0x632121303120321021b9b29731a6))).map Grid.toRows)
private def box30492_1_gram3_run64 : Option (Grid 12) := box30492_1_gram3_run64Rows.map Grid.ofRows
private theorem box30492_1_gram3_run64_eq : (box30492_1_gram3_run32.bind (run row30492Orientation.signs 7 0x632121303120321021b9b29731a6)) = box30492_1_gram3_run64 := by decide +kernel

private theorem box30492_1_gram3_run : box30492_1_gram1_right.bind (run row30492Orientation.signs 71 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8a9b7a375a1545063a753765371536153b982b082b562a3613160a3b854a8b3985398b297a386b1636153b982b6829582a86231606398539832989586a2868265) = box30492_1_gram3_run64 :=
  run_from_eq row30492Orientation.signs 32 39 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8a9b7a375a1545063a753765371536153b982b082b562a3613160a3b854a8b3985398b297a386b1636153b982b6829582a86231606398539832989586a2868265 box30492_1_gram3_run0_eq (run_from_eq row30492Orientation.signs 32 7 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8 box30492_1_gram3_run32_eq (box30492_1_gram3_run64_eq))

def box30492_1_gram3 : Tree 12 := .close 71 0x632121303120321021b9b29731a66185a375216591a4a1548193a563a163a753756254a16391a961a361a93197317631316071b9a37591a4a563a163a7537153615375626052a3617631316050b8a9b7a375a1545063a753765371536153b982b082b562a3613160a3b854a8b3985398b297a386b1636153b982b6829582a86231606398539832989586a2868265
private theorem box30492_1_gram3_checked : box30492_1_gram3.checkToFrom row30492Orientation.signs (fun _ => false) box30492_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30492_1_gram3_run (by decide +kernel)

def box30492_1_gram1 : Tree 12 := .split 3 0xb072b297a154 6 8 (-164235345501353) box30492_1_gram2 box30492_1_gram3
private theorem box30492_1_gram1_checked : box30492_1_gram1.checkToFrom row30492Orientation.signs (fun _ => false) box30492_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30492_1_gram1_run box30492_1_gram1_left_eq box30492_1_gram1_right_eq box30492_1_gram2_checked box30492_1_gram3_checked

private def box30492_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram0_right.bind (run row30492Orientation.signs 14 0x42868265869142808163869140866485b18581638691425164808160))).map Grid.toRows)
private def box30492_1_gram4_run0 : Option (Grid 12) := box30492_1_gram4_run0Rows.map Grid.ofRows
private theorem box30492_1_gram4_run0_eq : (box30492_1_gram0_right.bind (run row30492Orientation.signs 14 0x42868265869142808163869140866485b18581638691425164808160)) = box30492_1_gram4_run0 := by decide +kernel

private theorem box30492_1_gram4_run : box30492_1_gram0_right.bind (run row30492Orientation.signs 14 0x42868265869142808163869140866485b18581638691425164808160) = box30492_1_gram4_run0 :=
  box30492_1_gram4_run0_eq

private def box30492_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_1_gram4_run0 0 0 6 8 (-85549777777630) false).map Grid.toRows)
private def box30492_1_gram4_left : Option (Grid 12) := box30492_1_gram4_leftRows.map Grid.ofRows
private theorem box30492_1_gram4_left_eq : splitChild? row30492Orientation.signs box30492_1_gram4_run0 0 0 6 8 (-85549777777630) false = box30492_1_gram4_left := by decide +kernel

private def box30492_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_1_gram4_run0 0 0 6 8 (-85549777777630) true).map Grid.toRows)
private def box30492_1_gram4_right : Option (Grid 12) := box30492_1_gram4_rightRows.map Grid.ofRows
private theorem box30492_1_gram4_right_eq : splitChild? row30492Orientation.signs box30492_1_gram4_run0 0 0 6 8 (-85549777777630) true = box30492_1_gram4_right := by decide +kernel

private def box30492_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram4_left.bind (run row30492Orientation.signs 32 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398b297b1975496a3869185a184a964a954a154816380635063715361538492b982b48264825482608240824280316063985398b297958642868265806360824082))).map Grid.toRows)
private def box30492_1_gram5_run0 : Option (Grid 12) := box30492_1_gram5_run0Rows.map Grid.ofRows
private theorem box30492_1_gram5_run0_eq : (box30492_1_gram4_left.bind (run row30492Orientation.signs 32 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398b297b1975496a3869185a184a964a954a154816380635063715361538492b982b48264825482608240824280316063985398b297958642868265806360824082)) = box30492_1_gram5_run0 := by decide +kernel

private def box30492_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram5_run0.bind (run row30492Orientation.signs 32 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398))).map Grid.toRows)
private def box30492_1_gram5_run32 : Option (Grid 12) := box30492_1_gram5_run32Rows.map Grid.ofRows
private theorem box30492_1_gram5_run32_eq : (box30492_1_gram5_run0.bind (run row30492Orientation.signs 32 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398)) = box30492_1_gram5_run32 := by decide +kernel

private def box30492_1_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram5_run32.bind (run row30492Orientation.signs 9 0xa57375627642a3617631a5314280316084ba))).map Grid.toRows)
private def box30492_1_gram5_run64 : Option (Grid 12) := box30492_1_gram5_run64Rows.map Grid.ofRows
private theorem box30492_1_gram5_run64_eq : (box30492_1_gram5_run32.bind (run row30492Orientation.signs 9 0xa57375627642a3617631a5314280316084ba)) = box30492_1_gram5_run64 := by decide +kernel

private theorem box30492_1_gram5_run : box30492_1_gram4_left.bind (run row30492Orientation.signs 73 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398b297b1975496a3869185a184a964a954a154816380635063715361538492b982b48264825482608240824280316063985398b297958642868265806360824082) = box30492_1_gram5_run64 :=
  run_from_eq row30492Orientation.signs 32 41 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398b297b1975496a3869185a184a964a954a154816380635063715361538492b982b48264825482608240824280316063985398b297958642868265806360824082 box30492_1_gram5_run0_eq (run_from_eq row30492Orientation.signs 32 9 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398 box30492_1_gram5_run32_eq (box30492_1_gram5_run64_eq))

def box30492_1_gram5 : Tree 12 := .close 73 0xa57375627642a3617631a5314280316084ba74ba64ba71b9b4a86185a375a854a754a15481548063a753715361537492b682b48275626052a391a961845150419731763142808160316074b971b9a3b8b398b297b1975496a3869185a184a964a954a154816380635063715361538492b982b48264825482608240824280316063985398b297958642868265806360824082
private theorem box30492_1_gram5_checked : box30492_1_gram5.checkToFrom row30492Orientation.signs (fun _ => false) box30492_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30492_1_gram5_run (by decide +kernel)

private def box30492_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_1_gram4_right.bind (run row30492Orientation.signs 7 0x8420428664858265865480636482))).map Grid.toRows)
private def box30492_1_gram6_run0 : Option (Grid 12) := box30492_1_gram6_run0Rows.map Grid.ofRows
private theorem box30492_1_gram6_run0_eq : (box30492_1_gram4_right.bind (run row30492Orientation.signs 7 0x8420428664858265865480636482)) = box30492_1_gram6_run0 := by decide +kernel

private theorem box30492_1_gram6_run : box30492_1_gram4_right.bind (run row30492Orientation.signs 7 0x8420428664858265865480636482) = box30492_1_gram6_run0 :=
  box30492_1_gram6_run0_eq

def box30492_1_gram6 : Tree 12 := .close 7 0x8420428664858265865480636482
private theorem box30492_1_gram6_checked : box30492_1_gram6.checkToFrom row30492Orientation.signs (fun _ => false) box30492_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30492_1_gram6_run (by decide +kernel)

def box30492_1_gram4 : Tree 12 := .split 14 0x42868265869142808163869140866485b18581638691425164808160 6 8 (-85549777777630) box30492_1_gram5 box30492_1_gram6
private theorem box30492_1_gram4_checked : box30492_1_gram4.checkToFrom row30492Orientation.signs (fun _ => false) box30492_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30492_1_gram4_run box30492_1_gram4_left_eq box30492_1_gram4_right_eq box30492_1_gram5_checked box30492_1_gram6_checked

def box30492_1_gram0 : Tree 12 := .split 6 0x7130b5a8b184a85454813160 6 8 (-123574500143394) box30492_1_gram1 box30492_1_gram4
private theorem box30492_1_gram0_checked : box30492_1_gram0.checkToFrom row30492Orientation.signs (fun _ => false) box30492_1_start = true :=
  Tree.checkToFrom_split_eq box30492_1_gram0_run box30492_1_gram0_left_eq box30492_1_gram0_right_eq box30492_1_gram1_checked box30492_1_gram4_checked

def box30492_1 : CoherenceTree 12 := .box box30492_1_gram0

theorem box30492_1_checked : box30492_1.withAngles row30492Pattern row30492Orientation.signs row30492Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30492Pattern) (s := row30492Orientation.signs) (cuts := row30492Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30492_1_gram0)
    box30492_1_start_eq box30492_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
