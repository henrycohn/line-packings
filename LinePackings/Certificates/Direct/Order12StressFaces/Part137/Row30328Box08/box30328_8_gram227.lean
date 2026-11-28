module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram81_right.bind (run row30328Orientation.signs 6 0xba75605275a665b765a771b5))).map Grid.toRows)
private def box30328_8_gram227_run0 : Option (Grid 12) := box30328_8_gram227_run0Rows.map Grid.ofRows
private theorem box30328_8_gram227_run0_eq : (box30328_8_gram81_right.bind (run row30328Orientation.signs 6 0xba75605275a665b765a771b5)) = box30328_8_gram227_run0 := by decide +kernel

private theorem box30328_8_gram227_run : box30328_8_gram81_right.bind (run row30328Orientation.signs 6 0xba75605275a665b765a771b5) = box30328_8_gram227_run0 :=
  box30328_8_gram227_run0_eq

private def box30328_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram227_run0 0 0 0 5 (158563993521760) false).map Grid.toRows)
private def box30328_8_gram227_left : Option (Grid 12) := box30328_8_gram227_leftRows.map Grid.ofRows
private theorem box30328_8_gram227_left_eq : splitChild? row30328Orientation.signs box30328_8_gram227_run0 0 0 0 5 (158563993521760) false = box30328_8_gram227_left := by decide +kernel

private def box30328_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram227_run0 0 0 0 5 (158563993521760) true).map Grid.toRows)
private def box30328_8_gram227_right : Option (Grid 12) := box30328_8_gram227_rightRows.map Grid.ofRows
private theorem box30328_8_gram227_right_eq : splitChild? row30328Orientation.signs box30328_8_gram227_run0 0 0 0 5 (158563993521760) true = box30328_8_gram227_right := by decide +kernel

private def box30328_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram227_left.bind (run row30328Orientation.signs 23 0x65b065707560b0a770a6a6b5b0a5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150))).map Grid.toRows)
private def box30328_8_gram228_run0 : Option (Grid 12) := box30328_8_gram228_run0Rows.map Grid.ofRows
private theorem box30328_8_gram228_run0_eq : (box30328_8_gram227_left.bind (run row30328Orientation.signs 23 0x65b065707560b0a770a6a6b5b0a5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150)) = box30328_8_gram228_run0 := by decide +kernel

private theorem box30328_8_gram228_run : box30328_8_gram227_left.bind (run row30328Orientation.signs 23 0x65b065707560b0a770a6a6b5b0a5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150) = box30328_8_gram228_run0 :=
  box30328_8_gram228_run0_eq

def box30328_8_gram228 : Tree 12 := .close 23 0x65b065707560b0a770a6a6b5b0a5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150
private theorem box30328_8_gram228_checked : box30328_8_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram227_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram228_run (by decide +kernel)

private def box30328_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram227_right.bind (run row30328Orientation.signs 4 0x6120a05260522150))).map Grid.toRows)
private def box30328_8_gram229_run0 : Option (Grid 12) := box30328_8_gram229_run0Rows.map Grid.ofRows
private theorem box30328_8_gram229_run0_eq : (box30328_8_gram227_right.bind (run row30328Orientation.signs 4 0x6120a05260522150)) = box30328_8_gram229_run0 := by decide +kernel

private theorem box30328_8_gram229_run : box30328_8_gram227_right.bind (run row30328Orientation.signs 4 0x6120a05260522150) = box30328_8_gram229_run0 :=
  box30328_8_gram229_run0_eq

private def box30328_8_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram229_run0 0 0 0 7 (64791291125860) false).map Grid.toRows)
private def box30328_8_gram229_left : Option (Grid 12) := box30328_8_gram229_leftRows.map Grid.ofRows
private theorem box30328_8_gram229_left_eq : splitChild? row30328Orientation.signs box30328_8_gram229_run0 0 0 0 7 (64791291125860) false = box30328_8_gram229_left := by decide +kernel

private def box30328_8_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram229_run0 0 0 0 7 (64791291125860) true).map Grid.toRows)
private def box30328_8_gram229_right : Option (Grid 12) := box30328_8_gram229_rightRows.map Grid.ofRows
private theorem box30328_8_gram229_right_eq : splitChild? row30328Orientation.signs box30328_8_gram229_run0 0 0 0 7 (64791291125860) true = box30328_8_gram229_right := by decide +kernel

private def box30328_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram229_left.bind (run row30328Orientation.signs 20 0x60516570617075607650652071a5a1655062605265706170506260526570652075a6605265707130))).map Grid.toRows)
private def box30328_8_gram230_run0 : Option (Grid 12) := box30328_8_gram230_run0Rows.map Grid.ofRows
private theorem box30328_8_gram230_run0_eq : (box30328_8_gram229_left.bind (run row30328Orientation.signs 20 0x60516570617075607650652071a5a1655062605265706170506260526570652075a6605265707130)) = box30328_8_gram230_run0 := by decide +kernel

private theorem box30328_8_gram230_run : box30328_8_gram229_left.bind (run row30328Orientation.signs 20 0x60516570617075607650652071a5a1655062605265706170506260526570652075a6605265707130) = box30328_8_gram230_run0 :=
  box30328_8_gram230_run0_eq

def box30328_8_gram230 : Tree 12 := .close 20 0x60516570617075607650652071a5a1655062605265706170506260526570652075a6605265707130
private theorem box30328_8_gram230_checked : box30328_8_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram230_run (by decide +kernel)

private def box30328_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram229_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_8_gram231_run0 : Option (Grid 12) := box30328_8_gram231_run0Rows.map Grid.ofRows
private theorem box30328_8_gram231_run0_eq : (box30328_8_gram229_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_8_gram231_run0 := by decide +kernel

private theorem box30328_8_gram231_run : box30328_8_gram229_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_8_gram231_run0 :=
  box30328_8_gram231_run0_eq

private def box30328_8_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram231_run0 0 0 5 7 (-74524371900864) false).map Grid.toRows)
private def box30328_8_gram231_left : Option (Grid 12) := box30328_8_gram231_leftRows.map Grid.ofRows
private theorem box30328_8_gram231_left_eq : splitChild? row30328Orientation.signs box30328_8_gram231_run0 0 0 5 7 (-74524371900864) false = box30328_8_gram231_left := by decide +kernel

private def box30328_8_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram231_run0 0 0 5 7 (-74524371900864) true).map Grid.toRows)
private def box30328_8_gram231_right : Option (Grid 12) := box30328_8_gram231_rightRows.map Grid.ofRows
private theorem box30328_8_gram231_right_eq : splitChild? row30328Orientation.signs box30328_8_gram231_run0 0 0 5 7 (-74524371900864) true = box30328_8_gram231_right := by decide +kernel

private def box30328_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram231_left.bind (run row30328Orientation.signs 10 0xb2a672a672b5a6b765b7b3a7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_8_gram232_run0 : Option (Grid 12) := box30328_8_gram232_run0Rows.map Grid.ofRows
private theorem box30328_8_gram232_run0_eq : (box30328_8_gram231_left.bind (run row30328Orientation.signs 10 0xb2a672a672b5a6b765b7b3a7b2a687b5a6b5ba75)) = box30328_8_gram232_run0 := by decide +kernel

private theorem box30328_8_gram232_run : box30328_8_gram231_left.bind (run row30328Orientation.signs 10 0xb2a672a672b5a6b765b7b3a7b2a687b5a6b5ba75) = box30328_8_gram232_run0 :=
  box30328_8_gram232_run0_eq

private def box30328_8_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram232_run0 0 0 0 5 (182007169120735) false).map Grid.toRows)
private def box30328_8_gram232_left : Option (Grid 12) := box30328_8_gram232_leftRows.map Grid.ofRows
private theorem box30328_8_gram232_left_eq : splitChild? row30328Orientation.signs box30328_8_gram232_run0 0 0 0 5 (182007169120735) false = box30328_8_gram232_left := by decide +kernel

private def box30328_8_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram232_run0 0 0 0 5 (182007169120735) true).map Grid.toRows)
private def box30328_8_gram232_right : Option (Grid 12) := box30328_8_gram232_rightRows.map Grid.ofRows
private theorem box30328_8_gram232_right_eq : splitChild? row30328Orientation.signs box30328_8_gram232_run0 0 0 0 5 (182007169120735) true = box30328_8_gram232_right := by decide +kernel

private def box30328_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram232_left.bind (run row30328Orientation.signs 3 0x612060522150))).map Grid.toRows)
private def box30328_8_gram233_run0 : Option (Grid 12) := box30328_8_gram233_run0Rows.map Grid.ofRows
private theorem box30328_8_gram233_run0_eq : (box30328_8_gram232_left.bind (run row30328Orientation.signs 3 0x612060522150)) = box30328_8_gram233_run0 := by decide +kernel

private theorem box30328_8_gram233_run : box30328_8_gram232_left.bind (run row30328Orientation.signs 3 0x612060522150) = box30328_8_gram233_run0 :=
  box30328_8_gram233_run0_eq

private def box30328_8_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram233_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram233_left : Option (Grid 12) := box30328_8_gram233_leftRows.map Grid.ofRows
private theorem box30328_8_gram233_left_eq : splitChild? row30328Orientation.signs box30328_8_gram233_run0 0 0 0 7 (88234466724835) false = box30328_8_gram233_left := by decide +kernel

private def box30328_8_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram233_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram233_right : Option (Grid 12) := box30328_8_gram233_rightRows.map Grid.ofRows
private theorem box30328_8_gram233_right_eq : splitChild? row30328Orientation.signs box30328_8_gram233_run0 0 0 0 7 (88234466724835) true = box30328_8_gram233_right := by decide +kernel

private def box30328_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram233_left.bind (run row30328Orientation.signs 10 0x5170756071506520712071a57265a16560526570))).map Grid.toRows)
private def box30328_8_gram234_run0 : Option (Grid 12) := box30328_8_gram234_run0Rows.map Grid.ofRows
private theorem box30328_8_gram234_run0_eq : (box30328_8_gram233_left.bind (run row30328Orientation.signs 10 0x5170756071506520712071a57265a16560526570)) = box30328_8_gram234_run0 := by decide +kernel

private theorem box30328_8_gram234_run : box30328_8_gram233_left.bind (run row30328Orientation.signs 10 0x5170756071506520712071a57265a16560526570) = box30328_8_gram234_run0 :=
  box30328_8_gram234_run0_eq

def box30328_8_gram234 : Tree 12 := .close 10 0x5170756071506520712071a57265a16560526570
private theorem box30328_8_gram234_checked : box30328_8_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram234_run (by decide +kernel)

private def box30328_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram233_right.bind (run row30328Orientation.signs 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073))).map Grid.toRows)
private def box30328_8_gram235_run0 : Option (Grid 12) := box30328_8_gram235_run0Rows.map Grid.ofRows
private theorem box30328_8_gram235_run0_eq : (box30328_8_gram233_right.bind (run row30328Orientation.signs 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073)) = box30328_8_gram235_run0 := by decide +kernel

private theorem box30328_8_gram235_run : box30328_8_gram233_right.bind (run row30328Orientation.signs 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073) = box30328_8_gram235_run0 :=
  box30328_8_gram235_run0_eq

def box30328_8_gram235 : Tree 12 := .close 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073
private theorem box30328_8_gram235_checked : box30328_8_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram235_run (by decide +kernel)

def box30328_8_gram233 : Tree 12 := .split 3 0x612060522150 0 7 (88234466724835) box30328_8_gram234 box30328_8_gram235
private theorem box30328_8_gram233_checked : box30328_8_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram233_run box30328_8_gram233_left_eq box30328_8_gram233_right_eq box30328_8_gram234_checked box30328_8_gram235_checked

private def box30328_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram232_right.bind (run row30328Orientation.signs 11 0x8765605265206052652071a5a152a052605221506520))).map Grid.toRows)
private def box30328_8_gram236_run0 : Option (Grid 12) := box30328_8_gram236_run0Rows.map Grid.ofRows
private theorem box30328_8_gram236_run0_eq : (box30328_8_gram232_right.bind (run row30328Orientation.signs 11 0x8765605265206052652071a5a152a052605221506520)) = box30328_8_gram236_run0 := by decide +kernel

private theorem box30328_8_gram236_run : box30328_8_gram232_right.bind (run row30328Orientation.signs 11 0x8765605265206052652071a5a152a052605221506520) = box30328_8_gram236_run0 :=
  box30328_8_gram236_run0_eq

private def box30328_8_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram236_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram236_left : Option (Grid 12) := box30328_8_gram236_leftRows.map Grid.ofRows
private theorem box30328_8_gram236_left_eq : splitChild? row30328Orientation.signs box30328_8_gram236_run0 0 0 0 7 (88234466724835) false = box30328_8_gram236_left := by decide +kernel

private def box30328_8_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram236_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram236_right : Option (Grid 12) := box30328_8_gram236_rightRows.map Grid.ofRows
private theorem box30328_8_gram236_right_eq : splitChild? row30328Orientation.signs box30328_8_gram236_run0 0 0 0 7 (88234466724835) true = box30328_8_gram236_right := by decide +kernel

private def box30328_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram236_left.bind (run row30328Orientation.signs 7 0x7130312032706170605272a06520))).map Grid.toRows)
private def box30328_8_gram237_run0 : Option (Grid 12) := box30328_8_gram237_run0Rows.map Grid.ofRows
private theorem box30328_8_gram237_run0_eq : (box30328_8_gram236_left.bind (run row30328Orientation.signs 7 0x7130312032706170605272a06520)) = box30328_8_gram237_run0 := by decide +kernel

private theorem box30328_8_gram237_run : box30328_8_gram236_left.bind (run row30328Orientation.signs 7 0x7130312032706170605272a06520) = box30328_8_gram237_run0 :=
  box30328_8_gram237_run0_eq

private def box30328_8_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram237_run0 0 0 5 7 (-95074174195180) false).map Grid.toRows)
private def box30328_8_gram237_left : Option (Grid 12) := box30328_8_gram237_leftRows.map Grid.ofRows
private theorem box30328_8_gram237_left_eq : splitChild? row30328Orientation.signs box30328_8_gram237_run0 0 0 5 7 (-95074174195180) false = box30328_8_gram237_left := by decide +kernel

private def box30328_8_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram237_run0 0 0 5 7 (-95074174195180) true).map Grid.toRows)
private def box30328_8_gram237_right : Option (Grid 12) := box30328_8_gram237_rightRows.map Grid.ofRows
private theorem box30328_8_gram237_right_eq : splitChild? row30328Orientation.signs box30328_8_gram237_run0 0 0 5 7 (-95074174195180) true = box30328_8_gram237_right := by decide +kernel

private def box30328_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram237_left.bind (run row30328Orientation.signs 10 0x876560526520a2b572b5b2a66052a6b765b7ba75))).map Grid.toRows)
private def box30328_8_gram238_run0 : Option (Grid 12) := box30328_8_gram238_run0Rows.map Grid.ofRows
private theorem box30328_8_gram238_run0_eq : (box30328_8_gram237_left.bind (run row30328Orientation.signs 10 0x876560526520a2b572b5b2a66052a6b765b7ba75)) = box30328_8_gram238_run0 := by decide +kernel

private theorem box30328_8_gram238_run : box30328_8_gram237_left.bind (run row30328Orientation.signs 10 0x876560526520a2b572b5b2a66052a6b765b7ba75) = box30328_8_gram238_run0 :=
  box30328_8_gram238_run0_eq

private def box30328_8_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram238_run0 0 0 0 5 (193728756920223) false).map Grid.toRows)
private def box30328_8_gram238_left : Option (Grid 12) := box30328_8_gram238_leftRows.map Grid.ofRows
private theorem box30328_8_gram238_left_eq : splitChild? row30328Orientation.signs box30328_8_gram238_run0 0 0 0 5 (193728756920223) false = box30328_8_gram238_left := by decide +kernel

private def box30328_8_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram238_run0 0 0 0 5 (193728756920223) true).map Grid.toRows)
private def box30328_8_gram238_right : Option (Grid 12) := box30328_8_gram238_rightRows.map Grid.ofRows
private theorem box30328_8_gram238_right_eq : splitChild? row30328Orientation.signs box30328_8_gram238_run0 0 0 0 5 (193728756920223) true = box30328_8_gram238_right := by decide +kernel

private def box30328_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram238_left.bind (run row30328Orientation.signs 6 0x721071a5a152217072502150))).map Grid.toRows)
private def box30328_8_gram239_run0 : Option (Grid 12) := box30328_8_gram239_run0Rows.map Grid.ofRows
private theorem box30328_8_gram239_run0_eq : (box30328_8_gram238_left.bind (run row30328Orientation.signs 6 0x721071a5a152217072502150)) = box30328_8_gram239_run0 := by decide +kernel

private theorem box30328_8_gram239_run : box30328_8_gram238_left.bind (run row30328Orientation.signs 6 0x721071a5a152217072502150) = box30328_8_gram239_run0 :=
  box30328_8_gram239_run0_eq

def box30328_8_gram239 : Tree 12 := .close 6 0x721071a5a152217072502150
private theorem box30328_8_gram239_checked : box30328_8_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram238_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram239_run (by decide +kernel)

private def box30328_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram238_right.bind (run row30328Orientation.signs 32 0x7086607570838073875380a2a832a05182a0867032708760873053107210a8b782b6a2b572b571a58675a175876580736572a3723172a07280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25121506520))).map Grid.toRows)
private def box30328_8_gram240_run0 : Option (Grid 12) := box30328_8_gram240_run0Rows.map Grid.ofRows
private theorem box30328_8_gram240_run0_eq : (box30328_8_gram238_right.bind (run row30328Orientation.signs 32 0x7086607570838073875380a2a832a05182a0867032708760873053107210a8b782b6a2b572b571a58675a175876580736572a3723172a07280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25121506520)) = box30328_8_gram240_run0 := by decide +kernel

private def box30328_8_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram240_run0.bind (run row30328Orientation.signs 19 0x7086607570838073875380a2a832a05182a0867032708760873053107210a8b782b6a2b572b5))).map Grid.toRows)
private def box30328_8_gram240_run32 : Option (Grid 12) := box30328_8_gram240_run32Rows.map Grid.ofRows
private theorem box30328_8_gram240_run32_eq : (box30328_8_gram240_run0.bind (run row30328Orientation.signs 19 0x7086607570838073875380a2a832a05182a0867032708760873053107210a8b782b6a2b572b5)) = box30328_8_gram240_run32 := by decide +kernel

private theorem box30328_8_gram240_run : box30328_8_gram238_right.bind (run row30328Orientation.signs 51 0x7086607570838073875380a2a832a05182a0867032708760873053107210a8b782b6a2b572b571a58675a175876580736572a3723172a07280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25121506520) = box30328_8_gram240_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x7086607570838073875380a2a832a05182a0867032708760873053107210a8b782b6a2b572b571a58675a175876580736572a3723172a07280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25121506520 box30328_8_gram240_run0_eq (box30328_8_gram240_run32_eq)

def box30328_8_gram240 : Tree 12 := .close 51 0x7086607570838073875380a2a832a05182a0867032708760873053107210a8b782b6a2b572b571a58675a175876580736572a3723172a07280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25121506520
private theorem box30328_8_gram240_checked : box30328_8_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram240_run (by decide +kernel)

def box30328_8_gram238 : Tree 12 := .split 10 0x876560526520a2b572b5b2a66052a6b765b7ba75 0 5 (193728756920223) box30328_8_gram239 box30328_8_gram240
private theorem box30328_8_gram238_checked : box30328_8_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram238_run box30328_8_gram238_left_eq box30328_8_gram238_right_eq box30328_8_gram239_checked box30328_8_gram240_checked

private def box30328_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram237_right.bind (run row30328Orientation.signs 11 0x5170756071607650652071a56175a165506260526570))).map Grid.toRows)
private def box30328_8_gram241_run0 : Option (Grid 12) := box30328_8_gram241_run0Rows.map Grid.ofRows
private theorem box30328_8_gram241_run0_eq : (box30328_8_gram237_right.bind (run row30328Orientation.signs 11 0x5170756071607650652071a56175a165506260526570)) = box30328_8_gram241_run0 := by decide +kernel

private theorem box30328_8_gram241_run : box30328_8_gram237_right.bind (run row30328Orientation.signs 11 0x5170756071607650652071a56175a165506260526570) = box30328_8_gram241_run0 :=
  box30328_8_gram241_run0_eq

def box30328_8_gram241 : Tree 12 := .close 11 0x5170756071607650652071a56175a165506260526570
private theorem box30328_8_gram241_checked : box30328_8_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram241_run (by decide +kernel)

def box30328_8_gram237 : Tree 12 := .split 7 0x7130312032706170605272a06520 5 7 (-95074174195180) box30328_8_gram238 box30328_8_gram241
private theorem box30328_8_gram237_checked : box30328_8_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram236_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram237_run box30328_8_gram237_left_eq box30328_8_gram237_right_eq box30328_8_gram238_checked box30328_8_gram241_checked

private def box30328_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram236_right.bind (run row30328Orientation.signs 19 0x852082b68073805282a0867087608230a8b782b68073876086758765a0738073605232706520))).map Grid.toRows)
private def box30328_8_gram242_run0 : Option (Grid 12) := box30328_8_gram242_run0Rows.map Grid.ofRows
private theorem box30328_8_gram242_run0_eq : (box30328_8_gram236_right.bind (run row30328Orientation.signs 19 0x852082b68073805282a0867087608230a8b782b68073876086758765a0738073605232706520)) = box30328_8_gram242_run0 := by decide +kernel

private theorem box30328_8_gram242_run : box30328_8_gram236_right.bind (run row30328Orientation.signs 19 0x852082b68073805282a0867087608230a8b782b68073876086758765a0738073605232706520) = box30328_8_gram242_run0 :=
  box30328_8_gram242_run0_eq

def box30328_8_gram242 : Tree 12 := .close 19 0x852082b68073805282a0867087608230a8b782b68073876086758765a0738073605232706520
private theorem box30328_8_gram242_checked : box30328_8_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram242_run (by decide +kernel)

def box30328_8_gram236 : Tree 12 := .split 11 0x8765605265206052652071a5a152a052605221506520 0 7 (88234466724835) box30328_8_gram237 box30328_8_gram242
private theorem box30328_8_gram236_checked : box30328_8_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram236_run box30328_8_gram236_left_eq box30328_8_gram236_right_eq box30328_8_gram237_checked box30328_8_gram242_checked

def box30328_8_gram232 : Tree 12 := .split 10 0xb2a672a672b5a6b765b7b3a7b2a687b5a6b5ba75 0 5 (182007169120735) box30328_8_gram233 box30328_8_gram236
private theorem box30328_8_gram232_checked : box30328_8_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram232_run box30328_8_gram232_left_eq box30328_8_gram232_right_eq box30328_8_gram233_checked box30328_8_gram236_checked

private def box30328_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram231_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_8_gram243_run0 : Option (Grid 12) := box30328_8_gram243_run0Rows.map Grid.ofRows
private theorem box30328_8_gram243_run0_eq : (box30328_8_gram231_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_8_gram243_run0 := by decide +kernel

private theorem box30328_8_gram243_run : box30328_8_gram231_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_8_gram243_run0 :=
  box30328_8_gram243_run0_eq

def box30328_8_gram243 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_8_gram243_checked : box30328_8_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram243_run (by decide +kernel)

def box30328_8_gram231 : Tree 12 := .split 1 0xa073 5 7 (-74524371900864) box30328_8_gram232 box30328_8_gram243
private theorem box30328_8_gram231_checked : box30328_8_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram229_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram231_run box30328_8_gram231_left_eq box30328_8_gram231_right_eq box30328_8_gram232_checked box30328_8_gram243_checked

def box30328_8_gram229 : Tree 12 := .split 4 0x6120a05260522150 0 7 (64791291125860) box30328_8_gram230 box30328_8_gram231
private theorem box30328_8_gram229_checked : box30328_8_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram227_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram229_run box30328_8_gram229_left_eq box30328_8_gram229_right_eq box30328_8_gram230_checked box30328_8_gram231_checked

def box30328_8_gram227 : Tree 12 := .split 6 0xba75605275a665b765a771b5 0 5 (158563993521760) box30328_8_gram228 box30328_8_gram229
theorem box30328_8_gram227_checked : box30328_8_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram227_run box30328_8_gram227_left_eq box30328_8_gram227_right_eq box30328_8_gram228_checked box30328_8_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
