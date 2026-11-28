module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1890_right.bind (run row17503Orientation.signs 8 0x9183745154a851a8a385a285918484a1))).map Grid.toRows)
private def box17503_13_gram1910_run0 : Option (Grid 11) := box17503_13_gram1910_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1910_run0_eq : (box17503_13_gram1890_right.bind (run row17503Orientation.signs 8 0x9183745154a851a8a385a285918484a1)) = box17503_13_gram1910_run0 := by decide +kernel

private theorem box17503_13_gram1910_run : box17503_13_gram1890_right.bind (run row17503Orientation.signs 8 0x9183745154a851a8a385a285918484a1) = box17503_13_gram1910_run0 :=
  box17503_13_gram1910_run0_eq

private def box17503_13_gram1910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1910_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1910_left : Option (Grid 11) := box17503_13_gram1910_leftRows.map Grid.ofRows
private theorem box17503_13_gram1910_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1910_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1910_left := by decide +kernel

private def box17503_13_gram1910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1910_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1910_right : Option (Grid 11) := box17503_13_gram1910_rightRows.map Grid.ofRows
private theorem box17503_13_gram1910_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1910_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1910_right := by decide +kernel

private def box17503_13_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1910_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a19381903153a887a59184918375a184a1a3819381))).map Grid.toRows)
private def box17503_13_gram1911_run0 : Option (Grid 11) := box17503_13_gram1911_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run0_eq : (box17503_13_gram1910_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a19381903153a887a59184918375a184a1a3819381)) = box17503_13_gram1911_run0 := by decide +kernel

private def box17503_13_gram1911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a193819031))).map Grid.toRows)
private def box17503_13_gram1911_run8 : Option (Grid 11) := box17503_13_gram1911_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run8_eq : (box17503_13_gram1911_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a193819031)) = box17503_13_gram1911_run8 := by decide +kernel

private def box17503_13_gram1911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a9417031))).map Grid.toRows)
private def box17503_13_gram1911_run16 : Option (Grid 11) := box17503_13_gram1911_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run16_eq : (box17503_13_gram1911_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a9417031)) = box17503_13_gram1911_run16 := by decide +kernel

private def box17503_13_gram1911_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a94172302130))).map Grid.toRows)
private def box17503_13_gram1911_run24 : Option (Grid 11) := box17503_13_gram1911_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run24_eq : (box17503_13_gram1911_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a94172302130)) = box17503_13_gram1911_run24 := by decide +kernel

private def box17503_13_gram1911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_run24.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_13_gram1911_run32 : Option (Grid 11) := box17503_13_gram1911_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run32_eq : (box17503_13_gram1911_run24.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8)) = box17503_13_gram1911_run32 := by decide +kernel

private def box17503_13_gram1911_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_run32.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_13_gram1911_run40 : Option (Grid 11) := box17503_13_gram1911_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run40_eq : (box17503_13_gram1911_run32.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8)) = box17503_13_gram1911_run40 := by decide +kernel

private def box17503_13_gram1911_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_run40.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_13_gram1911_run48 : Option (Grid 11) := box17503_13_gram1911_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run48_eq : (box17503_13_gram1911_run40.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a8)) = box17503_13_gram1911_run48 := by decide +kernel

private def box17503_13_gram1911_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_run48.bind (run row17503Orientation.signs 5 0x91a89183a94193a891a8))).map Grid.toRows)
private def box17503_13_gram1911_run56 : Option (Grid 11) := box17503_13_gram1911_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1911_run56_eq : (box17503_13_gram1911_run48.bind (run row17503Orientation.signs 5 0x91a89183a94193a891a8)) = box17503_13_gram1911_run56 := by decide +kernel

private theorem box17503_13_gram1911_run : box17503_13_gram1910_left.bind (run row17503Orientation.signs 61 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a19381903153a887a59184918375a184a1a3819381) = box17503_13_gram1911_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a19381903153a887a59184918375a184a1a3819381 box17503_13_gram1911_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a193819031 box17503_13_gram1911_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a9417031 box17503_13_gram1911_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a94172302130 box17503_13_gram1911_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8 box17503_13_gram1911_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8 box17503_13_gram1911_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x91a89183a94193a891a89183a94193a891a89183a94193a891a8 box17503_13_gram1911_run48_eq (box17503_13_gram1911_run56_eq)))))))

private def box17503_13_gram1911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1911_run56 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1911_left : Option (Grid 11) := box17503_13_gram1911_leftRows.map Grid.ofRows
private theorem box17503_13_gram1911_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1911_run56 0 0 1 8 (188213684013902) false = box17503_13_gram1911_left := by decide +kernel

private def box17503_13_gram1911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1911_run56 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1911_right : Option (Grid 11) := box17503_13_gram1911_rightRows.map Grid.ofRows
private theorem box17503_13_gram1911_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1911_run56 0 0 1 8 (188213684013902) true = box17503_13_gram1911_right := by decide +kernel

private def box17503_13_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_left.bind (run row17503Orientation.signs 8 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a487a184a140a1a9814381a08192318031))).map Grid.toRows)
private def box17503_13_gram1912_run0 : Option (Grid 11) := box17503_13_gram1912_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1912_run0_eq : (box17503_13_gram1911_left.bind (run row17503Orientation.signs 8 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a487a184a140a1a9814381a08192318031)) = box17503_13_gram1912_run0 := by decide +kernel

private def box17503_13_gram1912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1912_run0.bind (run row17503Orientation.signs 8 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a4))).map Grid.toRows)
private def box17503_13_gram1912_run8 : Option (Grid 11) := box17503_13_gram1912_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1912_run8_eq : (box17503_13_gram1912_run0.bind (run row17503Orientation.signs 8 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a4)) = box17503_13_gram1912_run8 := by decide +kernel

private def box17503_13_gram1912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1912_run8.bind (run row17503Orientation.signs 8 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a8))).map Grid.toRows)
private def box17503_13_gram1912_run16 : Option (Grid 11) := box17503_13_gram1912_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1912_run16_eq : (box17503_13_gram1912_run8.bind (run row17503Orientation.signs 8 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a8)) = box17503_13_gram1912_run16 := by decide +kernel

private def box17503_13_gram1912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1912_run16.bind (run row17503Orientation.signs 8 0x4310439840989076605497629781657192314031))).map Grid.toRows)
private def box17503_13_gram1912_run24 : Option (Grid 11) := box17503_13_gram1912_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1912_run24_eq : (box17503_13_gram1912_run16.bind (run row17503Orientation.signs 8 0x4310439840989076605497629781657192314031)) = box17503_13_gram1912_run24 := by decide +kernel

private def box17503_13_gram1912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1912_run24.bind (run row17503Orientation.signs 2 0x43104398))).map Grid.toRows)
private def box17503_13_gram1912_run32 : Option (Grid 11) := box17503_13_gram1912_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1912_run32_eq : (box17503_13_gram1912_run24.bind (run row17503Orientation.signs 2 0x43104398)) = box17503_13_gram1912_run32 := by decide +kernel

private theorem box17503_13_gram1912_run : box17503_13_gram1911_left.bind (run row17503Orientation.signs 34 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a487a184a140a1a9814381a08192318031) = box17503_13_gram1912_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a487a184a140a1a9814381a08192318031 box17503_13_gram1912_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a4 box17503_13_gram1912_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a8 box17503_13_gram1912_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4310439840989076605497629781657192314031 box17503_13_gram1912_run24_eq (box17503_13_gram1912_run32_eq))))

def box17503_13_gram1912 : Tree 11 := .close 34 0x431043984098907660549762978165719231403184a054a021a03270723075a871a870a850a843986198a0877296927697a491a487a184a140a1a9814381a08192318031
private theorem box17503_13_gram1912_checked : box17503_13_gram1912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1911_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1912_run (by decide +kernel)

private def box17503_13_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1911_right.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a8439861949184918384a140a14381a0818031))).map Grid.toRows)
private def box17503_13_gram1913_run0 : Option (Grid 11) := box17503_13_gram1913_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1913_run0_eq : (box17503_13_gram1911_right.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a8439861949184918384a140a14381a0818031)) = box17503_13_gram1913_run0 := by decide +kernel

private def box17503_13_gram1913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1913_run0.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a84398))).map Grid.toRows)
private def box17503_13_gram1913_run8 : Option (Grid 11) := box17503_13_gram1913_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1913_run8_eq : (box17503_13_gram1913_run0.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a84398)) = box17503_13_gram1913_run8 := by decide +kernel

private def box17503_13_gram1913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1913_run8.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981))).map Grid.toRows)
private def box17503_13_gram1913_run16 : Option (Grid 11) := box17503_13_gram1913_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1913_run16_eq : (box17503_13_gram1913_run8.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981)) = box17503_13_gram1913_run16 := by decide +kernel

private def box17503_13_gram1913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1913_run16.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a6978694619421939231))).map Grid.toRows)
private def box17503_13_gram1913_run24 : Option (Grid 11) := box17503_13_gram1913_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1913_run24_eq : (box17503_13_gram1913_run16.bind (run row17503Orientation.signs 8 0xa671a680612086a961a960a8a6978694619421939231)) = box17503_13_gram1913_run24 := by decide +kernel

private def box17503_13_gram1913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1913_run24.bind (run row17503Orientation.signs 3 0xa671a6806120))).map Grid.toRows)
private def box17503_13_gram1913_run32 : Option (Grid 11) := box17503_13_gram1913_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1913_run32_eq : (box17503_13_gram1913_run24.bind (run row17503Orientation.signs 3 0xa671a6806120)) = box17503_13_gram1913_run32 := by decide +kernel

private theorem box17503_13_gram1913_run : box17503_13_gram1911_right.bind (run row17503Orientation.signs 35 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a8439861949184918384a140a14381a0818031) = box17503_13_gram1913_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a8439861949184918384a140a14381a0818031 box17503_13_gram1913_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a84398 box17503_13_gram1913_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981 box17503_13_gram1913_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa671a680612086a961a960a8a6978694619421939231 box17503_13_gram1913_run24_eq (box17503_13_gram1913_run32_eq))))

def box17503_13_gram1913 : Tree 11 := .close 35 0xa671a680612086a961a960a8a697869461942193923164503240421097a893a891a89276a981978165714251a941403154a050a8439861949184918384a140a14381a0818031
private theorem box17503_13_gram1913_checked : box17503_13_gram1913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1911_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1913_run (by decide +kernel)

def box17503_13_gram1911 : Tree 11 := .split 61 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941612093a89183a9417230213093a8a08732a5918374a19381a941703175a871a8a3879183708387a19381903153a887a59184918375a184a1a3819381 1 8 (188213684013902) box17503_13_gram1912 box17503_13_gram1913
private theorem box17503_13_gram1911_checked : box17503_13_gram1911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1910_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1911_run box17503_13_gram1911_left_eq box17503_13_gram1911_right_eq box17503_13_gram1912_checked box17503_13_gram1913_checked

private def box17503_13_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1910_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a154a1938151a49184918384a1a3819381))).map Grid.toRows)
private def box17503_13_gram1914_run0 : Option (Grid 11) := box17503_13_gram1914_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1914_run0_eq : (box17503_13_gram1910_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a154a1938151a49184918384a1a3819381)) = box17503_13_gram1914_run0 := by decide +kernel

private def box17503_13_gram1914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1914_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a1))).map Grid.toRows)
private def box17503_13_gram1914_run8 : Option (Grid 11) := box17503_13_gram1914_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1914_run8_eq : (box17503_13_gram1914_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a1)) = box17503_13_gram1914_run8 := by decide +kernel

private def box17503_13_gram1914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1914_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381))).map Grid.toRows)
private def box17503_13_gram1914_run16 : Option (Grid 11) := box17503_13_gram1914_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1914_run16_eq : (box17503_13_gram1914_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381)) = box17503_13_gram1914_run16 := by decide +kernel

private def box17503_13_gram1914_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1914_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8))).map Grid.toRows)
private def box17503_13_gram1914_run24 : Option (Grid 11) := box17503_13_gram1914_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1914_run24_eq : (box17503_13_gram1914_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8)) = box17503_13_gram1914_run24 := by decide +kernel

private def box17503_13_gram1914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1914_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_13_gram1914_run32 : Option (Grid 11) := box17503_13_gram1914_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1914_run32_eq : (box17503_13_gram1914_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941)) = box17503_13_gram1914_run32 := by decide +kernel

private theorem box17503_13_gram1914_run : box17503_13_gram1910_right.bind (run row17503Orientation.signs 40 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a154a1938151a49184918384a1a3819381) = box17503_13_gram1914_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a154a1938151a49184918384a1a3819381 box17503_13_gram1914_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a1 box17503_13_gram1914_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381 box17503_13_gram1914_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8 box17503_13_gram1914_run24_eq (box17503_13_gram1914_run32_eq))))

private def box17503_13_gram1914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1914_run32 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1914_left : Option (Grid 11) := box17503_13_gram1914_leftRows.map Grid.ofRows
private theorem box17503_13_gram1914_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1914_run32 0 0 1 8 (188213684013902) false = box17503_13_gram1914_left := by decide +kernel

private def box17503_13_gram1914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1914_run32 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1914_right : Option (Grid 11) := box17503_13_gram1914_rightRows.map Grid.ofRows
private theorem box17503_13_gram1914_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1914_run32 0 0 1 8 (188213684013902) true = box17503_13_gram1914_right := by decide +kernel

private def box17503_13_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1914_left.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a8439861989184918387a184a1a981a3814381a081a9418031))).map Grid.toRows)
private def box17503_13_gram1915_run0 : Option (Grid 11) := box17503_13_gram1915_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1915_run0_eq : (box17503_13_gram1914_left.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a8439861989184918387a184a1a981a3814381a081a9418031)) = box17503_13_gram1915_run0 := by decide +kernel

private def box17503_13_gram1915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1915_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a84398619891849183))).map Grid.toRows)
private def box17503_13_gram1915_run8 : Option (Grid 11) := box17503_13_gram1915_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1915_run8_eq : (box17503_13_gram1915_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a84398619891849183)) = box17503_13_gram1915_run8 := by decide +kernel

private def box17503_13_gram1915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1915_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a8))).map Grid.toRows)
private def box17503_13_gram1915_run16 : Option (Grid 11) := box17503_13_gram1915_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1915_run16_eq : (box17503_13_gram1915_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a8)) = box17503_13_gram1915_run16 := by decide +kernel

private def box17503_13_gram1915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1915_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1))).map Grid.toRows)
private def box17503_13_gram1915_run24 : Option (Grid 11) := box17503_13_gram1915_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1915_run24_eq : (box17503_13_gram1915_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1)) = box17503_13_gram1915_run24 := by decide +kernel

private def box17503_13_gram1915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1915_run24.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450))).map Grid.toRows)
private def box17503_13_gram1915_run32 : Option (Grid 11) := box17503_13_gram1915_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1915_run32_eq : (box17503_13_gram1915_run24.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450)) = box17503_13_gram1915_run32 := by decide +kernel

private def box17503_13_gram1915_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1915_run32.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296))).map Grid.toRows)
private def box17503_13_gram1915_run40 : Option (Grid 11) := box17503_13_gram1915_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1915_run40_eq : (box17503_13_gram1915_run32.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6974296)) = box17503_13_gram1915_run40 := by decide +kernel

private def box17503_13_gram1915_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1915_run40.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_13_gram1915_run48 : Option (Grid 11) := box17503_13_gram1915_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1915_run48_eq : (box17503_13_gram1915_run40.bind (run row17503Orientation.signs 1 0x9062)) = box17503_13_gram1915_run48 := by decide +kernel

private theorem box17503_13_gram1915_run : box17503_13_gram1914_left.bind (run row17503Orientation.signs 49 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a8439861989184918387a184a1a981a3814381a081a9418031) = box17503_13_gram1915_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a8439861989184918387a184a1a981a3814381a081a9418031 box17503_13_gram1915_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a84398619891849183 box17503_13_gram1915_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a8 box17503_13_gram1915_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1 box17503_13_gram1915_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450 box17503_13_gram1915_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x906292313240213091a890a860a8a6974296 box17503_13_gram1915_run40_eq (box17503_13_gram1915_run48_eq))))))

def box17503_13_gram1915 : Tree 11 := .close 49 0x906292313240213091a890a860a8a6974296869432544251a9419231903154a06450213097a891a8a08732a59183605254a1a9816571a251a941403175a893a853a871a851a870a850a8439861989184918387a184a1a981a3814381a081a9418031
private theorem box17503_13_gram1915_checked : box17503_13_gram1915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1914_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1915_run (by decide +kernel)

private def box17503_13_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1914_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a8439861949184918384a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram1916_run0 : Option (Grid 11) := box17503_13_gram1916_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1916_run0_eq : (box17503_13_gram1914_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a8439861949184918384a1a3814381a0818031)) = box17503_13_gram1916_run0 := by decide +kernel

private def box17503_13_gram1916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1916_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a84398))).map Grid.toRows)
private def box17503_13_gram1916_run8 : Option (Grid 11) := box17503_13_gram1916_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1916_run8_eq : (box17503_13_gram1916_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a84398)) = box17503_13_gram1916_run8 := by decide +kernel

private def box17503_13_gram1916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1916_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251))).map Grid.toRows)
private def box17503_13_gram1916_run16 : Option (Grid 11) := box17503_13_gram1916_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1916_run16_eq : (box17503_13_gram1916_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251)) = box17503_13_gram1916_run16 := by decide +kernel

private def box17503_13_gram1916_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1916_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a8))).map Grid.toRows)
private def box17503_13_gram1916_run24 : Option (Grid 11) := box17503_13_gram1916_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1916_run24_eq : (box17503_13_gram1916_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a8)) = box17503_13_gram1916_run24 := by decide +kernel

private def box17503_13_gram1916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1916_run24.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a8729642969183))).map Grid.toRows)
private def box17503_13_gram1916_run32 : Option (Grid 11) := box17503_13_gram1916_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1916_run32_eq : (box17503_13_gram1916_run24.bind (run row17503Orientation.signs 8 0x906292313240213091a890a842966072a9419231324091a8729642969183)) = box17503_13_gram1916_run32 := by decide +kernel

private def box17503_13_gram1916_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1916_run32.bind (run row17503Orientation.signs 7 0x906292313240213091a890a84296))).map Grid.toRows)
private def box17503_13_gram1916_run40 : Option (Grid 11) := box17503_13_gram1916_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1916_run40_eq : (box17503_13_gram1916_run32.bind (run row17503Orientation.signs 7 0x906292313240213091a890a84296)) = box17503_13_gram1916_run40 := by decide +kernel

private theorem box17503_13_gram1916_run : box17503_13_gram1914_right.bind (run row17503Orientation.signs 47 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a8439861949184918384a1a3814381a0818031) = box17503_13_gram1916_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a8439861949184918384a1a3814381a0818031 box17503_13_gram1916_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a84398 box17503_13_gram1916_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251 box17503_13_gram1916_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a8 box17503_13_gram1916_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x906292313240213091a890a842966072a9419231324091a8729642969183 box17503_13_gram1916_run32_eq (box17503_13_gram1916_run40_eq)))))

def box17503_13_gram1916 : Tree 11 := .close 47 0x906292313240213091a890a842966072a9419231324091a87296429691834251a9419231903164503240213097a893a891a83254918354a1a98165714251a941403193a853a851a870a850a8439861949184918384a1a3814381a0818031
private theorem box17503_13_gram1916_checked : box17503_13_gram1916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1914_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1916_run (by decide +kernel)

def box17503_13_gram1914 : Tree 11 := .split 40 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8a941918393a891a8a941918393a89381a94175a8918387a1938187a5918375a154a1938151a49184918384a1a3819381 1 8 (188213684013902) box17503_13_gram1915 box17503_13_gram1916
private theorem box17503_13_gram1914_checked : box17503_13_gram1914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1910_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1914_run box17503_13_gram1914_left_eq box17503_13_gram1914_right_eq box17503_13_gram1915_checked box17503_13_gram1916_checked

def box17503_13_gram1910 : Tree 11 := .split 8 0x9183745154a851a8a385a285918484a1 1 10 (113591201807175) box17503_13_gram1911 box17503_13_gram1914
theorem box17503_13_gram1910_checked : box17503_13_gram1910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1890_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1910_run box17503_13_gram1910_left_eq box17503_13_gram1910_right_eq box17503_13_gram1911_checked box17503_13_gram1914_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
