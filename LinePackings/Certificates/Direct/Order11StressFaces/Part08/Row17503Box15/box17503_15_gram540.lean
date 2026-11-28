module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram530_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram540_run0 : Option (Grid 11) := box17503_15_gram540_run0Rows.map Grid.ofRows
private theorem box17503_15_gram540_run0_eq : (box17503_15_gram530_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram540_run0 := by decide +kernel

private theorem box17503_15_gram540_run : box17503_15_gram530_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram540_run0 :=
  box17503_15_gram540_run0_eq

private def box17503_15_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram540_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram540_left : Option (Grid 11) := box17503_15_gram540_leftRows.map Grid.ofRows
private theorem box17503_15_gram540_left_eq : splitChild? row17503Orientation.signs box17503_15_gram540_run0 0 0 1 8 (189161105121101) false = box17503_15_gram540_left := by decide +kernel

private def box17503_15_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram540_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram540_right : Option (Grid 11) := box17503_15_gram540_rightRows.map Grid.ofRows
private theorem box17503_15_gram540_right_eq : splitChild? row17503Orientation.signs box17503_15_gram540_run0 0 0 1 8 (189161105121101) true = box17503_15_gram540_right := by decide +kernel

private def box17503_15_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram540_left.bind (run row17503Orientation.signs 4 0xa031a38193818031))).map Grid.toRows)
private def box17503_15_gram541_run0 : Option (Grid 11) := box17503_15_gram541_run0Rows.map Grid.ofRows
private theorem box17503_15_gram541_run0_eq : (box17503_15_gram540_left.bind (run row17503Orientation.signs 4 0xa031a38193818031)) = box17503_15_gram541_run0 := by decide +kernel

private theorem box17503_15_gram541_run : box17503_15_gram540_left.bind (run row17503Orientation.signs 4 0xa031a38193818031) = box17503_15_gram541_run0 :=
  box17503_15_gram541_run0_eq

private def box17503_15_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram541_run0 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram541_left : Option (Grid 11) := box17503_15_gram541_leftRows.map Grid.ofRows
private theorem box17503_15_gram541_left_eq : splitChild? row17503Orientation.signs box17503_15_gram541_run0 0 0 1 10 (96727131219248) false = box17503_15_gram541_left := by decide +kernel

private def box17503_15_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram541_run0 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram541_right : Option (Grid 11) := box17503_15_gram541_rightRows.map Grid.ofRows
private theorem box17503_15_gram541_right_eq : splitChild? row17503Orientation.signs box17503_15_gram541_run0 0 0 1 10 (96727131219248) true = box17503_15_gram541_right := by decide +kernel

private def box17503_15_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram541_left.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a1438153a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram542_run0 : Option (Grid 11) := box17503_15_gram542_run0Rows.map Grid.ofRows
private theorem box17503_15_gram542_run0_eq : (box17503_15_gram541_left.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a1438153a851a884a1a381a081)) = box17503_15_gram542_run0 := by decide +kernel

private def box17503_15_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram542_run0.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198))).map Grid.toRows)
private def box17503_15_gram542_run8 : Option (Grid 11) := box17503_15_gram542_run8Rows.map Grid.ofRows
private theorem box17503_15_gram542_run8_eq : (box17503_15_gram542_run0.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198)) = box17503_15_gram542_run8 := by decide +kernel

private theorem box17503_15_gram542_run : box17503_15_gram541_left.bind (run row17503Orientation.signs 16 0xa251425121a087a575a1a25151a85198954354a1438153a851a884a1a381a081) = box17503_15_gram542_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251425121a087a575a1a25151a85198954354a1438153a851a884a1a381a081 box17503_15_gram542_run0_eq (box17503_15_gram542_run8_eq)

private def box17503_15_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram542_run8 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram542_left : Option (Grid 11) := box17503_15_gram542_leftRows.map Grid.ofRows
private theorem box17503_15_gram542_left_eq : splitChild? row17503Orientation.signs box17503_15_gram542_run8 0 0 8 10 (-109005771662428) false = box17503_15_gram542_left := by decide +kernel

private def box17503_15_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram542_run8 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram542_right : Option (Grid 11) := box17503_15_gram542_rightRows.map Grid.ofRows
private theorem box17503_15_gram542_right_eq : splitChild? row17503Orientation.signs box17503_15_gram542_run8 0 0 8 10 (-109005771662428) true = box17503_15_gram542_right := by decide +kernel

private def box17503_15_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram542_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a89184718387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram543_run0 : Option (Grid 11) := box17503_15_gram543_run0Rows.map Grid.ofRows
private theorem box17503_15_gram543_run0_eq : (box17503_15_gram542_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a89184718387a184a1a381a081a25121a0)) = box17503_15_gram543_run0 := by decide +kernel

private def box17503_15_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram543_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a8))).map Grid.toRows)
private def box17503_15_gram543_run8 : Option (Grid 11) := box17503_15_gram543_run8Rows.map Grid.ofRows
private theorem box17503_15_gram543_run8_eq : (box17503_15_gram543_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a8)) = box17503_15_gram543_run8 := by decide +kernel

private def box17503_15_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram543_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a251))).map Grid.toRows)
private def box17503_15_gram543_run16 : Option (Grid 11) := box17503_15_gram543_run16Rows.map Grid.ofRows
private theorem box17503_15_gram543_run16_eq : (box17503_15_gram543_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a251)) = box17503_15_gram543_run16 := by decide +kernel

private def box17503_15_gram543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram543_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a2517251213032107296))).map Grid.toRows)
private def box17503_15_gram543_run24 : Option (Grid 11) := box17503_15_gram543_run24Rows.map Grid.ofRows
private theorem box17503_15_gram543_run24_eq : (box17503_15_gram543_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a271a2517251213032107296)) = box17503_15_gram543_run24 := by decide +kernel

private def box17503_15_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram543_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637297a1))).map Grid.toRows)
private def box17503_15_gram543_run32 : Option (Grid 11) := box17503_15_gram543_run32Rows.map Grid.ofRows
private theorem box17503_15_gram543_run32_eq : (box17503_15_gram543_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637297a1)) = box17503_15_gram543_run32 := by decide +kernel

private theorem box17503_15_gram543_run : box17503_15_gram542_left.bind (run row17503Orientation.signs 38 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a89184718387a184a1a381a081a25121a0) = box17503_15_gram543_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a89184718387a184a1a381a081a25121a0 box17503_15_gram543_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a8 box17503_15_gram543_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a251 box17503_15_gram543_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927664536592637297a192a142a1a271a2517251213032107296 box17503_15_gram543_run24_eq (box17503_15_gram543_run32_eq))))

def box17503_15_gram543 : Tree 11 := .close 38 0x4296927664536592637297a192a142a1a271a25172512130321072969276718397a187a175a154a192a1a25172513251a94121a095a853a891a851a89184718387a184a1a381a081a25121a0
private theorem box17503_15_gram543_checked : box17503_15_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram542_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram543_run (by decide +kernel)

private def box17503_15_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram542_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a1a2517251a94121a051a8918487a184a1a081a25121a0))).map Grid.toRows)
private def box17503_15_gram544_run0 : Option (Grid 11) := box17503_15_gram544_run0Rows.map Grid.ofRows
private theorem box17503_15_gram544_run0_eq : (box17503_15_gram542_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a1a2517251a94121a051a8918487a184a1a081a25121a0)) = box17503_15_gram544_run0 := by decide +kernel

private def box17503_15_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram544_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a1a2517251a941))).map Grid.toRows)
private def box17503_15_gram544_run8 : Option (Grid 11) := box17503_15_gram544_run8Rows.map Grid.ofRows
private theorem box17503_15_gram544_run8_eq : (box17503_15_gram544_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a1a2517251a941)) = box17503_15_gram544_run8 := by decide +kernel

private def box17503_15_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram544_run8.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_15_gram544_run16 : Option (Grid 11) := box17503_15_gram544_run16Rows.map Grid.ofRows
private theorem box17503_15_gram544_run16_eq : (box17503_15_gram544_run8.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_15_gram544_run16 := by decide +kernel

private theorem box17503_15_gram544_run : box17503_15_gram542_right.bind (run row17503Orientation.signs 18 0x429882a77296927697a192a142a1a2517251a94121a051a8918487a184a1a081a25121a0) = box17503_15_gram544_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x429882a77296927697a192a142a1a2517251a94121a051a8918487a184a1a081a25121a0 box17503_15_gram544_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a77296927697a192a142a1a2517251a941 box17503_15_gram544_run8_eq (box17503_15_gram544_run16_eq))

def box17503_15_gram544 : Tree 11 := .close 18 0x429882a77296927697a192a142a1a2517251a94121a051a8918487a184a1a081a25121a0
private theorem box17503_15_gram544_checked : box17503_15_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram542_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram544_run (by decide +kernel)

def box17503_15_gram542 : Tree 11 := .split 16 0xa251425121a087a575a1a25151a85198954354a1438153a851a884a1a381a081 8 10 (-109005771662428) box17503_15_gram543 box17503_15_gram544
private theorem box17503_15_gram542_checked : box17503_15_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram541_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram542_run box17503_15_gram542_left_eq box17503_15_gram542_right_eq box17503_15_gram543_checked box17503_15_gram544_checked

private def box17503_15_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram541_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25151a85198954375a154a19381438153a851a891a451a484a190a1a081a941))).map Grid.toRows)
private def box17503_15_gram545_run0 : Option (Grid 11) := box17503_15_gram545_run0Rows.map Grid.ofRows
private theorem box17503_15_gram545_run0_eq : (box17503_15_gram541_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25151a85198954375a154a19381438153a851a891a451a484a190a1a081a941)) = box17503_15_gram545_run0 := by decide +kernel

private def box17503_15_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram545_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25151a85198954375a154a193814381))).map Grid.toRows)
private def box17503_15_gram545_run8 : Option (Grid 11) := box17503_15_gram545_run8Rows.map Grid.ofRows
private theorem box17503_15_gram545_run8_eq : (box17503_15_gram545_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25151a85198954375a154a193814381)) = box17503_15_gram545_run8 := by decide +kernel

private def box17503_15_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram545_run8.bind (run row17503Orientation.signs 5 0xa25121a0a25121a07451))).map Grid.toRows)
private def box17503_15_gram545_run16 : Option (Grid 11) := box17503_15_gram545_run16Rows.map Grid.ofRows
private theorem box17503_15_gram545_run16_eq : (box17503_15_gram545_run8.bind (run row17503Orientation.signs 5 0xa25121a0a25121a07451)) = box17503_15_gram545_run16 := by decide +kernel

private theorem box17503_15_gram545_run : box17503_15_gram541_right.bind (run row17503Orientation.signs 21 0xa25121a0a25121a07451a25151a85198954375a154a19381438153a851a891a451a484a190a1a081a941) = box17503_15_gram545_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a07451a25151a85198954375a154a19381438153a851a891a451a484a190a1a081a941 box17503_15_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a07451a25151a85198954375a154a193814381 box17503_15_gram545_run8_eq (box17503_15_gram545_run16_eq))

private def box17503_15_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram545_run16 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram545_left : Option (Grid 11) := box17503_15_gram545_leftRows.map Grid.ofRows
private theorem box17503_15_gram545_left_eq : splitChild? row17503Orientation.signs box17503_15_gram545_run16 0 0 8 10 (-109005771662428) false = box17503_15_gram545_left := by decide +kernel

private def box17503_15_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram545_run16 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram545_right : Option (Grid 11) := box17503_15_gram545_rightRows.map Grid.ofRows
private theorem box17503_15_gram545_right_eq : splitChild? row17503Orientation.signs box17503_15_gram545_run16 0 0 8 10 (-109005771662428) true = box17503_15_gram545_right := by decide +kernel

private def box17503_15_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram545_left.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a0321095a853a891a851a887a1a381a08121a0))).map Grid.toRows)
private def box17503_15_gram546_run0 : Option (Grid 11) := box17503_15_gram546_run0Rows.map Grid.ofRows
private theorem box17503_15_gram546_run0_eq : (box17503_15_gram545_left.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a0321095a853a891a851a887a1a381a08121a0)) = box17503_15_gram546_run0 := by decide +kernel

private def box17503_15_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram546_run0.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a03210))).map Grid.toRows)
private def box17503_15_gram546_run8 : Option (Grid 11) := box17503_15_gram546_run8Rows.map Grid.ofRows
private theorem box17503_15_gram546_run8_eq : (box17503_15_gram546_run0.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a03210)) = box17503_15_gram546_run8 := by decide +kernel

private def box17503_15_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram546_run8.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251))).map Grid.toRows)
private def box17503_15_gram546_run16 : Option (Grid 11) := box17503_15_gram546_run16Rows.map Grid.ofRows
private theorem box17503_15_gram546_run16_eq : (box17503_15_gram546_run8.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251)) = box17503_15_gram546_run16 := by decide +kernel

private def box17503_15_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram546_run16.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a251))).map Grid.toRows)
private def box17503_15_gram546_run24 : Option (Grid 11) := box17503_15_gram546_run24Rows.map Grid.ofRows
private theorem box17503_15_gram546_run24_eq : (box17503_15_gram546_run16.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a251)) = box17503_15_gram546_run24 := by decide +kernel

private def box17503_15_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram546_run24.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521))).map Grid.toRows)
private def box17503_15_gram546_run32 : Option (Grid 11) := box17503_15_gram546_run32Rows.map Grid.ofRows
private theorem box17503_15_gram546_run32_eq : (box17503_15_gram546_run24.bind (run row17503Orientation.signs 8 0x3210217661946453715391a26592637292a1725132517521)) = box17503_15_gram546_run32 := by decide +kernel

private def box17503_15_gram546_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram546_run32.bind (run row17503Orientation.signs 4 0x3210217661946453))).map Grid.toRows)
private def box17503_15_gram546_run40 : Option (Grid 11) := box17503_15_gram546_run40Rows.map Grid.ofRows
private theorem box17503_15_gram546_run40_eq : (box17503_15_gram546_run32.bind (run row17503Orientation.signs 4 0x3210217661946453)) = box17503_15_gram546_run40 := by decide +kernel

private theorem box17503_15_gram546_run : box17503_15_gram545_left.bind (run row17503Orientation.signs 44 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a0321095a853a891a851a887a1a381a08121a0) = box17503_15_gram546_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a0321095a853a891a851a887a1a381a08121a0 box17503_15_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a03210 box17503_15_gram546_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251 box17503_15_gram546_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a251 box17503_15_gram546_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x3210217661946453715391a26592637292a1725132517521 box17503_15_gram546_run32_eq (box17503_15_gram546_run40_eq)))))

def box17503_15_gram546 : Tree 11 := .close 44 0x3210217661946453715391a26592637292a1725132517521213032107296a285976275a192a1a25172513251823121303210718343513251213087a575a154a13251a94121a0321095a853a891a851a887a1a381a08121a0
private theorem box17503_15_gram546_checked : box17503_15_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram545_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram546_run (by decide +kernel)

private def box17503_15_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram545_right.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184908487a384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram547_run0 : Option (Grid 11) := box17503_15_gram547_run0Rows.map Grid.ofRows
private theorem box17503_15_gram547_run0_eq : (box17503_15_gram545_right.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184908487a384a140a1a381a081a25121a0)) = box17503_15_gram547_run0 := by decide +kernel

private def box17503_15_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run0.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184))).map Grid.toRows)
private def box17503_15_gram547_run8 : Option (Grid 11) := box17503_15_gram547_run8Rows.map Grid.ofRows
private theorem box17503_15_gram547_run8_eq : (box17503_15_gram547_run0.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184)) = box17503_15_gram547_run8 := by decide +kernel

private def box17503_15_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run8.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251))).map Grid.toRows)
private def box17503_15_gram547_run16 : Option (Grid 11) := box17503_15_gram547_run16Rows.map Grid.ofRows
private theorem box17503_15_gram547_run16_eq : (box17503_15_gram547_run8.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251)) = box17503_15_gram547_run16 := by decide +kernel

private def box17503_15_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run16.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130))).map Grid.toRows)
private def box17503_15_gram547_run24 : Option (Grid 11) := box17503_15_gram547_run24Rows.map Grid.ofRows
private theorem box17503_15_gram547_run24_eq : (box17503_15_gram547_run16.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130)) = box17503_15_gram547_run24 := by decide +kernel

private def box17503_15_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run24.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a251725142513251502121303210))).map Grid.toRows)
private def box17503_15_gram547_run32 : Option (Grid 11) := box17503_15_gram547_run32Rows.map Grid.ofRows
private theorem box17503_15_gram547_run32_eq : (box17503_15_gram547_run24.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a251725142513251502121303210)) = box17503_15_gram547_run32 := by decide +kernel

private def box17503_15_gram547_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run32.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a1))).map Grid.toRows)
private def box17503_15_gram547_run40 : Option (Grid 11) := box17503_15_gram547_run40Rows.map Grid.ofRows
private theorem box17503_15_gram547_run40_eq : (box17503_15_gram547_run32.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a1)) = box17503_15_gram547_run40 := by decide +kernel

private def box17503_15_gram547_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run40.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a941918021303210))).map Grid.toRows)
private def box17503_15_gram547_run48 : Option (Grid 11) := box17503_15_gram547_run48Rows.map Grid.ofRows
private theorem box17503_15_gram547_run48_eq : (box17503_15_gram547_run40.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a941918021303210)) = box17503_15_gram547_run48 := by decide +kernel

private def box17503_15_gram547_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run48.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a1))).map Grid.toRows)
private def box17503_15_gram547_run56 : Option (Grid 11) := box17503_15_gram547_run56Rows.map Grid.ofRows
private theorem box17503_15_gram547_run56_eq : (box17503_15_gram547_run48.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a1)) = box17503_15_gram547_run56 := by decide +kernel

private def box17503_15_gram547_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run56.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194))).map Grid.toRows)
private def box17503_15_gram547_run64 : Option (Grid 11) := box17503_15_gram547_run64Rows.map Grid.ofRows
private theorem box17503_15_gram547_run64_eq : (box17503_15_gram547_run56.bind (run row17503Orientation.signs 8 0x542121305120321032a993a85098a3979276427621766194)) = box17503_15_gram547_run64 := by decide +kernel

private def box17503_15_gram547_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram547_run64.bind (run row17503Orientation.signs 4 0x5421213051203210))).map Grid.toRows)
private def box17503_15_gram547_run72 : Option (Grid 11) := box17503_15_gram547_run72Rows.map Grid.ofRows
private theorem box17503_15_gram547_run72_eq : (box17503_15_gram547_run64.bind (run row17503Orientation.signs 4 0x5421213051203210)) = box17503_15_gram547_run72 := by decide +kernel

private theorem box17503_15_gram547_run : box17503_15_gram545_right.bind (run row17503Orientation.signs 76 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184908487a384a140a1a381a081a25121a0) = box17503_15_gram547_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184908487a384a140a1a381a081a25121a0 box17503_15_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184 box17503_15_gram547_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251 box17503_15_gram547_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130 box17503_15_gram547_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a251725142513251502121303210 box17503_15_gram547_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a1 box17503_15_gram547_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a941918021303210 box17503_15_gram547_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a1 box17503_15_gram547_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x542121305120321032a993a85098a3979276427621766194 box17503_15_gram547_run64_eq (box17503_15_gram547_run72_eq)))))))))

def box17503_15_gram547 : Tree 11 := .close 76 0x542121305120321032a993a85098a3979276427621766194645391a290a265926372976297a174a192a1a25172513251a94191802130321072969276718390a2905297a187a175a192a1a2517251425132515021213032109276718397a187a175a1725132512130321095a8718387a175a154a143813251a94121a053a891a851a850a893849184908487a384a140a1a381a081a25121a0
private theorem box17503_15_gram547_checked : box17503_15_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram545_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram547_run (by decide +kernel)

def box17503_15_gram545 : Tree 11 := .split 21 0xa25121a0a25121a07451a25151a85198954375a154a19381438153a851a891a451a484a190a1a081a941 8 10 (-109005771662428) box17503_15_gram546 box17503_15_gram547
private theorem box17503_15_gram545_checked : box17503_15_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram541_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram545_run box17503_15_gram545_left_eq box17503_15_gram545_right_eq box17503_15_gram546_checked box17503_15_gram547_checked

def box17503_15_gram541 : Tree 11 := .split 4 0xa031a38193818031 1 10 (96727131219248) box17503_15_gram542 box17503_15_gram545
private theorem box17503_15_gram541_checked : box17503_15_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram540_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram541_run box17503_15_gram541_left_eq box17503_15_gram541_right_eq box17503_15_gram542_checked box17503_15_gram545_checked

private def box17503_15_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram540_right.bind (run row17503Orientation.signs 8 0x7451519895a8954375a154a193814381a941a04153a891a851a887a184a1a381a081408184318031))).map Grid.toRows)
private def box17503_15_gram548_run0 : Option (Grid 11) := box17503_15_gram548_run0Rows.map Grid.ofRows
private theorem box17503_15_gram548_run0_eq : (box17503_15_gram540_right.bind (run row17503Orientation.signs 8 0x7451519895a8954375a154a193814381a941a04153a891a851a887a184a1a381a081408184318031)) = box17503_15_gram548_run0 := by decide +kernel

private def box17503_15_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram548_run0.bind (run row17503Orientation.signs 8 0x7451519895a8954375a154a193814381a941a04153a891a8))).map Grid.toRows)
private def box17503_15_gram548_run8 : Option (Grid 11) := box17503_15_gram548_run8Rows.map Grid.ofRows
private theorem box17503_15_gram548_run8_eq : (box17503_15_gram548_run0.bind (run row17503Orientation.signs 8 0x7451519895a8954375a154a193814381a941a04153a891a8)) = box17503_15_gram548_run8 := by decide +kernel

private def box17503_15_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram548_run8.bind (run row17503Orientation.signs 4 0x7451519895a89543))).map Grid.toRows)
private def box17503_15_gram548_run16 : Option (Grid 11) := box17503_15_gram548_run16Rows.map Grid.ofRows
private theorem box17503_15_gram548_run16_eq : (box17503_15_gram548_run8.bind (run row17503Orientation.signs 4 0x7451519895a89543)) = box17503_15_gram548_run16 := by decide +kernel

private theorem box17503_15_gram548_run : box17503_15_gram540_right.bind (run row17503Orientation.signs 20 0x7451519895a8954375a154a193814381a941a04153a891a851a887a184a1a381a081408184318031) = box17503_15_gram548_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x7451519895a8954375a154a193814381a941a04153a891a851a887a184a1a381a081408184318031 box17503_15_gram548_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x7451519895a8954375a154a193814381a941a04153a891a8 box17503_15_gram548_run8_eq (box17503_15_gram548_run16_eq))

private def box17503_15_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram548_run16 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram548_left : Option (Grid 11) := box17503_15_gram548_leftRows.map Grid.ofRows
private theorem box17503_15_gram548_left_eq : splitChild? row17503Orientation.signs box17503_15_gram548_run16 0 0 1 10 (96727131219248) false = box17503_15_gram548_left := by decide +kernel

private def box17503_15_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram548_run16 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram548_right : Option (Grid 11) := box17503_15_gram548_rightRows.map Grid.ofRows
private theorem box17503_15_gram548_right_eq : splitChild? row17503Orientation.signs box17503_15_gram548_run16 0 0 1 10 (96727131219248) true = box17503_15_gram548_right := by decide +kernel

private def box17503_15_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram548_left.bind (run row17503Orientation.signs 8 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a25121a0a341a041403154a1438184a174a1))).map Grid.toRows)
private def box17503_15_gram549_run0 : Option (Grid 11) := box17503_15_gram549_run0Rows.map Grid.ofRows
private theorem box17503_15_gram549_run0_eq : (box17503_15_gram548_left.bind (run row17503Orientation.signs 8 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a25121a0a341a041403154a1438184a174a1)) = box17503_15_gram549_run0 := by decide +kernel

private def box17503_15_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram549_run0.bind (run row17503Orientation.signs 8 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a251))).map Grid.toRows)
private def box17503_15_gram549_run8 : Option (Grid 11) := box17503_15_gram549_run8Rows.map Grid.ofRows
private theorem box17503_15_gram549_run8_eq : (box17503_15_gram549_run0.bind (run row17503Orientation.signs 8 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a251)) = box17503_15_gram549_run8 := by decide +kernel

private def box17503_15_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram549_run8.bind (run row17503Orientation.signs 8 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231))).map Grid.toRows)
private def box17503_15_gram549_run16 : Option (Grid 11) := box17503_15_gram549_run16Rows.map Grid.ofRows
private theorem box17503_15_gram549_run16_eq : (box17503_15_gram549_run8.bind (run row17503Orientation.signs 8 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231)) = box17503_15_gram549_run16 := by decide +kernel

private def box17503_15_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram549_run16.bind (run row17503Orientation.signs 7 0xa285823121a0a285823121a03210))).map Grid.toRows)
private def box17503_15_gram549_run24 : Option (Grid 11) := box17503_15_gram549_run24Rows.map Grid.ofRows
private theorem box17503_15_gram549_run24_eq : (box17503_15_gram549_run16.bind (run row17503Orientation.signs 7 0xa285823121a0a285823121a03210)) = box17503_15_gram549_run24 := by decide +kernel

private theorem box17503_15_gram549_run : box17503_15_gram548_left.bind (run row17503Orientation.signs 31 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a25121a0a341a041403154a1438184a174a1) = box17503_15_gram549_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a25121a0a341a041403154a1438184a174a1 box17503_15_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a251 box17503_15_gram549_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231 box17503_15_gram549_run16_eq (box17503_15_gram549_run24_eq)))

private def box17503_15_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram549_run24 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram549_left : Option (Grid 11) := box17503_15_gram549_leftRows.map Grid.ofRows
private theorem box17503_15_gram549_left_eq : splitChild? row17503Orientation.signs box17503_15_gram549_run24 0 0 8 10 (-109005771662428) false = box17503_15_gram549_left := by decide +kernel

private def box17503_15_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram549_run24 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram549_right : Option (Grid 11) := box17503_15_gram549_rightRows.map Grid.ofRows
private theorem box17503_15_gram549_right_eq : splitChild? row17503Orientation.signs box17503_15_gram549_run24 0 0 8 10 (-109005771662428) true = box17503_15_gram549_right := by decide +kernel

private def box17503_15_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram549_left.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a851a850a8a285a381a081823121a03210))).map Grid.toRows)
private def box17503_15_gram550_run0 : Option (Grid 11) := box17503_15_gram550_run0Rows.map Grid.ofRows
private theorem box17503_15_gram550_run0_eq : (box17503_15_gram549_left.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a851a850a8a285a381a081823121a03210)) = box17503_15_gram550_run0 := by decide +kernel

private def box17503_15_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram550_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a8))).map Grid.toRows)
private def box17503_15_gram550_run8 : Option (Grid 11) := box17503_15_gram550_run8Rows.map Grid.ofRows
private theorem box17503_15_gram550_run8_eq : (box17503_15_gram550_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a8)) = box17503_15_gram550_run8 := by decide +kernel

private def box17503_15_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram550_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a13251823121303210))).map Grid.toRows)
private def box17503_15_gram550_run16 : Option (Grid 11) := box17503_15_gram550_run16Rows.map Grid.ofRows
private theorem box17503_15_gram550_run16_eq : (box17503_15_gram550_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a13251823121303210)) = box17503_15_gram550_run16 := by decide +kernel

private def box17503_15_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram550_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210))).map Grid.toRows)
private def box17503_15_gram550_run24 : Option (Grid 11) := box17503_15_gram550_run24Rows.map Grid.ofRows
private theorem box17503_15_gram550_run24_eq : (box17503_15_gram550_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210)) = box17503_15_gram550_run24 := by decide +kernel

private def box17503_15_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram550_run24.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692))).map Grid.toRows)
private def box17503_15_gram550_run32 : Option (Grid 11) := box17503_15_gram550_run32Rows.map Grid.ofRows
private theorem box17503_15_gram550_run32_eq : (box17503_15_gram550_run24.bind (run row17503Orientation.signs 8 0x21766194648272a142a182312130321032a864a7427682a5a285a692)) = box17503_15_gram550_run32 := by decide +kernel

private def box17503_15_gram550_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram550_run32.bind (run row17503Orientation.signs 6 0x21766194648272a142a18231))).map Grid.toRows)
private def box17503_15_gram550_run40 : Option (Grid 11) := box17503_15_gram550_run40Rows.map Grid.ofRows
private theorem box17503_15_gram550_run40_eq : (box17503_15_gram550_run32.bind (run row17503Orientation.signs 6 0x21766194648272a142a18231)) = box17503_15_gram550_run40 := by decide +kernel

private theorem box17503_15_gram550_run : box17503_15_gram549_left.bind (run row17503Orientation.signs 46 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a851a850a8a285a381a081823121a03210) = box17503_15_gram550_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a851a850a8a285a381a081823121a03210 box17503_15_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a8 box17503_15_gram550_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a13251823121303210 box17503_15_gram550_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210 box17503_15_gram550_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194648272a142a182312130321032a864a7427682a5a285a692 box17503_15_gram550_run32_eq (box17503_15_gram550_run40_eq)))))

def box17503_15_gram550 : Tree 11 := .close 46 0x21766194648272a142a182312130321032a864a7427682a5a285a692869292a172a1a2518231a32121303210729682a5a28592a1325182312130321064a93251a94121a05120a21053a891a851a850a8a285a381a081823121a03210
private theorem box17503_15_gram550_checked : box17503_15_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram549_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram550_run (by decide +kernel)

private def box17503_15_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram549_right.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a053a891a851a8a285a381823121a03210))).map Grid.toRows)
private def box17503_15_gram551_run0 : Option (Grid 11) := box17503_15_gram551_run0Rows.map Grid.ofRows
private theorem box17503_15_gram551_run0_eq : (box17503_15_gram549_right.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a053a891a851a8a285a381823121a03210)) = box17503_15_gram551_run0 := by decide +kernel

private def box17503_15_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram551_run0.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a0))).map Grid.toRows)
private def box17503_15_gram551_run8 : Option (Grid 11) := box17503_15_gram551_run8Rows.map Grid.ofRows
private theorem box17503_15_gram551_run8_eq : (box17503_15_gram551_run0.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a0)) = box17503_15_gram551_run8 := by decide +kernel

private def box17503_15_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram551_run8.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a251725132518231213032103251))).map Grid.toRows)
private def box17503_15_gram551_run16 : Option (Grid 11) := box17503_15_gram551_run16Rows.map Grid.ofRows
private theorem box17503_15_gram551_run16_eq : (box17503_15_gram551_run8.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a251725132518231213032103251)) = box17503_15_gram551_run16 := by decide +kernel

private def box17503_15_gram551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram551_run16.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a2859762))).map Grid.toRows)
private def box17503_15_gram551_run24 : Option (Grid 11) := box17503_15_gram551_run24Rows.map Grid.ofRows
private theorem box17503_15_gram551_run24_eq : (box17503_15_gram551_run16.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a2859762)) = box17503_15_gram551_run24 := by decide +kernel

private def box17503_15_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram551_run24.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a14351))).map Grid.toRows)
private def box17503_15_gram551_run32 : Option (Grid 11) := box17503_15_gram551_run32Rows.map Grid.ofRows
private theorem box17503_15_gram551_run32_eq : (box17503_15_gram551_run24.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a14351)) = box17503_15_gram551_run32 := by decide +kernel

private def box17503_15_gram551_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram551_run32.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a7))).map Grid.toRows)
private def box17503_15_gram551_run40 : Option (Grid 11) := box17503_15_gram551_run40Rows.map Grid.ofRows
private theorem box17503_15_gram551_run40_eq : (box17503_15_gram551_run32.bind (run row17503Orientation.signs 8 0x42969276643272a142a1a25132512130321097a864a7)) = box17503_15_gram551_run40 := by decide +kernel

private def box17503_15_gram551_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram551_run40.bind (run row17503Orientation.signs 3 0x429692766432))).map Grid.toRows)
private def box17503_15_gram551_run48 : Option (Grid 11) := box17503_15_gram551_run48Rows.map Grid.ofRows
private theorem box17503_15_gram551_run48_eq : (box17503_15_gram551_run40.bind (run row17503Orientation.signs 3 0x429692766432)) = box17503_15_gram551_run48 := by decide +kernel

private theorem box17503_15_gram551_run : box17503_15_gram549_right.bind (run row17503Orientation.signs 51 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a053a891a851a8a285a381823121a03210) = box17503_15_gram551_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a053a891a851a8a285a381823121a03210 box17503_15_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a0 box17503_15_gram551_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a251725132518231213032103251 box17503_15_gram551_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a2859762 box17503_15_gram551_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a14351 box17503_15_gram551_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x42969276643272a142a1a25132512130321097a864a7 box17503_15_gram551_run40_eq (box17503_15_gram551_run48_eq))))))

def box17503_15_gram551 : Tree 11 := .close 51 0x42969276643272a142a1a25132512130321097a864a74276a28587a3a692637292a172a1435132518231a321213032107296a285976292a1a2517251325182312130321032512130321064a975a154a13251a94121a053a891a851a8a285a381823121a03210
private theorem box17503_15_gram551_checked : box17503_15_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram549_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram551_run (by decide +kernel)

def box17503_15_gram549 : Tree 11 := .split 31 0xa285823121a0a285823121a03210a285823121a0a285823121a0a2858231321021a0a25121a0a251425121a0a25121a0a341a041403154a1438184a174a1 8 10 (-109005771662428) box17503_15_gram550 box17503_15_gram551
private theorem box17503_15_gram549_checked : box17503_15_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram548_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram549_run box17503_15_gram549_left_eq box17503_15_gram549_right_eq box17503_15_gram550_checked box17503_15_gram551_checked

private def box17503_15_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram548_right.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a21091a851a8519891a484a174a1a381a081))).map Grid.toRows)
private def box17503_15_gram552_run0 : Option (Grid 11) := box17503_15_gram552_run0Rows.map Grid.ofRows
private theorem box17503_15_gram552_run0_eq : (box17503_15_gram548_right.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a21091a851a8519891a484a174a1a381a081)) = box17503_15_gram552_run0 := by decide +kernel

private def box17503_15_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram552_run0.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a210))).map Grid.toRows)
private def box17503_15_gram552_run8 : Option (Grid 11) := box17503_15_gram552_run8Rows.map Grid.ofRows
private theorem box17503_15_gram552_run8_eq : (box17503_15_gram552_run0.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a210)) = box17503_15_gram552_run8 := by decide +kernel

private def box17503_15_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram552_run8.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341))).map Grid.toRows)
private def box17503_15_gram552_run16 : Option (Grid 11) := box17503_15_gram552_run16Rows.map Grid.ofRows
private theorem box17503_15_gram552_run16_eq : (box17503_15_gram552_run8.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341)) = box17503_15_gram552_run16 := by decide +kernel

private def box17503_15_gram552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram552_run16.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231))).map Grid.toRows)
private def box17503_15_gram552_run24 : Option (Grid 11) := box17503_15_gram552_run24Rows.map Grid.ofRows
private theorem box17503_15_gram552_run24_eq : (box17503_15_gram552_run16.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231)) = box17503_15_gram552_run24 := by decide +kernel

private def box17503_15_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram552_run24.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251))).map Grid.toRows)
private def box17503_15_gram552_run32 : Option (Grid 11) := box17503_15_gram552_run32Rows.map Grid.ofRows
private theorem box17503_15_gram552_run32_eq : (box17503_15_gram552_run24.bind (run row17503Orientation.signs 8 0x21a0a285823121a03210a285823121a03210a2853251)) = box17503_15_gram552_run32 := by decide +kernel

private def box17503_15_gram552_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram552_run32.bind (run row17503Orientation.signs 3 0x21a0a2858231))).map Grid.toRows)
private def box17503_15_gram552_run40 : Option (Grid 11) := box17503_15_gram552_run40Rows.map Grid.ofRows
private theorem box17503_15_gram552_run40_eq : (box17503_15_gram552_run32.bind (run row17503Orientation.signs 3 0x21a0a2858231)) = box17503_15_gram552_run40 := by decide +kernel

private theorem box17503_15_gram552_run : box17503_15_gram548_right.bind (run row17503Orientation.signs 43 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a21091a851a8519891a484a174a1a381a081) = box17503_15_gram552_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a21091a851a8519891a484a174a1a381a081 box17503_15_gram552_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a210 box17503_15_gram552_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341 box17503_15_gram552_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231 box17503_15_gram552_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21a0a285823121a03210a285823121a03210a2853251 box17503_15_gram552_run32_eq (box17503_15_gram552_run40_eq)))))

private def box17503_15_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram552_run40 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram552_left : Option (Grid 11) := box17503_15_gram552_leftRows.map Grid.ofRows
private theorem box17503_15_gram552_left_eq : splitChild? row17503Orientation.signs box17503_15_gram552_run40 0 0 8 10 (-109005771662428) false = box17503_15_gram552_left := by decide +kernel

private def box17503_15_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram552_run40 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram552_right : Option (Grid 11) := box17503_15_gram552_rightRows.map Grid.ofRows
private theorem box17503_15_gram552_right_eq : splitChild? row17503Orientation.signs box17503_15_gram552_run40 0 0 8 10 (-109005771662428) true = box17503_15_gram552_right := by decide +kernel

private def box17503_15_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram552_left.bind (run row17503Orientation.signs 8 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a941823121a05120a210321091a850a8a381a081))).map Grid.toRows)
private def box17503_15_gram553_run0 : Option (Grid 11) := box17503_15_gram553_run0Rows.map Grid.ofRows
private theorem box17503_15_gram553_run0_eq : (box17503_15_gram552_left.bind (run row17503Orientation.signs 8 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a941823121a05120a210321091a850a8a381a081)) = box17503_15_gram553_run0 := by decide +kernel

private def box17503_15_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram553_run0.bind (run row17503Orientation.signs 8 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a9418231))).map Grid.toRows)
private def box17503_15_gram553_run8 : Option (Grid 11) := box17503_15_gram553_run8Rows.map Grid.ofRows
private theorem box17503_15_gram553_run8_eq : (box17503_15_gram553_run0.bind (run row17503Orientation.signs 8 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a9418231)) = box17503_15_gram553_run8 := by decide +kernel

private def box17503_15_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram553_run8.bind (run row17503Orientation.signs 8 0x2176619464926482643292a172a142a1a25182313280))).map Grid.toRows)
private def box17503_15_gram553_run16 : Option (Grid 11) := box17503_15_gram553_run16Rows.map Grid.ofRows
private theorem box17503_15_gram553_run16_eq : (box17503_15_gram553_run8.bind (run row17503Orientation.signs 8 0x2176619464926482643292a172a142a1a25182313280)) = box17503_15_gram553_run16 := by decide +kernel

private def box17503_15_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram553_run16.bind (run row17503Orientation.signs 3 0x217661946492))).map Grid.toRows)
private def box17503_15_gram553_run24 : Option (Grid 11) := box17503_15_gram553_run24Rows.map Grid.ofRows
private theorem box17503_15_gram553_run24_eq : (box17503_15_gram553_run16.bind (run row17503Orientation.signs 3 0x217661946492)) = box17503_15_gram553_run24 := by decide +kernel

private theorem box17503_15_gram553_run : box17503_15_gram552_left.bind (run row17503Orientation.signs 27 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a941823121a05120a210321091a850a8a381a081) = box17503_15_gram553_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a941823121a05120a210321091a850a8a381a081 box17503_15_gram553_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a9418231 box17503_15_gram553_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619464926482643292a172a142a1a25182313280 box17503_15_gram553_run16_eq (box17503_15_gram553_run24_eq)))

def box17503_15_gram553 : Tree 11 := .close 27 0x2176619464926482643292a172a142a1a251823132802130321064a932a882a5a285a941823121a05120a210321091a850a8a381a081
private theorem box17503_15_gram553_checked : box17503_15_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram552_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram553_run (by decide +kernel)

private def box17503_15_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram552_right.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a095a853a891a851a8a285a38182313210))).map Grid.toRows)
private def box17503_15_gram554_run0 : Option (Grid 11) := box17503_15_gram554_run0Rows.map Grid.ofRows
private theorem box17503_15_gram554_run0_eq : (box17503_15_gram552_right.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a095a853a891a851a8a285a38182313210)) = box17503_15_gram554_run0 := by decide +kernel

private def box17503_15_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram554_run0.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a0))).map Grid.toRows)
private def box17503_15_gram554_run8 : Option (Grid 11) := box17503_15_gram554_run8Rows.map Grid.ofRows
private theorem box17503_15_gram554_run8_eq : (box17503_15_gram554_run0.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a0)) = box17503_15_gram554_run8 := by decide +kernel

private def box17503_15_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram554_run8.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a13251))).map Grid.toRows)
private def box17503_15_gram554_run16 : Option (Grid 11) := box17503_15_gram554_run16Rows.map Grid.ofRows
private theorem box17503_15_gram554_run16_eq : (box17503_15_gram554_run8.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a13251)) = box17503_15_gram554_run16 := by decide +kernel

private def box17503_15_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram554_run16.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a251))).map Grid.toRows)
private def box17503_15_gram554_run24 : Option (Grid 11) := box17503_15_gram554_run24Rows.map Grid.ofRows
private theorem box17503_15_gram554_run24_eq : (box17503_15_gram554_run16.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a251)) = box17503_15_gram554_run24 := by decide +kernel

private def box17503_15_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram554_run24.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a9))).map Grid.toRows)
private def box17503_15_gram554_run32 : Option (Grid 11) := box17503_15_gram554_run32Rows.map Grid.ofRows
private theorem box17503_15_gram554_run32_eq : (box17503_15_gram554_run24.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a9)) = box17503_15_gram554_run32 := by decide +kernel

private def box17503_15_gram554_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram554_run32.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276))).map Grid.toRows)
private def box17503_15_gram554_run40 : Option (Grid 11) := box17503_15_gram554_run40Rows.map Grid.ofRows
private theorem box17503_15_gram554_run40_eq : (box17503_15_gram554_run32.bind (run row17503Orientation.signs 8 0x21766194643272a142a1a2412130321032a84276)) = box17503_15_gram554_run40 := by decide +kernel

private def box17503_15_gram554_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram554_run40.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_15_gram554_run48 : Option (Grid 11) := box17503_15_gram554_run48Rows.map Grid.ofRows
private theorem box17503_15_gram554_run48_eq : (box17503_15_gram554_run40.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_15_gram554_run48 := by decide +kernel

private theorem box17503_15_gram554_run : box17503_15_gram552_right.bind (run row17503Orientation.signs 50 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a095a853a891a851a8a285a38182313210) = box17503_15_gram554_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a095a853a891a851a8a285a38182313210 box17503_15_gram554_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a0 box17503_15_gram554_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a13251 box17503_15_gram554_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a251 box17503_15_gram554_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a9 box17503_15_gram554_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x21766194643272a142a1a2412130321032a84276 box17503_15_gram554_run40_eq (box17503_15_gram554_run48_eq))))))

def box17503_15_gram554 : Tree 11 := .close 50 0x21766194643272a142a1a2412130321032a84276a285637272a18231a3212130321082a932a8729682a5a285976292a172a1a2518231a321213032107296a28592a1325182312130321064a951983251a94121a095a853a891a851a8a285a38182313210
private theorem box17503_15_gram554_checked : box17503_15_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram552_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram554_run (by decide +kernel)

def box17503_15_gram552 : Tree 11 := .split 43 0x21a0a285823121a03210a285823121a03210a2853251823121a03210a285823121a0a2858231321021a0a25121a053a851984251a341a041403195a854a14381a94121a0a21091a851a8519891a484a174a1a381a081 8 10 (-109005771662428) box17503_15_gram553 box17503_15_gram554
private theorem box17503_15_gram552_checked : box17503_15_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram548_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram552_run box17503_15_gram552_left_eq box17503_15_gram552_right_eq box17503_15_gram553_checked box17503_15_gram554_checked

def box17503_15_gram548 : Tree 11 := .split 20 0x7451519895a8954375a154a193814381a941a04153a891a851a887a184a1a381a081408184318031 1 10 (96727131219248) box17503_15_gram549 box17503_15_gram552
private theorem box17503_15_gram548_checked : box17503_15_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram540_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram548_run box17503_15_gram548_left_eq box17503_15_gram548_right_eq box17503_15_gram549_checked box17503_15_gram552_checked

def box17503_15_gram540 : Tree 11 := .split 1 0x91a8 1 8 (189161105121101) box17503_15_gram541 box17503_15_gram548
theorem box17503_15_gram540_checked : box17503_15_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram530_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram540_run box17503_15_gram540_left_eq box17503_15_gram540_right_eq box17503_15_gram541_checked box17503_15_gram548_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
