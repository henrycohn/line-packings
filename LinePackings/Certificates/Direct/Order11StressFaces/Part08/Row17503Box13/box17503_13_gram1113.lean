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
private def box17503_13_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1103_right.bind (run row17503Orientation.signs 2 0x75a891a8))).map Grid.toRows)
private def box17503_13_gram1113_run0 : Option (Grid 11) := box17503_13_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1113_run0_eq : (box17503_13_gram1103_right.bind (run row17503Orientation.signs 2 0x75a891a8)) = box17503_13_gram1113_run0 := by decide +kernel

private theorem box17503_13_gram1113_run : box17503_13_gram1103_right.bind (run row17503Orientation.signs 2 0x75a891a8) = box17503_13_gram1113_run0 :=
  box17503_13_gram1113_run0_eq

private def box17503_13_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1113_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1113_left : Option (Grid 11) := box17503_13_gram1113_leftRows.map Grid.ofRows
private theorem box17503_13_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1113_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1113_left := by decide +kernel

private def box17503_13_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1113_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1113_right : Option (Grid 11) := box17503_13_gram1113_rightRows.map Grid.ofRows
private theorem box17503_13_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1113_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1113_right := by decide +kernel

private def box17503_13_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1113_left.bind (run row17503Orientation.signs 2 0x84a1a941))).map Grid.toRows)
private def box17503_13_gram1114_run0 : Option (Grid 11) := box17503_13_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1114_run0_eq : (box17503_13_gram1113_left.bind (run row17503Orientation.signs 2 0x84a1a941)) = box17503_13_gram1114_run0 := by decide +kernel

private theorem box17503_13_gram1114_run : box17503_13_gram1113_left.bind (run row17503Orientation.signs 2 0x84a1a941) = box17503_13_gram1114_run0 :=
  box17503_13_gram1114_run0_eq

private def box17503_13_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1114_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1114_left : Option (Grid 11) := box17503_13_gram1114_leftRows.map Grid.ofRows
private theorem box17503_13_gram1114_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1114_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1114_left := by decide +kernel

private def box17503_13_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1114_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1114_right : Option (Grid 11) := box17503_13_gram1114_rightRows.map Grid.ofRows
private theorem box17503_13_gram1114_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1114_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1114_right := by decide +kernel

private def box17503_13_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1114_left.bind (run row17503Orientation.signs 8 0x5198745195a8954375a154a153a851a8a381938143818031))).map Grid.toRows)
private def box17503_13_gram1115_run0 : Option (Grid 11) := box17503_13_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1115_run0_eq : (box17503_13_gram1114_left.bind (run row17503Orientation.signs 8 0x5198745195a8954375a154a153a851a8a381938143818031)) = box17503_13_gram1115_run0 := by decide +kernel

private def box17503_13_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1115_run0.bind (run row17503Orientation.signs 4 0x5198745195a89543))).map Grid.toRows)
private def box17503_13_gram1115_run8 : Option (Grid 11) := box17503_13_gram1115_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1115_run8_eq : (box17503_13_gram1115_run0.bind (run row17503Orientation.signs 4 0x5198745195a89543)) = box17503_13_gram1115_run8 := by decide +kernel

private theorem box17503_13_gram1115_run : box17503_13_gram1114_left.bind (run row17503Orientation.signs 12 0x5198745195a8954375a154a153a851a8a381938143818031) = box17503_13_gram1115_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x5198745195a8954375a154a153a851a8a381938143818031 box17503_13_gram1115_run0_eq (box17503_13_gram1115_run8_eq)

private def box17503_13_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1115_run8 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1115_left : Option (Grid 11) := box17503_13_gram1115_leftRows.map Grid.ofRows
private theorem box17503_13_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1115_run8 0 0 8 10 (-107402298732383) false = box17503_13_gram1115_left := by decide +kernel

private def box17503_13_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1115_run8 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1115_right : Option (Grid 11) := box17503_13_gram1115_rightRows.map Grid.ofRows
private theorem box17503_13_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1115_run8 0 0 8 10 (-107402298732383) true = box17503_13_gram1115_right := by decide +kernel

private def box17503_13_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1115_left.bind (run row17503Orientation.signs 8 0xa25121505043a0414031438153a891a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1116_run0 : Option (Grid 11) := box17503_13_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1116_run0_eq : (box17503_13_gram1115_left.bind (run row17503Orientation.signs 8 0xa25121505043a0414031438153a891a851a884a140a1a381a081)) = box17503_13_gram1116_run0 := by decide +kernel

private def box17503_13_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1116_run0.bind (run row17503Orientation.signs 5 0xa25121505043a0414031))).map Grid.toRows)
private def box17503_13_gram1116_run8 : Option (Grid 11) := box17503_13_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1116_run8_eq : (box17503_13_gram1116_run0.bind (run row17503Orientation.signs 5 0xa25121505043a0414031)) = box17503_13_gram1116_run8 := by decide +kernel

private theorem box17503_13_gram1116_run : box17503_13_gram1115_left.bind (run row17503Orientation.signs 13 0xa25121505043a0414031438153a891a851a884a140a1a381a081) = box17503_13_gram1116_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121505043a0414031438153a891a851a884a140a1a381a081 box17503_13_gram1116_run0_eq (box17503_13_gram1116_run8_eq)

private def box17503_13_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1116_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1116_left : Option (Grid 11) := box17503_13_gram1116_leftRows.map Grid.ofRows
private theorem box17503_13_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1116_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1116_left := by decide +kernel

private def box17503_13_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1116_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1116_right : Option (Grid 11) := box17503_13_gram1116_rightRows.map Grid.ofRows
private theorem box17503_13_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1116_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1116_right := by decide +kernel

private def box17503_13_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1116_left.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a053a851a897a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_13_gram1117_run0 : Option (Grid 11) := box17503_13_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1117_run0_eq : (box17503_13_gram1116_left.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a053a851a897a1a381a081a251a94121a0)) = box17503_13_gram1117_run0 := by decide +kernel

private def box17503_13_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1117_run0.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a0))).map Grid.toRows)
private def box17503_13_gram1117_run8 : Option (Grid 11) := box17503_13_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1117_run8_eq : (box17503_13_gram1117_run0.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a0)) = box17503_13_gram1117_run8 := by decide +kernel

private def box17503_13_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1117_run8.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a25172513251213061203210729692a14351))).map Grid.toRows)
private def box17503_13_gram1117_run16 : Option (Grid 11) := box17503_13_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1117_run16_eq : (box17503_13_gram1117_run8.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a25172513251213061203210729692a14351)) = box17503_13_gram1117_run16 := by decide +kernel

private def box17503_13_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1117_run16.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a251))).map Grid.toRows)
private def box17503_13_gram1117_run24 : Option (Grid 11) := box17503_13_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1117_run24_eq : (box17503_13_gram1117_run16.bind (run row17503Orientation.signs 8 0x32102176619464536592637292a1a251)) = box17503_13_gram1117_run24 := by decide +kernel

private theorem box17503_13_gram1117_run : box17503_13_gram1116_left.bind (run row17503Orientation.signs 32 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a053a851a897a1a381a081a251a94121a0) = box17503_13_gram1117_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a053a851a897a1a381a081a251a94121a0 box17503_13_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a0 box17503_13_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x32102176619464536592637292a1a25172513251213061203210729692a14351 box17503_13_gram1117_run16_eq (box17503_13_gram1117_run24_eq)))

def box17503_13_gram1117 : Tree 11 := .close 32 0x32102176619464536592637292a1a25172513251213061203210729692a14351a25132512130321075a154a1325121a053a851a897a1a381a081a251a94121a0
private theorem box17503_13_gram1117_checked : box17503_13_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1116_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1117_run (by decide +kernel)

private def box17503_13_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1116_right.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a8519891a4718387a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1118_run0 : Option (Grid 11) := box17503_13_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run0_eq : (box17503_13_gram1116_right.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a8519891a4718387a184a154a140a1a381a081)) = box17503_13_gram1118_run0 := by decide +kernel

private def box17503_13_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run0.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a85198))).map Grid.toRows)
private def box17503_13_gram1118_run8 : Option (Grid 11) := box17503_13_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run8_eq : (box17503_13_gram1118_run0.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a85198)) = box17503_13_gram1118_run8 := by decide +kernel

private def box17503_13_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run8.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351))).map Grid.toRows)
private def box17503_13_gram1118_run16 : Option (Grid 11) := box17503_13_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run16_eq : (box17503_13_gram1118_run8.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351)) = box17503_13_gram1118_run16 := by decide +kernel

private def box17503_13_gram1118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run16.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a0414031))).map Grid.toRows)
private def box17503_13_gram1118_run24 : Option (Grid 11) := box17503_13_gram1118_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run24_eq : (box17503_13_gram1118_run16.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a0414031)) = box17503_13_gram1118_run24 := by decide +kernel

private def box17503_13_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run24.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a03210))).map Grid.toRows)
private def box17503_13_gram1118_run32 : Option (Grid 11) := box17503_13_gram1118_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run32_eq : (box17503_13_gram1118_run24.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a03210)) = box17503_13_gram1118_run32 := by decide +kernel

private def box17503_13_gram1118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run32.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a0428032104296))).map Grid.toRows)
private def box17503_13_gram1118_run40 : Option (Grid 11) := box17503_13_gram1118_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run40_eq : (box17503_13_gram1118_run32.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a0428032104296)) = box17503_13_gram1118_run40 := by decide +kernel

private def box17503_13_gram1118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run40.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130))).map Grid.toRows)
private def box17503_13_gram1118_run48 : Option (Grid 11) := box17503_13_gram1118_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run48_eq : (box17503_13_gram1118_run40.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130)) = box17503_13_gram1118_run48 := by decide +kernel

private def box17503_13_gram1118_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run48.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a241213032104276726172513251))).map Grid.toRows)
private def box17503_13_gram1118_run56 : Option (Grid 11) := box17503_13_gram1118_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run56_eq : (box17503_13_gram1118_run48.bind (run row17503Orientation.signs 8 0xa085a052a0425042a251a241213032104276726172513251)) = box17503_13_gram1118_run56 := by decide +kernel

private def box17503_13_gram1118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1118_run56.bind (run row17503Orientation.signs 4 0xa085a052a0425042))).map Grid.toRows)
private def box17503_13_gram1118_run64 : Option (Grid 11) := box17503_13_gram1118_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1118_run64_eq : (box17503_13_gram1118_run56.bind (run row17503Orientation.signs 4 0xa085a052a0425042)) = box17503_13_gram1118_run64 := by decide +kernel

private theorem box17503_13_gram1118_run : box17503_13_gram1116_right.bind (run row17503Orientation.signs 68 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a8519891a4718387a184a154a140a1a381a081) = box17503_13_gram1118_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a8519891a4718387a184a154a140a1a381a081 box17503_13_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 52 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a85198 box17503_13_gram1118_run8_eq (run_from_eq row17503Orientation.signs 8 44 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351 box17503_13_gram1118_run16_eq (run_from_eq row17503Orientation.signs 8 36 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a0414031 box17503_13_gram1118_run24_eq (run_from_eq row17503Orientation.signs 8 28 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a03210 box17503_13_gram1118_run32_eq (run_from_eq row17503Orientation.signs 8 20 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a0428032104296 box17503_13_gram1118_run40_eq (run_from_eq row17503Orientation.signs 8 12 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130 box17503_13_gram1118_run48_eq (run_from_eq row17503Orientation.signs 8 4 0xa085a052a0425042a251a241213032104276726172513251 box17503_13_gram1118_run56_eq (box17503_13_gram1118_run64_eq))))))))

def box17503_13_gram1118 : Tree 11 := .close 68 0xa085a052a0425042a251a2412130321042767261725132512130612032107296605292a132512130321032a8a285824321a04280321042964253504392a142a16571a25121a032108295619492a14351a2514251a041403121a064a995a897a175a174a154a14351a251a94121a053a891a861a851a8519891a4718387a184a154a140a1a381a081
private theorem box17503_13_gram1118_checked : box17503_13_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1116_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1118_run (by decide +kernel)

def box17503_13_gram1116 : Tree 11 := .split 13 0xa25121505043a0414031438153a891a851a884a140a1a381a081 1 10 (107402298732381) box17503_13_gram1117 box17503_13_gram1118
private theorem box17503_13_gram1116_checked : box17503_13_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1115_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1116_run box17503_13_gram1116_left_eq box17503_13_gram1116_right_eq box17503_13_gram1117_checked box17503_13_gram1118_checked

private def box17503_13_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1115_right.bind (run row17503Orientation.signs 3 0xa041403151a8))).map Grid.toRows)
private def box17503_13_gram1119_run0 : Option (Grid 11) := box17503_13_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1119_run0_eq : (box17503_13_gram1115_right.bind (run row17503Orientation.signs 3 0xa041403151a8)) = box17503_13_gram1119_run0 := by decide +kernel

private theorem box17503_13_gram1119_run : box17503_13_gram1115_right.bind (run row17503Orientation.signs 3 0xa041403151a8) = box17503_13_gram1119_run0 :=
  box17503_13_gram1119_run0_eq

private def box17503_13_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1119_run0 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1119_left : Option (Grid 11) := box17503_13_gram1119_leftRows.map Grid.ofRows
private theorem box17503_13_gram1119_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1119_run0 0 0 1 10 (107402298732381) false = box17503_13_gram1119_left := by decide +kernel

private def box17503_13_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1119_run0 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1119_right : Option (Grid 11) := box17503_13_gram1119_rightRows.map Grid.ofRows
private theorem box17503_13_gram1119_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1119_run0 0 0 1 10 (107402298732381) true = box17503_13_gram1119_right := by decide +kernel

private def box17503_13_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1119_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a851a850a887a384a1a381a081a251a941))).map Grid.toRows)
private def box17503_13_gram1120_run0 : Option (Grid 11) := box17503_13_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1120_run0_eq : (box17503_13_gram1119_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a851a850a887a384a1a381a081a251a941)) = box17503_13_gram1120_run0 := by decide +kernel

private def box17503_13_gram1120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1120_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a8))).map Grid.toRows)
private def box17503_13_gram1120_run8 : Option (Grid 11) := box17503_13_gram1120_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1120_run8_eq : (box17503_13_gram1120_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a8)) = box17503_13_gram1120_run8 := by decide +kernel

private def box17503_13_gram1120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1120_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210))).map Grid.toRows)
private def box17503_13_gram1120_run16 : Option (Grid 11) := box17503_13_gram1120_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1120_run16_eq : (box17503_13_gram1120_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210)) = box17503_13_gram1120_run16 := by decide +kernel

private def box17503_13_gram1120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1120_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a1))).map Grid.toRows)
private def box17503_13_gram1120_run24 : Option (Grid 11) := box17503_13_gram1120_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1120_run24_eq : (box17503_13_gram1120_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a1)) = box17503_13_gram1120_run24 := by decide +kernel

private def box17503_13_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1120_run24.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251))).map Grid.toRows)
private def box17503_13_gram1120_run32 : Option (Grid 11) := box17503_13_gram1120_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1120_run32_eq : (box17503_13_gram1120_run24.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251)) = box17503_13_gram1120_run32 := by decide +kernel

private def box17503_13_gram1120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1120_run32.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_13_gram1120_run40 : Option (Grid 11) := box17503_13_gram1120_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1120_run40_eq : (box17503_13_gram1120_run32.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_13_gram1120_run40 := by decide +kernel

private theorem box17503_13_gram1120_run : box17503_13_gram1119_left.bind (run row17503Orientation.signs 42 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a851a850a887a384a1a381a081a251a941) = box17503_13_gram1120_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a851a850a887a384a1a381a081a251a941 box17503_13_gram1120_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a8 box17503_13_gram1120_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210 box17503_13_gram1120_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a1 box17503_13_gram1120_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x21766194645391a26592637292a1a25172513251 box17503_13_gram1120_run32_eq (box17503_13_gram1120_run40_eq)))))

def box17503_13_gram1120 : Tree 11 := .close 42 0x21766194645391a26592637292a1a25172513251213061203210729692767183605297a187a175a192a1a2517251325121303210718387a175a154a14381325121a053a851a850a887a384a1a381a081a251a941
private theorem box17503_13_gram1120_checked : box17503_13_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1119_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1120_run (by decide +kernel)

private def box17503_13_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1119_right.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a053a891a851a891a475a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram1121_run0 : Option (Grid 11) := box17503_13_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1121_run0_eq : (box17503_13_gram1119_right.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a053a891a851a891a475a1a381a081a251)) = box17503_13_gram1121_run0 := by decide +kernel

private def box17503_13_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1121_run0.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a0))).map Grid.toRows)
private def box17503_13_gram1121_run8 : Option (Grid 11) := box17503_13_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1121_run8_eq : (box17503_13_gram1121_run0.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a0)) = box17503_13_gram1121_run8 := by decide +kernel

private def box17503_13_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1121_run8.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a2513251))).map Grid.toRows)
private def box17503_13_gram1121_run16 : Option (Grid 11) := box17503_13_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1121_run16_eq : (box17503_13_gram1121_run8.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a2513251)) = box17503_13_gram1121_run16 := by decide +kernel

private def box17503_13_gram1121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1121_run16.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a2517251425132518231))).map Grid.toRows)
private def box17503_13_gram1121_run24 : Option (Grid 11) := box17503_13_gram1121_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1121_run24_eq : (box17503_13_gram1121_run16.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a2517251425132518231)) = box17503_13_gram1121_run24 := by decide +kernel

private def box17503_13_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1121_run24.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a6928692))).map Grid.toRows)
private def box17503_13_gram1121_run32 : Option (Grid 11) := box17503_13_gram1121_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1121_run32_eq : (box17503_13_gram1121_run24.bind (run row17503Orientation.signs 8 0x217661946482823121306120321082a964a74276a285a6928692)) = box17503_13_gram1121_run32 := by decide +kernel

private def box17503_13_gram1121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1121_run32.bind (run row17503Orientation.signs 5 0x21766194648282312130))).map Grid.toRows)
private def box17503_13_gram1121_run40 : Option (Grid 11) := box17503_13_gram1121_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1121_run40_eq : (box17503_13_gram1121_run32.bind (run row17503Orientation.signs 5 0x21766194648282312130)) = box17503_13_gram1121_run40 := by decide +kernel

private theorem box17503_13_gram1121_run : box17503_13_gram1119_right.bind (run row17503Orientation.signs 45 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a053a891a851a891a475a1a381a081a251) = box17503_13_gram1121_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a053a891a851a891a475a1a381a081a251 box17503_13_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a0 box17503_13_gram1121_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a2513251 box17503_13_gram1121_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a2517251425132518231 box17503_13_gram1121_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x217661946482823121306120321082a964a74276a285a6928692 box17503_13_gram1121_run32_eq (box17503_13_gram1121_run40_eq)))))

def box17503_13_gram1121 : Tree 11 := .close 45 0x217661946482823121306120321082a964a74276a285a692869274a192a142a1a25172514251325182312130321072968295605292a1a25132512130321064a995a83251a941503121a053a891a851a891a475a1a381a081a251
private theorem box17503_13_gram1121_checked : box17503_13_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1119_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1121_run (by decide +kernel)

def box17503_13_gram1119 : Tree 11 := .split 3 0xa041403151a8 1 10 (107402298732381) box17503_13_gram1120 box17503_13_gram1121
private theorem box17503_13_gram1119_checked : box17503_13_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1115_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1119_run box17503_13_gram1119_left_eq box17503_13_gram1119_right_eq box17503_13_gram1120_checked box17503_13_gram1121_checked

def box17503_13_gram1115 : Tree 11 := .split 12 0x5198745195a8954375a154a153a851a8a381938143818031 8 10 (-107402298732383) box17503_13_gram1116 box17503_13_gram1119
private theorem box17503_13_gram1115_checked : box17503_13_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1114_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1115_run box17503_13_gram1115_left_eq box17503_13_gram1115_right_eq box17503_13_gram1116_checked box17503_13_gram1119_checked

private def box17503_13_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1114_right.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198954354a193814381a21053a891a851a8748387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1122_run0 : Option (Grid 11) := box17503_13_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1122_run0_eq : (box17503_13_gram1114_right.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198954354a193814381a21053a891a851a8748387a184a1a3814381a08184318031)) = box17503_13_gram1122_run0 := by decide +kernel

private def box17503_13_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1122_run0.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198954354a193814381a21053a891a851a8))).map Grid.toRows)
private def box17503_13_gram1122_run8 : Option (Grid 11) := box17503_13_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1122_run8_eq : (box17503_13_gram1122_run0.bind (run row17503Orientation.signs 8 0xa25121a0a04140315198954354a193814381a21053a891a851a8)) = box17503_13_gram1122_run8 := by decide +kernel

private def box17503_13_gram1122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1122_run8.bind (run row17503Orientation.signs 5 0xa25121a0a04140315198))).map Grid.toRows)
private def box17503_13_gram1122_run16 : Option (Grid 11) := box17503_13_gram1122_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1122_run16_eq : (box17503_13_gram1122_run8.bind (run row17503Orientation.signs 5 0xa25121a0a04140315198)) = box17503_13_gram1122_run16 := by decide +kernel

private theorem box17503_13_gram1122_run : box17503_13_gram1114_right.bind (run row17503Orientation.signs 21 0xa25121a0a04140315198954354a193814381a21053a891a851a8748387a184a1a3814381a08184318031) = box17503_13_gram1122_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa25121a0a04140315198954354a193814381a21053a891a851a8748387a184a1a3814381a08184318031 box17503_13_gram1122_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a04140315198954354a193814381a21053a891a851a8 box17503_13_gram1122_run8_eq (box17503_13_gram1122_run16_eq))

private def box17503_13_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1122_run16 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1122_left : Option (Grid 11) := box17503_13_gram1122_leftRows.map Grid.ofRows
private theorem box17503_13_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1122_run16 0 0 8 10 (-107402298732383) false = box17503_13_gram1122_left := by decide +kernel

private def box17503_13_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1122_run16 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1122_right : Option (Grid 11) := box17503_13_gram1122_rightRows.map Grid.ofRows
private theorem box17503_13_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1122_run16 0 0 8 10 (-107402298732383) true = box17503_13_gram1122_right := by decide +kernel

private def box17503_13_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1122_left.bind (run row17503Orientation.signs 8 0x8132823132802130321032a8a28582312130321032a882a5a25121a0a210a381a081))).map Grid.toRows)
private def box17503_13_gram1123_run0 : Option (Grid 11) := box17503_13_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1123_run0_eq : (box17503_13_gram1122_left.bind (run row17503Orientation.signs 8 0x8132823132802130321032a8a28582312130321032a882a5a25121a0a210a381a081)) = box17503_13_gram1123_run0 := by decide +kernel

private def box17503_13_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1123_run0.bind (run row17503Orientation.signs 8 0x8132823132802130321032a8a28582312130))).map Grid.toRows)
private def box17503_13_gram1123_run8 : Option (Grid 11) := box17503_13_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1123_run8_eq : (box17503_13_gram1123_run0.bind (run row17503Orientation.signs 8 0x8132823132802130321032a8a28582312130)) = box17503_13_gram1123_run8 := by decide +kernel

private def box17503_13_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1123_run8.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_13_gram1123_run16 : Option (Grid 11) := box17503_13_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1123_run16_eq : (box17503_13_gram1123_run8.bind (run row17503Orientation.signs 1 0x8132)) = box17503_13_gram1123_run16 := by decide +kernel

private theorem box17503_13_gram1123_run : box17503_13_gram1122_left.bind (run row17503Orientation.signs 17 0x8132823132802130321032a8a28582312130321032a882a5a25121a0a210a381a081) = box17503_13_gram1123_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8132823132802130321032a8a28582312130321032a882a5a25121a0a210a381a081 box17503_13_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8132823132802130321032a8a28582312130 box17503_13_gram1123_run8_eq (box17503_13_gram1123_run16_eq))

def box17503_13_gram1123 : Tree 11 := .close 17 0x8132823132802130321032a8a28582312130321032a882a5a25121a0a210a381a081
private theorem box17503_13_gram1123_checked : box17503_13_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1122_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1123_run (by decide +kernel)

private def box17503_13_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1122_right.bind (run row17503Orientation.signs 7 0xa25121a0321091a851a8a25121a0))).map Grid.toRows)
private def box17503_13_gram1124_run0 : Option (Grid 11) := box17503_13_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1124_run0_eq : (box17503_13_gram1122_right.bind (run row17503Orientation.signs 7 0xa25121a0321091a851a8a25121a0)) = box17503_13_gram1124_run0 := by decide +kernel

private theorem box17503_13_gram1124_run : box17503_13_gram1122_right.bind (run row17503Orientation.signs 7 0xa25121a0321091a851a8a25121a0) = box17503_13_gram1124_run0 :=
  box17503_13_gram1124_run0_eq

private def box17503_13_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1124_run0 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1124_left : Option (Grid 11) := box17503_13_gram1124_leftRows.map Grid.ofRows
private theorem box17503_13_gram1124_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1124_run0 0 0 1 10 (107402298732381) false = box17503_13_gram1124_left := by decide +kernel

private def box17503_13_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1124_run0 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1124_right : Option (Grid 11) := box17503_13_gram1124_rightRows.map Grid.ofRows
private theorem box17503_13_gram1124_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1124_run0 0 0 1 10 (107402298732381) true = box17503_13_gram1124_right := by decide +kernel

private def box17503_13_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1124_left.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1a381a2514251a941a341a04121a0a210))).map Grid.toRows)
private def box17503_13_gram1125_run0 : Option (Grid 11) := box17503_13_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1125_run0_eq : (box17503_13_gram1124_left.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1a381a2514251a941a341a04121a0a210)) = box17503_13_gram1125_run0 := by decide +kernel

private def box17503_13_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1125_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1))).map Grid.toRows)
private def box17503_13_gram1125_run8 : Option (Grid 11) := box17503_13_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1125_run8_eq : (box17503_13_gram1125_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1)) = box17503_13_gram1125_run8 := by decide +kernel

private def box17503_13_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1125_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a2513251823121303210))).map Grid.toRows)
private def box17503_13_gram1125_run16 : Option (Grid 11) := box17503_13_gram1125_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1125_run16_eq : (box17503_13_gram1125_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a2513251823121303210)) = box17503_13_gram1125_run16 := by decide +kernel

private def box17503_13_gram1125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1125_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a321213061203210))).map Grid.toRows)
private def box17503_13_gram1125_run24 : Option (Grid 11) := box17503_13_gram1125_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1125_run24_eq : (box17503_13_gram1125_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a84276a28572a172618231a321213061203210)) = box17503_13_gram1125_run24 := by decide +kernel

private def box17503_13_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1125_run24.bind (run row17503Orientation.signs 5 0xa4212130321032a84276))).map Grid.toRows)
private def box17503_13_gram1125_run32 : Option (Grid 11) := box17503_13_gram1125_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1125_run32_eq : (box17503_13_gram1125_run24.bind (run row17503Orientation.signs 5 0xa4212130321032a84276)) = box17503_13_gram1125_run32 := by decide +kernel

private theorem box17503_13_gram1125_run : box17503_13_gram1124_left.bind (run row17503Orientation.signs 37 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1a381a2514251a941a341a04121a0a210) = box17503_13_gram1125_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1a381a2514251a941a341a04121a0a210 box17503_13_gram1125_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1 box17503_13_gram1125_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a2513251823121303210 box17503_13_gram1125_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa4212130321032a84276a28572a172618231a321213061203210 box17503_13_gram1125_run24_eq (box17503_13_gram1125_run32_eq))))

def box17503_13_gram1125 : Tree 11 := .close 37 0xa4212130321032a84276a28572a172618231a3212130612032107296a28592a1a25132518231213032106194325121a064a953a851a882a574a1a381a2514251a941a341a04121a0a210
private theorem box17503_13_gram1125_checked : box17503_13_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1124_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1125_run (by decide +kernel)

private def box17503_13_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1124_right.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8519891a484a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1126_run0 : Option (Grid 11) := box17503_13_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1126_run0_eq : (box17503_13_gram1124_right.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8519891a484a154a140a1a381a081a941)) = box17503_13_gram1126_run0 := by decide +kernel

private def box17503_13_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1126_run0.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8))).map Grid.toRows)
private def box17503_13_gram1126_run8 : Option (Grid 11) := box17503_13_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1126_run8_eq : (box17503_13_gram1126_run0.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8)) = box17503_13_gram1126_run8 := by decide +kernel

private def box17503_13_gram1126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1126_run8.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a941))).map Grid.toRows)
private def box17503_13_gram1126_run16 : Option (Grid 11) := box17503_13_gram1126_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1126_run16_eq : (box17503_13_gram1126_run8.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a941)) = box17503_13_gram1126_run16 := by decide +kernel

private def box17503_13_gram1126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1126_run16.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a5))).map Grid.toRows)
private def box17503_13_gram1126_run24 : Option (Grid 11) := box17503_13_gram1126_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1126_run24_eq : (box17503_13_gram1126_run16.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a5)) = box17503_13_gram1126_run24 := by decide +kernel

private def box17503_13_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1126_run24.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a25182314031))).map Grid.toRows)
private def box17503_13_gram1126_run32 : Option (Grid 11) := box17503_13_gram1126_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1126_run32_eq : (box17503_13_gram1126_run24.bind (run row17503Orientation.signs 8 0x8064869264826082846286526432603292a142a1a25182314031)) = box17503_13_gram1126_run32 := by decide +kernel

private def box17503_13_gram1126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1126_run32.bind (run row17503Orientation.signs 5 0x80648692648260828462))).map Grid.toRows)
private def box17503_13_gram1126_run40 : Option (Grid 11) := box17503_13_gram1126_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1126_run40_eq : (box17503_13_gram1126_run32.bind (run row17503Orientation.signs 5 0x80648692648260828462)) = box17503_13_gram1126_run40 := by decide +kernel

private theorem box17503_13_gram1126_run : box17503_13_gram1124_right.bind (run row17503Orientation.signs 45 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8519891a484a154a140a1a381a081a941) = box17503_13_gram1126_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8519891a484a154a140a1a381a081a941 box17503_13_gram1126_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8 box17503_13_gram1126_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a941 box17503_13_gram1126_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a5 box17503_13_gram1126_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8064869264826082846286526432603292a142a1a25182314031 box17503_13_gram1126_run32_eq (box17503_13_gram1126_run40_eq)))))

def box17503_13_gram1126 : Tree 11 := .close 45 0x8064869264826082846286526432603292a142a1a251823140316521328082302130321032a8429682a56194824392a142a14351a2514251a94121a0a210421064a953a891a861a851a8519891a484a154a140a1a381a081a941
private theorem box17503_13_gram1126_checked : box17503_13_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1124_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1126_run (by decide +kernel)

def box17503_13_gram1124 : Tree 11 := .split 7 0xa25121a0321091a851a8a25121a0 1 10 (107402298732381) box17503_13_gram1125 box17503_13_gram1126
private theorem box17503_13_gram1124_checked : box17503_13_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1122_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1124_run box17503_13_gram1124_left_eq box17503_13_gram1124_right_eq box17503_13_gram1125_checked box17503_13_gram1126_checked

def box17503_13_gram1122 : Tree 11 := .split 21 0xa25121a0a04140315198954354a193814381a21053a891a851a8748387a184a1a3814381a08184318031 8 10 (-107402298732383) box17503_13_gram1123 box17503_13_gram1124
private theorem box17503_13_gram1122_checked : box17503_13_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1114_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1122_run box17503_13_gram1122_left_eq box17503_13_gram1122_right_eq box17503_13_gram1123_checked box17503_13_gram1124_checked

def box17503_13_gram1114 : Tree 11 := .split 2 0x84a1a941 1 8 (188213684013902) box17503_13_gram1115 box17503_13_gram1122
private theorem box17503_13_gram1114_checked : box17503_13_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1113_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1114_run box17503_13_gram1114_left_eq box17503_13_gram1114_right_eq box17503_13_gram1115_checked box17503_13_gram1122_checked

private def box17503_13_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1113_right.bind (run row17503Orientation.signs 8 0x64a995a895a154a1a94191a851a891a451a487a184a1))).map Grid.toRows)
private def box17503_13_gram1127_run0 : Option (Grid 11) := box17503_13_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1127_run0_eq : (box17503_13_gram1113_right.bind (run row17503Orientation.signs 8 0x64a995a895a154a1a94191a851a891a451a487a184a1)) = box17503_13_gram1127_run0 := by decide +kernel

private def box17503_13_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1127_run0.bind (run row17503Orientation.signs 3 0x64a995a895a1))).map Grid.toRows)
private def box17503_13_gram1127_run8 : Option (Grid 11) := box17503_13_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1127_run8_eq : (box17503_13_gram1127_run0.bind (run row17503Orientation.signs 3 0x64a995a895a1)) = box17503_13_gram1127_run8 := by decide +kernel

private theorem box17503_13_gram1127_run : box17503_13_gram1113_right.bind (run row17503Orientation.signs 11 0x64a995a895a154a1a94191a851a891a451a487a184a1) = box17503_13_gram1127_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x64a995a895a154a1a94191a851a891a451a487a184a1 box17503_13_gram1127_run0_eq (box17503_13_gram1127_run8_eq)

private def box17503_13_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1127_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1127_left : Option (Grid 11) := box17503_13_gram1127_leftRows.map Grid.ofRows
private theorem box17503_13_gram1127_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1127_run8 0 0 1 8 (188213684013902) false = box17503_13_gram1127_left := by decide +kernel

private def box17503_13_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1127_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1127_right : Option (Grid 11) := box17503_13_gram1127_rightRows.map Grid.ofRows
private theorem box17503_13_gram1127_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1127_run8 0 0 1 8 (188213684013902) true = box17503_13_gram1127_right := by decide +kernel

private def box17503_13_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1127_left.bind (run row17503Orientation.signs 4 0x51987183a0818031))).map Grid.toRows)
private def box17503_13_gram1128_run0 : Option (Grid 11) := box17503_13_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1128_run0_eq : (box17503_13_gram1127_left.bind (run row17503Orientation.signs 4 0x51987183a0818031)) = box17503_13_gram1128_run0 := by decide +kernel

private theorem box17503_13_gram1128_run : box17503_13_gram1127_left.bind (run row17503Orientation.signs 4 0x51987183a0818031) = box17503_13_gram1128_run0 :=
  box17503_13_gram1128_run0_eq

private def box17503_13_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1128_run0 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1128_left : Option (Grid 11) := box17503_13_gram1128_leftRows.map Grid.ofRows
private theorem box17503_13_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1128_run0 0 0 8 10 (-107402298732383) false = box17503_13_gram1128_left := by decide +kernel

private def box17503_13_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1128_run0 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1128_right : Option (Grid 11) := box17503_13_gram1128_rightRows.map Grid.ofRows
private theorem box17503_13_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1128_run0 0 0 8 10 (-107402298732383) true = box17503_13_gram1128_right := by decide +kernel

private def box17503_13_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1128_left.bind (run row17503Orientation.signs 8 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a861a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1129_run0 : Option (Grid 11) := box17503_13_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1129_run0_eq : (box17503_13_gram1128_left.bind (run row17503Orientation.signs 8 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a861a851a8718387a184a140a1a381a081)) = box17503_13_gram1129_run0 := by decide +kernel

private def box17503_13_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1129_run0.bind (run row17503Orientation.signs 8 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a8))).map Grid.toRows)
private def box17503_13_gram1129_run8 : Option (Grid 11) := box17503_13_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1129_run8_eq : (box17503_13_gram1129_run0.bind (run row17503Orientation.signs 8 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a8)) = box17503_13_gram1129_run8 := by decide +kernel

private def box17503_13_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1129_run8.bind (run row17503Orientation.signs 8 0x806460526571648084608630612063106194608460526571648061208694619450434031648060528671657161945043435140312150))).map Grid.toRows)
private def box17503_13_gram1129_run16 : Option (Grid 11) := box17503_13_gram1129_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1129_run16_eq : (box17503_13_gram1129_run8.bind (run row17503Orientation.signs 8 0x806460526571648084608630612063106194608460526571648061208694619450434031648060528671657161945043435140312150)) = box17503_13_gram1129_run16 := by decide +kernel

private def box17503_13_gram1129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1129_run16.bind (run row17503Orientation.signs 8 0x8064605265716480846086306120631061946084605265716480612086946194504340316480))).map Grid.toRows)
private def box17503_13_gram1129_run24 : Option (Grid 11) := box17503_13_gram1129_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1129_run24_eq : (box17503_13_gram1129_run16.bind (run row17503Orientation.signs 8 0x8064605265716480846086306120631061946084605265716480612086946194504340316480)) = box17503_13_gram1129_run24 := by decide +kernel

private def box17503_13_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1129_run24.bind (run row17503Orientation.signs 8 0x80646052657164808460863061206310619460846052))).map Grid.toRows)
private def box17503_13_gram1129_run32 : Option (Grid 11) := box17503_13_gram1129_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1129_run32_eq : (box17503_13_gram1129_run24.bind (run row17503Orientation.signs 8 0x80646052657164808460863061206310619460846052)) = box17503_13_gram1129_run32 := by decide +kernel

private def box17503_13_gram1129_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1129_run32.bind (run row17503Orientation.signs 3 0x806460526571))).map Grid.toRows)
private def box17503_13_gram1129_run40 : Option (Grid 11) := box17503_13_gram1129_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1129_run40_eq : (box17503_13_gram1129_run32.bind (run row17503Orientation.signs 3 0x806460526571)) = box17503_13_gram1129_run40 := by decide +kernel

private theorem box17503_13_gram1129_run : box17503_13_gram1128_left.bind (run row17503Orientation.signs 43 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a861a851a8718387a184a140a1a381a081) = box17503_13_gram1129_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a861a851a8718387a184a140a1a381a081 box17503_13_gram1129_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a8 box17503_13_gram1129_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x806460526571648084608630612063106194608460526571648061208694619450434031648060528671657161945043435140312150 box17503_13_gram1129_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8064605265716480846086306120631061946084605265716480612086946194504340316480 box17503_13_gram1129_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x80646052657164808460863061206310619460846052 box17503_13_gram1129_run32_eq (box17503_13_gram1129_run40_eq)))))

def box17503_13_gram1129 : Tree 11 := .close 43 0x80646052657164808460863061206310619460846052657164806120869461945043403164806052867165716194504343514031215064a975a154a14351a941503153a891a861a851a8718387a184a140a1a381a081
private theorem box17503_13_gram1129_checked : box17503_13_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1128_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1129_run (by decide +kernel)

private def box17503_13_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1128_right.bind (run row17503Orientation.signs 8 0x215050434031435154a153a891a861a851a886a7a381))).map Grid.toRows)
private def box17503_13_gram1130_run0 : Option (Grid 11) := box17503_13_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1130_run0_eq : (box17503_13_gram1128_right.bind (run row17503Orientation.signs 8 0x215050434031435154a153a891a861a851a886a7a381)) = box17503_13_gram1130_run0 := by decide +kernel

private def box17503_13_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1130_run0.bind (run row17503Orientation.signs 3 0x215050434031))).map Grid.toRows)
private def box17503_13_gram1130_run8 : Option (Grid 11) := box17503_13_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1130_run8_eq : (box17503_13_gram1130_run0.bind (run row17503Orientation.signs 3 0x215050434031)) = box17503_13_gram1130_run8 := by decide +kernel

private theorem box17503_13_gram1130_run : box17503_13_gram1128_right.bind (run row17503Orientation.signs 11 0x215050434031435154a153a891a861a851a886a7a381) = box17503_13_gram1130_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x215050434031435154a153a891a861a851a886a7a381 box17503_13_gram1130_run0_eq (box17503_13_gram1130_run8_eq)

private def box17503_13_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1130_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1130_left : Option (Grid 11) := box17503_13_gram1130_leftRows.map Grid.ofRows
private theorem box17503_13_gram1130_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1130_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1130_left := by decide +kernel

private def box17503_13_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1130_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1130_right : Option (Grid 11) := box17503_13_gram1130_rightRows.map Grid.ofRows
private theorem box17503_13_gram1130_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1130_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1130_right := by decide +kernel

private def box17503_13_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1130_left.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a851a884a154a140a1a381a251a941a041))).map Grid.toRows)
private def box17503_13_gram1131_run0 : Option (Grid 11) := box17503_13_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run0_eq : (box17503_13_gram1130_left.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a851a884a154a140a1a381a251a941a041)) = box17503_13_gram1131_run0 := by decide +kernel

private def box17503_13_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run0.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a8))).map Grid.toRows)
private def box17503_13_gram1131_run8 : Option (Grid 11) := box17503_13_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run8_eq : (box17503_13_gram1131_run0.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a8)) = box17503_13_gram1131_run8 := by decide +kernel

private def box17503_13_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run8.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a1))).map Grid.toRows)
private def box17503_13_gram1131_run16 : Option (Grid 11) := box17503_13_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run16_eq : (box17503_13_gram1131_run8.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a1)) = box17503_13_gram1131_run16 := by decide +kernel

private def box17503_13_gram1131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run16.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a251))).map Grid.toRows)
private def box17503_13_gram1131_run24 : Option (Grid 11) := box17503_13_gram1131_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run24_eq : (box17503_13_gram1131_run16.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a251)) = box17503_13_gram1131_run24 := by decide +kernel

private def box17503_13_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run24.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a2514031))).map Grid.toRows)
private def box17503_13_gram1131_run32 : Option (Grid 11) := box17503_13_gram1131_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run32_eq : (box17503_13_gram1131_run24.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a2514031)) = box17503_13_gram1131_run32 := by decide +kernel

private def box17503_13_gram1131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run32.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671))).map Grid.toRows)
private def box17503_13_gram1131_run40 : Option (Grid 11) := box17503_13_gram1131_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run40_eq : (box17503_13_gram1131_run32.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671)) = box17503_13_gram1131_run40 := by decide +kernel

private def box17503_13_gram1131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run40.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a251))).map Grid.toRows)
private def box17503_13_gram1131_run48 : Option (Grid 11) := box17503_13_gram1131_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run48_eq : (box17503_13_gram1131_run40.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a251)) = box17503_13_gram1131_run48 := by decide +kernel

private def box17503_13_gram1131_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run48.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a2517251325165213240))).map Grid.toRows)
private def box17503_13_gram1131_run56 : Option (Grid 11) := box17503_13_gram1131_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run56_eq : (box17503_13_gram1131_run48.bind (run row17503Orientation.signs 8 0x605454a36453a3726372507270626052534250426571a2717261a2517251325165213240)) = box17503_13_gram1131_run56 := by decide +kernel

private def box17503_13_gram1131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run56.bind (run row17503Orientation.signs 8 0x605454a36453a372637250727062605253425042))).map Grid.toRows)
private def box17503_13_gram1131_run64 : Option (Grid 11) := box17503_13_gram1131_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run64_eq : (box17503_13_gram1131_run56.bind (run row17503Orientation.signs 8 0x605454a36453a372637250727062605253425042)) = box17503_13_gram1131_run64 := by decide +kernel

private def box17503_13_gram1131_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1131_run64.bind (run row17503Orientation.signs 2 0x605454a3))).map Grid.toRows)
private def box17503_13_gram1131_run72 : Option (Grid 11) := box17503_13_gram1131_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1131_run72_eq : (box17503_13_gram1131_run64.bind (run row17503Orientation.signs 2 0x605454a3)) = box17503_13_gram1131_run72 := by decide +kernel

private theorem box17503_13_gram1131_run : box17503_13_gram1130_left.bind (run row17503Orientation.signs 74 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a851a884a154a140a1a381a251a941a041) = box17503_13_gram1131_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a851a884a154a140a1a381a251a941a041 box17503_13_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a8 box17503_13_gram1131_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a1 box17503_13_gram1131_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a251 box17503_13_gram1131_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a2514031 box17503_13_gram1131_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671 box17503_13_gram1131_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a251 box17503_13_gram1131_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x605454a36453a3726372507270626052534250426571a2717261a2517251325165213240 box17503_13_gram1131_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x605454a36453a372637250727062605253425042 box17503_13_gram1131_run64_eq (box17503_13_gram1131_run72_eq)))))))))

def box17503_13_gram1131 : Tree 11 := .close 74 0x605454a36453a3726372507270626052534250426571a2717261a251725132516521324021306120321042966194605292a1a25132515021648021303210325460528671657121a042966194504392a1a251403121a064806120a285605265714351a2514251a041403121a082956194504375a154a192a14351a25121a064a995a853a851a884a154a140a1a381a251a941a041
private theorem box17503_13_gram1131_checked : box17503_13_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1130_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1131_run (by decide +kernel)

private def box17503_13_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1130_right.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183504387a184a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1132_run0 : Option (Grid 11) := box17503_13_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run0_eq : (box17503_13_gram1130_right.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183504387a184a154a140a1a381a081a941)) = box17503_13_gram1132_run0 := by decide +kernel

private def box17503_13_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1132_run0.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183))).map Grid.toRows)
private def box17503_13_gram1132_run8 : Option (Grid 11) := box17503_13_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run8_eq : (box17503_13_gram1132_run0.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183)) = box17503_13_gram1132_run8 := by decide +kernel

private def box17503_13_gram1132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1132_run8.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a210))).map Grid.toRows)
private def box17503_13_gram1132_run16 : Option (Grid 11) := box17503_13_gram1132_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run16_eq : (box17503_13_gram1132_run8.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a210)) = box17503_13_gram1132_run16 := by decide +kernel

private def box17503_13_gram1132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1132_run16.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a1))).map Grid.toRows)
private def box17503_13_gram1132_run24 : Option (Grid 11) := box17503_13_gram1132_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run24_eq : (box17503_13_gram1132_run16.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a1)) = box17503_13_gram1132_run24 := by decide +kernel

private def box17503_13_gram1132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1132_run24.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a25142514031))).map Grid.toRows)
private def box17503_13_gram1132_run32 : Option (Grid 11) := box17503_13_gram1132_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run32_eq : (box17503_13_gram1132_run24.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a25142514031)) = box17503_13_gram1132_run32 := by decide +kernel

private def box17503_13_gram1132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1132_run32.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a842968295))).map Grid.toRows)
private def box17503_13_gram1132_run40 : Option (Grid 11) := box17503_13_gram1132_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run40_eq : (box17503_13_gram1132_run32.bind (run row17503Orientation.signs 8 0x8064865486736452605265716351403165215021428021306120321032a842968295)) = box17503_13_gram1132_run40 := by decide +kernel

private def box17503_13_gram1132_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1132_run40.bind (run row17503Orientation.signs 8 0x806486548673645260526571635140316521))).map Grid.toRows)
private def box17503_13_gram1132_run48 : Option (Grid 11) := box17503_13_gram1132_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run48_eq : (box17503_13_gram1132_run40.bind (run row17503Orientation.signs 8 0x806486548673645260526571635140316521)) = box17503_13_gram1132_run48 := by decide +kernel

private def box17503_13_gram1132_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1132_run48.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_13_gram1132_run56 : Option (Grid 11) := box17503_13_gram1132_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1132_run56_eq : (box17503_13_gram1132_run48.bind (run row17503Orientation.signs 1 0x8064)) = box17503_13_gram1132_run56 := by decide +kernel

private theorem box17503_13_gram1132_run : box17503_13_gram1130_right.bind (run row17503Orientation.signs 57 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183504387a184a154a140a1a381a081a941) = box17503_13_gram1132_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183504387a184a154a140a1a381a081a941 box17503_13_gram1132_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183 box17503_13_gram1132_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a210 box17503_13_gram1132_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a1 box17503_13_gram1132_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a25142514031 box17503_13_gram1132_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x8064865486736452605265716351403165215021428021306120321032a842968295 box17503_13_gram1132_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x806486548673645260526571635140316521 box17503_13_gram1132_run48_eq (box17503_13_gram1132_run56_eq)))))))

def box17503_13_gram1132 : Tree 11 := .close 57 0x8064865486736452605265716351403165215021428021306120321032a84296829561945043605292a14351a251425140312130321064a995a86598329575a154a192a193814351a251a94150312150a21095a853a891a851a8519886a791a47183504387a184a154a140a1a381a081a941
private theorem box17503_13_gram1132_checked : box17503_13_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1130_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1132_run (by decide +kernel)

def box17503_13_gram1130 : Tree 11 := .split 11 0x215050434031435154a153a891a861a851a886a7a381 1 10 (119780104881968) box17503_13_gram1131 box17503_13_gram1132
private theorem box17503_13_gram1130_checked : box17503_13_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1128_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1130_run box17503_13_gram1130_left_eq box17503_13_gram1130_right_eq box17503_13_gram1131_checked box17503_13_gram1132_checked

def box17503_13_gram1128 : Tree 11 := .split 4 0x51987183a0818031 8 10 (-107402298732383) box17503_13_gram1129 box17503_13_gram1130
private theorem box17503_13_gram1128_checked : box17503_13_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1127_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1128_run box17503_13_gram1128_left_eq box17503_13_gram1128_right_eq box17503_13_gram1129_checked box17503_13_gram1130_checked

private def box17503_13_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1127_right.bind (run row17503Orientation.signs 8 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198619484a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1133_run0 : Option (Grid 11) := box17503_13_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1133_run0_eq : (box17503_13_gram1127_right.bind (run row17503Orientation.signs 8 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198619484a140a1a3814381a08184318031)) = box17503_13_gram1133_run0 := by decide +kernel

private def box17503_13_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1133_run0.bind (run row17503Orientation.signs 8 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198))).map Grid.toRows)
private def box17503_13_gram1133_run8 : Option (Grid 11) := box17503_13_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1133_run8_eq : (box17503_13_gram1133_run0.bind (run row17503Orientation.signs 8 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198)) = box17503_13_gram1133_run8 := by decide +kernel

private def box17503_13_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1133_run8.bind (run row17503Orientation.signs 8 0x846286526432635165214280328082302130321061a932a882a54381))).map Grid.toRows)
private def box17503_13_gram1133_run16 : Option (Grid 11) := box17503_13_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1133_run16_eq : (box17503_13_gram1133_run8.bind (run row17503Orientation.signs 8 0x846286526432635165214280328082302130321061a932a882a54381)) = box17503_13_gram1133_run16 := by decide +kernel

private def box17503_13_gram1133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1133_run16.bind (run row17503Orientation.signs 6 0x846286526432635165214280))).map Grid.toRows)
private def box17503_13_gram1133_run24 : Option (Grid 11) := box17503_13_gram1133_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1133_run24_eq : (box17503_13_gram1133_run16.bind (run row17503Orientation.signs 6 0x846286526432635165214280)) = box17503_13_gram1133_run24 := by decide +kernel

private theorem box17503_13_gram1133_run : box17503_13_gram1127_right.bind (run row17503Orientation.signs 30 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198619484a140a1a3814381a08184318031) = box17503_13_gram1133_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198619484a140a1a3814381a08184318031 box17503_13_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198 box17503_13_gram1133_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x846286526432635165214280328082302130321061a932a882a54381 box17503_13_gram1133_run16_eq (box17503_13_gram1133_run24_eq)))

def box17503_13_gram1133 : Tree 11 := .close 30 0x846286526432635165214280328082302130321061a932a882a54381a2514251403121a0a210421053a85198619484a140a1a3814381a08184318031
private theorem box17503_13_gram1133_checked : box17503_13_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1127_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1133_run (by decide +kernel)

def box17503_13_gram1127 : Tree 11 := .split 11 0x64a995a895a154a1a94191a851a891a451a487a184a1 1 8 (188213684013902) box17503_13_gram1128 box17503_13_gram1133
private theorem box17503_13_gram1127_checked : box17503_13_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1113_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1127_run box17503_13_gram1127_left_eq box17503_13_gram1127_right_eq box17503_13_gram1128_checked box17503_13_gram1133_checked

def box17503_13_gram1113 : Tree 11 := .split 2 0x75a891a8 1 10 (113591201807175) box17503_13_gram1114 box17503_13_gram1127
theorem box17503_13_gram1113_checked : box17503_13_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1103_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1113_run box17503_13_gram1113_left_eq box17503_13_gram1113_right_eq box17503_13_gram1114_checked box17503_13_gram1127_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
