module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram153_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_20_gram167_run0 : Option (Grid 12) := box30328_20_gram167_run0Rows.map Grid.ofRows
private theorem box30328_20_gram167_run0_eq : (box30328_20_gram153_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_20_gram167_run0 := by decide +kernel

private theorem box30328_20_gram167_run : box30328_20_gram153_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_20_gram167_run0 :=
  box30328_20_gram167_run0_eq

private def box30328_20_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram167_run0 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram167_left : Option (Grid 12) := box30328_20_gram167_leftRows.map Grid.ofRows
private theorem box30328_20_gram167_left_eq : splitChild? row30328Orientation.signs box30328_20_gram167_run0 0 0 5 7 (-186531036850064) false = box30328_20_gram167_left := by decide +kernel

private def box30328_20_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram167_run0 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram167_right : Option (Grid 12) := box30328_20_gram167_rightRows.map Grid.ofRows
private theorem box30328_20_gram167_right_eq : splitChild? row30328Orientation.signs box30328_20_gram167_run0 0 0 5 7 (-186531036850064) true = box30328_20_gram167_right := by decide +kernel

private def box30328_20_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram167_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_20_gram168_run0 : Option (Grid 12) := box30328_20_gram168_run0Rows.map Grid.ofRows
private theorem box30328_20_gram168_run0_eq : (box30328_20_gram167_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_20_gram168_run0 := by decide +kernel

private theorem box30328_20_gram168_run : box30328_20_gram167_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_20_gram168_run0 :=
  box30328_20_gram168_run0_eq

private def box30328_20_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram168_run0 0 0 0 5 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram168_left : Option (Grid 12) := box30328_20_gram168_leftRows.map Grid.ofRows
private theorem box30328_20_gram168_left_eq : splitChild? row30328Orientation.signs box30328_20_gram168_run0 0 0 0 5 (127490167093844) false = box30328_20_gram168_left := by decide +kernel

private def box30328_20_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram168_run0 0 0 0 5 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram168_right : Option (Grid 12) := box30328_20_gram168_rightRows.map Grid.ofRows
private theorem box30328_20_gram168_right_eq : splitChild? row30328Orientation.signs box30328_20_gram168_run0 0 0 0 5 (127490167093844) true = box30328_20_gram168_right := by decide +kernel

private def box30328_20_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram168_left.bind (run row30328Orientation.signs 7 0xa0b5b052b210b0a5b052a0512150))).map Grid.toRows)
private def box30328_20_gram169_run0 : Option (Grid 12) := box30328_20_gram169_run0Rows.map Grid.ofRows
private theorem box30328_20_gram169_run0_eq : (box30328_20_gram168_left.bind (run row30328Orientation.signs 7 0xa0b5b052b210b0a5b052a0512150)) = box30328_20_gram169_run0 := by decide +kernel

private theorem box30328_20_gram169_run : box30328_20_gram168_left.bind (run row30328Orientation.signs 7 0xa0b5b052b210b0a5b052a0512150) = box30328_20_gram169_run0 :=
  box30328_20_gram169_run0_eq

private def box30328_20_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram169_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram169_left : Option (Grid 12) := box30328_20_gram169_leftRows.map Grid.ofRows
private theorem box30328_20_gram169_left_eq : splitChild? row30328Orientation.signs box30328_20_gram169_run0 0 0 0 7 (104582511931712) false = box30328_20_gram169_left := by decide +kernel

private def box30328_20_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram169_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram169_right : Option (Grid 12) := box30328_20_gram169_rightRows.map Grid.ofRows
private theorem box30328_20_gram169_right_eq : splitChild? row30328Orientation.signs box30328_20_gram169_run0 0 0 0 7 (104582511931712) true = box30328_20_gram169_right := by decide +kernel

private def box30328_20_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram169_left.bind (run row30328Orientation.signs 20 0x43b871b0b370b250b073b3a0a072b052a051a1b072a0a370b21071a5b073a072b3a072a0a3703120))).map Grid.toRows)
private def box30328_20_gram170_run0 : Option (Grid 12) := box30328_20_gram170_run0Rows.map Grid.ofRows
private theorem box30328_20_gram170_run0_eq : (box30328_20_gram169_left.bind (run row30328Orientation.signs 20 0x43b871b0b370b250b073b3a0a072b052a051a1b072a0a370b21071a5b073a072b3a072a0a3703120)) = box30328_20_gram170_run0 := by decide +kernel

private theorem box30328_20_gram170_run : box30328_20_gram169_left.bind (run row30328Orientation.signs 20 0x43b871b0b370b250b073b3a0a072b052a051a1b072a0a370b21071a5b073a072b3a072a0a3703120) = box30328_20_gram170_run0 :=
  box30328_20_gram170_run0_eq

private def box30328_20_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram170_run0 0 0 5 7 (-197098998505686) false).map Grid.toRows)
private def box30328_20_gram170_left : Option (Grid 12) := box30328_20_gram170_leftRows.map Grid.ofRows
private theorem box30328_20_gram170_left_eq : splitChild? row30328Orientation.signs box30328_20_gram170_run0 0 0 5 7 (-197098998505686) false = box30328_20_gram170_left := by decide +kernel

private def box30328_20_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram170_run0 0 0 5 7 (-197098998505686) true).map Grid.toRows)
private def box30328_20_gram170_right : Option (Grid 12) := box30328_20_gram170_rightRows.map Grid.ofRows
private theorem box30328_20_gram170_right_eq : splitChild? row30328Orientation.signs box30328_20_gram170_run0 0 0 5 7 (-197098998505686) true = box30328_20_gram170_right := by decide +kernel

private def box30328_20_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram170_left.bind (run row30328Orientation.signs 32 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8a853a2538253a37263724210321086baa853a3724031a6b065b031708230321031b771a58073875365a265726072a6b0a1b053b7a8b572b5a0b5ba7560727250))).map Grid.toRows)
private def box30328_20_gram171_run0 : Option (Grid 12) := box30328_20_gram171_run0Rows.map Grid.ofRows
private theorem box30328_20_gram171_run0_eq : (box30328_20_gram170_left.bind (run row30328Orientation.signs 32 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8a853a2538253a37263724210321086baa853a3724031a6b065b031708230321031b771a58073875365a265726072a6b0a1b053b7a8b572b5a0b5ba7560727250)) = box30328_20_gram171_run0 := by decide +kernel

private def box30328_20_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram171_run0.bind (run row30328Orientation.signs 32 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8))).map Grid.toRows)
private def box30328_20_gram171_run32 : Option (Grid 12) := box30328_20_gram171_run32Rows.map Grid.ofRows
private theorem box30328_20_gram171_run32_eq : (box30328_20_gram171_run0.bind (run row30328Orientation.signs 32 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8)) = box30328_20_gram171_run32 := by decide +kernel

private def box30328_20_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram171_run32.bind (run row30328Orientation.signs 13 0xa28442a342634382a3726372a832a43242716431423161b07480))).map Grid.toRows)
private def box30328_20_gram171_run64 : Option (Grid 12) := box30328_20_gram171_run64Rows.map Grid.ofRows
private theorem box30328_20_gram171_run64_eq : (box30328_20_gram171_run32.bind (run row30328Orientation.signs 13 0xa28442a342634382a3726372a832a43242716431423161b07480)) = box30328_20_gram171_run64 := by decide +kernel

private theorem box30328_20_gram171_run : box30328_20_gram170_left.bind (run row30328Orientation.signs 77 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8a853a2538253a37263724210321086baa853a3724031a6b065b031708230321031b771a58073875365a265726072a6b0a1b053b7a8b572b5a0b5ba7560727250) = box30328_20_gram171_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8a853a2538253a37263724210321086baa853a3724031a6b065b031708230321031b771a58073875365a265726072a6b0a1b053b7a8b572b5a0b5ba7560727250 box30328_20_gram171_run0_eq (run_from_eq row30328Orientation.signs 32 13 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8 box30328_20_gram171_run32_eq (box30328_20_gram171_run64_eq))

def box30328_20_gram171 : Tree 12 := .close 77 0xa28442a342634382a3726372a832a43242716431423161b07480a85031508730612064a982767483807360737263a253538280528732a63276328532a432427163b8827687656583748386538732653263b882b6865386ba63b8a853a2538253a37263724210321086baa853a3724031a6b065b031708230321031b771a58073875365a265726072a6b0a1b053b7a8b572b5a0b5ba7560727250
private theorem box30328_20_gram171_checked : box30328_20_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram171_run (by decide +kernel)

private def box30328_20_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram170_right.bind (run row30328Orientation.signs 32 0x806565838073856353826372876260527632653272a063b882b665838673a253a3726372a0728762873263b882b6a253825386a072a08230532032108073a8538753a672a372a072607231707210321053b731b7a8b572b571a5))).map Grid.toRows)
private def box30328_20_gram172_run0 : Option (Grid 12) := box30328_20_gram172_run0Rows.map Grid.ofRows
private theorem box30328_20_gram172_run0_eq : (box30328_20_gram170_right.bind (run row30328Orientation.signs 32 0x806565838073856353826372876260527632653272a063b882b665838673a253a3726372a0728762873263b882b6a253825386a072a08230532032108073a8538753a672a372a072607231707210321053b731b7a8b572b571a5)) = box30328_20_gram172_run0 := by decide +kernel

private def box30328_20_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram172_run0.bind (run row30328Orientation.signs 13 0x806565838073856353826372876260527632653272a063b882b6))).map Grid.toRows)
private def box30328_20_gram172_run32 : Option (Grid 12) := box30328_20_gram172_run32Rows.map Grid.ofRows
private theorem box30328_20_gram172_run32_eq : (box30328_20_gram172_run0.bind (run row30328Orientation.signs 13 0x806565838073856353826372876260527632653272a063b882b6)) = box30328_20_gram172_run32 := by decide +kernel

private theorem box30328_20_gram172_run : box30328_20_gram170_right.bind (run row30328Orientation.signs 45 0x806565838073856353826372876260527632653272a063b882b665838673a253a3726372a0728762873263b882b6a253825386a072a08230532032108073a8538753a672a372a072607231707210321053b731b7a8b572b571a5) = box30328_20_gram172_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x806565838073856353826372876260527632653272a063b882b665838673a253a3726372a0728762873263b882b6a253825386a072a08230532032108073a8538753a672a372a072607231707210321053b731b7a8b572b571a5 box30328_20_gram172_run0_eq (box30328_20_gram172_run32_eq)

def box30328_20_gram172 : Tree 12 := .close 45 0x806565838073856353826372876260527632653272a063b882b665838673a253a3726372a0728762873263b882b6a253825386a072a08230532032108073a8538753a672a372a072607231707210321053b731b7a8b572b571a5
private theorem box30328_20_gram172_checked : box30328_20_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram172_run (by decide +kernel)

def box30328_20_gram170 : Tree 12 := .split 20 0x43b871b0b370b250b073b3a0a072b052a051a1b072a0a370b21071a5b073a072b3a072a0a3703120 5 7 (-197098998505686) box30328_20_gram171 box30328_20_gram172
private theorem box30328_20_gram170_checked : box30328_20_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram169_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram170_run box30328_20_gram170_left_eq box30328_20_gram170_right_eq box30328_20_gram171_checked box30328_20_gram172_checked

private def box30328_20_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram169_right.bind (run row30328Orientation.signs 30 0xa37232a063b863708650607265b072b565a2a6b0b370b250b073b052a051b3a0b210b0738073b3a26572a3726372a172a07260723270725071507230))).map Grid.toRows)
private def box30328_20_gram173_run0 : Option (Grid 12) := box30328_20_gram173_run0Rows.map Grid.ofRows
private theorem box30328_20_gram173_run0_eq : (box30328_20_gram169_right.bind (run row30328Orientation.signs 30 0xa37232a063b863708650607265b072b565a2a6b0b370b250b073b052a051b3a0b210b0738073b3a26572a3726372a172a07260723270725071507230)) = box30328_20_gram173_run0 := by decide +kernel

private theorem box30328_20_gram173_run : box30328_20_gram169_right.bind (run row30328Orientation.signs 30 0xa37232a063b863708650607265b072b565a2a6b0b370b250b073b052a051b3a0b210b0738073b3a26572a3726372a172a07260723270725071507230) = box30328_20_gram173_run0 :=
  box30328_20_gram173_run0_eq

private def box30328_20_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram173_run0 0 0 5 7 (-197098998505686) false).map Grid.toRows)
private def box30328_20_gram173_left : Option (Grid 12) := box30328_20_gram173_leftRows.map Grid.ofRows
private theorem box30328_20_gram173_left_eq : splitChild? row30328Orientation.signs box30328_20_gram173_run0 0 0 5 7 (-197098998505686) false = box30328_20_gram173_left := by decide +kernel

private def box30328_20_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram173_run0 0 0 5 7 (-197098998505686) true).map Grid.toRows)
private def box30328_20_gram173_right : Option (Grid 12) := box30328_20_gram173_rightRows.map Grid.ofRows
private theorem box30328_20_gram173_right_eq : splitChild? row30328Orientation.signs box30328_20_gram173_run0 0 0 5 7 (-197098998505686) true = box30328_20_gram173_right := by decide +kernel

private def box30328_20_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram173_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram174_run0 : Option (Grid 12) := box30328_20_gram174_run0Rows.map Grid.ofRows
private theorem box30328_20_gram174_run0_eq : (box30328_20_gram173_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram174_run0 := by decide +kernel

private theorem box30328_20_gram174_run : box30328_20_gram173_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram174_run0 :=
  box30328_20_gram174_run0_eq

def box30328_20_gram174 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram174_checked : box30328_20_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram174_run (by decide +kernel)

private def box30328_20_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram173_right.bind (run row30328Orientation.signs 32 0x32868276327676b572b56385b2656583856372638653825353826372873276326532321063b882b6865382533170865031508230321063b871a531a586738073875353b7))).map Grid.toRows)
private def box30328_20_gram175_run0 : Option (Grid 12) := box30328_20_gram175_run0Rows.map Grid.ofRows
private theorem box30328_20_gram175_run0_eq : (box30328_20_gram173_right.bind (run row30328Orientation.signs 32 0x32868276327676b572b56385b2656583856372638653825353826372873276326532321063b882b6865382533170865031508230321063b871a531a586738073875353b7)) = box30328_20_gram175_run0 := by decide +kernel

private def box30328_20_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram175_run0.bind (run row30328Orientation.signs 2 0x32868276))).map Grid.toRows)
private def box30328_20_gram175_run32 : Option (Grid 12) := box30328_20_gram175_run32Rows.map Grid.ofRows
private theorem box30328_20_gram175_run32_eq : (box30328_20_gram175_run0.bind (run row30328Orientation.signs 2 0x32868276)) = box30328_20_gram175_run32 := by decide +kernel

private theorem box30328_20_gram175_run : box30328_20_gram173_right.bind (run row30328Orientation.signs 34 0x32868276327676b572b56385b2656583856372638653825353826372873276326532321063b882b6865382533170865031508230321063b871a531a586738073875353b7) = box30328_20_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x32868276327676b572b56385b2656583856372638653825353826372873276326532321063b882b6865382533170865031508230321063b871a531a586738073875353b7 box30328_20_gram175_run0_eq (box30328_20_gram175_run32_eq)

def box30328_20_gram175 : Tree 12 := .close 34 0x32868276327676b572b56385b2656583856372638653825353826372873276326532321063b882b6865382533170865031508230321063b871a531a586738073875353b7
private theorem box30328_20_gram175_checked : box30328_20_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram173_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram175_run (by decide +kernel)

def box30328_20_gram173 : Tree 12 := .split 30 0xa37232a063b863708650607265b072b565a2a6b0b370b250b073b052a051b3a0b210b0738073b3a26572a3726372a172a07260723270725071507230 5 7 (-197098998505686) box30328_20_gram174 box30328_20_gram175
private theorem box30328_20_gram173_checked : box30328_20_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram173_run box30328_20_gram173_left_eq box30328_20_gram173_right_eq box30328_20_gram174_checked box30328_20_gram175_checked

def box30328_20_gram169 : Tree 12 := .split 7 0xa0b5b052b210b0a5b052a0512150 0 7 (104582511931712) box30328_20_gram170 box30328_20_gram173
private theorem box30328_20_gram169_checked : box30328_20_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram168_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram169_run box30328_20_gram169_left_eq box30328_20_gram169_right_eq box30328_20_gram170_checked box30328_20_gram173_checked

private def box30328_20_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram168_right.bind (run row30328Orientation.signs 16 0xb3a0a370a0b5b052a051a1b0b2a03120a0b5b0a5b052b271a051725071502150))).map Grid.toRows)
private def box30328_20_gram176_run0 : Option (Grid 12) := box30328_20_gram176_run0Rows.map Grid.ofRows
private theorem box30328_20_gram176_run0_eq : (box30328_20_gram168_right.bind (run row30328Orientation.signs 16 0xb3a0a370a0b5b052a051a1b0b2a03120a0b5b0a5b052b271a051725071502150)) = box30328_20_gram176_run0 := by decide +kernel

private theorem box30328_20_gram176_run : box30328_20_gram168_right.bind (run row30328Orientation.signs 16 0xb3a0a370a0b5b052a051a1b0b2a03120a0b5b0a5b052b271a051725071502150) = box30328_20_gram176_run0 :=
  box30328_20_gram176_run0_eq

private def box30328_20_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram176_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram176_left : Option (Grid 12) := box30328_20_gram176_leftRows.map Grid.ofRows
private theorem box30328_20_gram176_left_eq : splitChild? row30328Orientation.signs box30328_20_gram176_run0 0 0 0 7 (104582511931712) false = box30328_20_gram176_left := by decide +kernel

private def box30328_20_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram176_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram176_right : Option (Grid 12) := box30328_20_gram176_rightRows.map Grid.ofRows
private theorem box30328_20_gram176_right_eq : splitChild? row30328Orientation.signs box30328_20_gram176_run0 0 0 0 7 (104582511931712) true = box30328_20_gram176_right := by decide +kernel

private def box30328_20_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram176_left.bind (run row30328Orientation.signs 4 0xa1b071b0b370b073))).map Grid.toRows)
private def box30328_20_gram177_run0 : Option (Grid 12) := box30328_20_gram177_run0Rows.map Grid.ofRows
private theorem box30328_20_gram177_run0_eq : (box30328_20_gram176_left.bind (run row30328Orientation.signs 4 0xa1b071b0b370b073)) = box30328_20_gram177_run0 := by decide +kernel

private theorem box30328_20_gram177_run : box30328_20_gram176_left.bind (run row30328Orientation.signs 4 0xa1b071b0b370b073) = box30328_20_gram177_run0 :=
  box30328_20_gram177_run0_eq

private def box30328_20_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram177_run0 0 0 5 7 (-197098998505686) false).map Grid.toRows)
private def box30328_20_gram177_left : Option (Grid 12) := box30328_20_gram177_leftRows.map Grid.ofRows
private theorem box30328_20_gram177_left_eq : splitChild? row30328Orientation.signs box30328_20_gram177_run0 0 0 5 7 (-197098998505686) false = box30328_20_gram177_left := by decide +kernel

private def box30328_20_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram177_run0 0 0 5 7 (-197098998505686) true).map Grid.toRows)
private def box30328_20_gram177_right : Option (Grid 12) := box30328_20_gram177_rightRows.map Grid.ofRows
private theorem box30328_20_gram177_right_eq : splitChild? row30328Orientation.signs box30328_20_gram177_run0 0 0 5 7 (-197098998505686) true = box30328_20_gram177_right := by decide +kernel

private def box30328_20_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram177_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram178_run0 : Option (Grid 12) := box30328_20_gram178_run0Rows.map Grid.ofRows
private theorem box30328_20_gram178_run0_eq : (box30328_20_gram177_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram178_run0 := by decide +kernel

private theorem box30328_20_gram178_run : box30328_20_gram177_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram178_run0 :=
  box30328_20_gram178_run0_eq

def box30328_20_gram178 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram178_checked : box30328_20_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram178_run (by decide +kernel)

private def box30328_20_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram177_right.bind (run row30328Orientation.signs 32 0x8760865087307630852063b880b68276876580736073865360528732653263b882b665838672657263728762873272a082b6a253825386a08230321053b787b38073a8538753a672a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram179_run0 : Option (Grid 12) := box30328_20_gram179_run0Rows.map Grid.ofRows
private theorem box30328_20_gram179_run0_eq : (box30328_20_gram177_right.bind (run row30328Orientation.signs 32 0x8760865087307630852063b880b68276876580736073865360528732653263b882b665838672657263728762873272a082b6a253825386a08230321053b787b38073a8538753a672a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75)) = box30328_20_gram179_run0 := by decide +kernel

private def box30328_20_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram179_run0.bind (run row30328Orientation.signs 19 0x8760865087307630852063b880b68276876580736073865360528732653263b882b665838672))).map Grid.toRows)
private def box30328_20_gram179_run32 : Option (Grid 12) := box30328_20_gram179_run32Rows.map Grid.ofRows
private theorem box30328_20_gram179_run32_eq : (box30328_20_gram179_run0.bind (run row30328Orientation.signs 19 0x8760865087307630852063b880b68276876580736073865360528732653263b882b665838672)) = box30328_20_gram179_run32 := by decide +kernel

private theorem box30328_20_gram179_run : box30328_20_gram177_right.bind (run row30328Orientation.signs 51 0x8760865087307630852063b880b68276876580736073865360528732653263b882b665838672657263728762873272a082b6a253825386a08230321053b787b38073a8538753a672a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75) = box30328_20_gram179_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x8760865087307630852063b880b68276876580736073865360528732653263b882b665838672657263728762873272a082b6a253825386a08230321053b787b38073a8538753a672a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75 box30328_20_gram179_run0_eq (box30328_20_gram179_run32_eq)

def box30328_20_gram179 : Tree 12 := .close 51 0x8760865087307630852063b880b68276876580736073865360528732653263b882b665838672657263728762873272a082b6a253825386a08230321053b787b38073a8538753a672a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_20_gram179_checked : box30328_20_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram177_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram179_run (by decide +kernel)

def box30328_20_gram177 : Tree 12 := .split 4 0xa1b071b0b370b073 5 7 (-197098998505686) box30328_20_gram178 box30328_20_gram179
private theorem box30328_20_gram177_checked : box30328_20_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram176_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram177_run box30328_20_gram177_left_eq box30328_20_gram177_right_eq box30328_20_gram178_checked box30328_20_gram179_checked

private def box30328_20_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram176_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram180_run0 : Option (Grid 12) := box30328_20_gram180_run0Rows.map Grid.ofRows
private theorem box30328_20_gram180_run0_eq : (box30328_20_gram176_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram180_run0 := by decide +kernel

private theorem box30328_20_gram180_run : box30328_20_gram176_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram180_run0 :=
  box30328_20_gram180_run0_eq

def box30328_20_gram180 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram180_checked : box30328_20_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram180_run (by decide +kernel)

def box30328_20_gram176 : Tree 12 := .split 16 0xb3a0a370a0b5b052a051a1b0b2a03120a0b5b0a5b052b271a051725071502150 0 7 (104582511931712) box30328_20_gram177 box30328_20_gram180
private theorem box30328_20_gram176_checked : box30328_20_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram176_run box30328_20_gram176_left_eq box30328_20_gram176_right_eq box30328_20_gram177_checked box30328_20_gram180_checked

def box30328_20_gram168 : Tree 12 := .split 2 0xa1b5ba75 0 5 (127490167093844) box30328_20_gram169 box30328_20_gram176
private theorem box30328_20_gram168_checked : box30328_20_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram167_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram168_run box30328_20_gram168_left_eq box30328_20_gram168_right_eq box30328_20_gram169_checked box30328_20_gram176_checked

private def box30328_20_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram167_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram181_run0 : Option (Grid 12) := box30328_20_gram181_run0Rows.map Grid.ofRows
private theorem box30328_20_gram181_run0_eq : (box30328_20_gram167_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_20_gram181_run0 := by decide +kernel

private theorem box30328_20_gram181_run : box30328_20_gram167_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_20_gram181_run0 :=
  box30328_20_gram181_run0_eq

private def box30328_20_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram181_run0 0 0 0 5 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram181_left : Option (Grid 12) := box30328_20_gram181_leftRows.map Grid.ofRows
private theorem box30328_20_gram181_left_eq : splitChild? row30328Orientation.signs box30328_20_gram181_run0 0 0 0 5 (127490167093844) false = box30328_20_gram181_left := by decide +kernel

private def box30328_20_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram181_run0 0 0 0 5 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram181_right : Option (Grid 12) := box30328_20_gram181_rightRows.map Grid.ofRows
private theorem box30328_20_gram181_right_eq : splitChild? row30328Orientation.signs box30328_20_gram181_run0 0 0 0 5 (127490167093844) true = box30328_20_gram181_right := by decide +kernel

private def box30328_20_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram181_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_20_gram182_run0 : Option (Grid 12) := box30328_20_gram182_run0Rows.map Grid.ofRows
private theorem box30328_20_gram182_run0_eq : (box30328_20_gram181_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_20_gram182_run0 := by decide +kernel

private theorem box30328_20_gram182_run : box30328_20_gram181_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_20_gram182_run0 :=
  box30328_20_gram182_run0_eq

private def box30328_20_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram182_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram182_left : Option (Grid 12) := box30328_20_gram182_leftRows.map Grid.ofRows
private theorem box30328_20_gram182_left_eq : splitChild? row30328Orientation.signs box30328_20_gram182_run0 0 0 0 7 (104582511931712) false = box30328_20_gram182_left := by decide +kernel

private def box30328_20_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram182_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram182_right : Option (Grid 12) := box30328_20_gram182_rightRows.map Grid.ofRows
private theorem box30328_20_gram182_right_eq : splitChild? row30328Orientation.signs box30328_20_gram182_run0 0 0 0 7 (104582511931712) true = box30328_20_gram182_right := by decide +kernel

private def box30328_20_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram182_left.bind (run row30328Orientation.signs 32 0x652060b880b6608565838073865363726072876265b086a072a063b882b680a386738073a8538753a2538253a3726372823053203210a8b753b787b3a672b07165a0b37031707120b31072b53172a0726072b052b271b071a051327071203120721072b571a5b073b3a2a172b271a370327071207210))).map Grid.toRows)
private def box30328_20_gram183_run0 : Option (Grid 12) := box30328_20_gram183_run0Rows.map Grid.ofRows
private theorem box30328_20_gram183_run0_eq : (box30328_20_gram182_left.bind (run row30328Orientation.signs 32 0x652060b880b6608565838073865363726072876265b086a072a063b882b680a386738073a8538753a2538253a3726372823053203210a8b753b787b3a672b07165a0b37031707120b31072b53172a0726072b052b271b071a051327071203120721072b571a5b073b3a2a172b271a370327071207210)) = box30328_20_gram183_run0 := by decide +kernel

private def box30328_20_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram183_run0.bind (run row30328Orientation.signs 27 0x652060b880b6608565838073865363726072876265b086a072a063b882b680a386738073a8538753a2538253a3726372823053203210))).map Grid.toRows)
private def box30328_20_gram183_run32 : Option (Grid 12) := box30328_20_gram183_run32Rows.map Grid.ofRows
private theorem box30328_20_gram183_run32_eq : (box30328_20_gram183_run0.bind (run row30328Orientation.signs 27 0x652060b880b6608565838073865363726072876265b086a072a063b882b680a386738073a8538753a2538253a3726372823053203210)) = box30328_20_gram183_run32 := by decide +kernel

private theorem box30328_20_gram183_run : box30328_20_gram182_left.bind (run row30328Orientation.signs 59 0x652060b880b6608565838073865363726072876265b086a072a063b882b680a386738073a8538753a2538253a3726372823053203210a8b753b787b3a672b07165a0b37031707120b31072b53172a0726072b052b271b071a051327071203120721072b571a5b073b3a2a172b271a370327071207210) = box30328_20_gram183_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x652060b880b6608565838073865363726072876265b086a072a063b882b680a386738073a8538753a2538253a3726372823053203210a8b753b787b3a672b07165a0b37031707120b31072b53172a0726072b052b271b071a051327071203120721072b571a5b073b3a2a172b271a370327071207210 box30328_20_gram183_run0_eq (box30328_20_gram183_run32_eq)

def box30328_20_gram183 : Tree 12 := .close 59 0x652060b880b6608565838073865363726072876265b086a072a063b882b680a386738073a8538753a2538253a3726372823053203210a8b753b787b3a672b07165a0b37031707120b31072b53172a0726072b052b271b071a051327071203120721072b571a5b073b3a2a172b271a370327071207210
private theorem box30328_20_gram183_checked : box30328_20_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram183_run (by decide +kernel)

private def box30328_20_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram182_right.bind (run row30328Orientation.signs 32 0x827676838673827363728762873263b882b686a072a0a853a2538253a672a372607272a0823053203210a8b780738753a07272a03170531053b731b7b370b073a072b052b271b3a072a071a5b073a072b052b271a051b3a072a0a12071203120b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_20_gram184_run0 : Option (Grid 12) := box30328_20_gram184_run0Rows.map Grid.ofRows
private theorem box30328_20_gram184_run0_eq : (box30328_20_gram182_right.bind (run row30328Orientation.signs 32 0x827676838673827363728762873263b882b686a072a0a853a2538253a672a372607272a0823053203210a8b780738753a07272a03170531053b731b7b370b073a072b052b271b3a072a071a5b073a072b052b271a051b3a072a0a12071203120b073b3a2a372a07232707230)) = box30328_20_gram184_run0 := by decide +kernel

private def box30328_20_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram184_run0.bind (run row30328Orientation.signs 22 0x827676838673827363728762873263b882b686a072a0a853a2538253a672a372607272a0823053203210a8b7))).map Grid.toRows)
private def box30328_20_gram184_run32 : Option (Grid 12) := box30328_20_gram184_run32Rows.map Grid.ofRows
private theorem box30328_20_gram184_run32_eq : (box30328_20_gram184_run0.bind (run row30328Orientation.signs 22 0x827676838673827363728762873263b882b686a072a0a853a2538253a672a372607272a0823053203210a8b7)) = box30328_20_gram184_run32 := by decide +kernel

private theorem box30328_20_gram184_run : box30328_20_gram182_right.bind (run row30328Orientation.signs 54 0x827676838673827363728762873263b882b686a072a0a853a2538253a672a372607272a0823053203210a8b780738753a07272a03170531053b731b7b370b073a072b052b271b3a072a071a5b073a072b052b271a051b3a072a0a12071203120b073b3a2a372a07232707230) = box30328_20_gram184_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x827676838673827363728762873263b882b686a072a0a853a2538253a672a372607272a0823053203210a8b780738753a07272a03170531053b731b7b370b073a072b052b271b3a072a071a5b073a072b052b271a051b3a072a0a12071203120b073b3a2a372a07232707230 box30328_20_gram184_run0_eq (box30328_20_gram184_run32_eq)

def box30328_20_gram184 : Tree 12 := .close 54 0x827676838673827363728762873263b882b686a072a0a853a2538253a672a372607272a0823053203210a8b780738753a07272a03170531053b731b7b370b073a072b052b271b3a072a071a5b073a072b052b271a051b3a072a0a12071203120b073b3a2a372a07232707230
private theorem box30328_20_gram184_checked : box30328_20_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram184_run (by decide +kernel)

def box30328_20_gram182 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (104582511931712) box30328_20_gram183 box30328_20_gram184
private theorem box30328_20_gram182_checked : box30328_20_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram182_run box30328_20_gram182_left_eq box30328_20_gram182_right_eq box30328_20_gram183_checked box30328_20_gram184_checked

private def box30328_20_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram181_right.bind (run row30328Orientation.signs 32 0xa051a1b0b3a072b5a0b571a5b073a372a172b052b271a05171b0b3a072a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0312072b5a0b571a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_20_gram185_run0 : Option (Grid 12) := box30328_20_gram185_run0Rows.map Grid.ofRows
private theorem box30328_20_gram185_run0_eq : (box30328_20_gram181_right.bind (run row30328Orientation.signs 32 0xa051a1b0b3a072b5a0b571a5b073a372a172b052b271a05171b0b3a072a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0312072b5a0b571a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_20_gram185_run0 := by decide +kernel

private def box30328_20_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram185_run0.bind (run row30328Orientation.signs 28 0xa051a1b0b3a072b5a0b571a5b073a372a172b052b271a05171b0b3a072a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0))).map Grid.toRows)
private def box30328_20_gram185_run32 : Option (Grid 12) := box30328_20_gram185_run32Rows.map Grid.ofRows
private theorem box30328_20_gram185_run32_eq : (box30328_20_gram185_run0.bind (run row30328Orientation.signs 28 0xa051a1b0b3a072b5a0b571a5b073a372a172b052b271a05171b0b3a072a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0)) = box30328_20_gram185_run32 := by decide +kernel

private theorem box30328_20_gram185_run : box30328_20_gram181_right.bind (run row30328Orientation.signs 60 0xa051a1b0b3a072b5a0b571a5b073a372a172b052b271a05171b0b3a072a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0312072b5a0b571a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_20_gram185_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa051a1b0b3a072b5a0b571a5b073a372a172b052b271a05171b0b3a072a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0312072b5a0b571a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_20_gram185_run0_eq (box30328_20_gram185_run32_eq)

private def box30328_20_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram185_run32 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram185_left : Option (Grid 12) := box30328_20_gram185_leftRows.map Grid.ofRows
private theorem box30328_20_gram185_left_eq : splitChild? row30328Orientation.signs box30328_20_gram185_run32 0 0 0 7 (104582511931712) false = box30328_20_gram185_left := by decide +kernel

private def box30328_20_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram185_run32 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram185_right : Option (Grid 12) := box30328_20_gram185_rightRows.map Grid.ofRows
private theorem box30328_20_gram185_right_eq : splitChild? row30328Orientation.signs box30328_20_gram185_run32 0 0 0 7 (104582511931712) true = box30328_20_gram185_right := by decide +kernel

private def box30328_20_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram185_left.bind (run row30328Orientation.signs 29 0x72a0a25363a2a3726372a07272a0a253a372a07272a087b3a253a372a07272a0b3705310321053b7a072b271b07171b0b370317031b7b07171b0))).map Grid.toRows)
private def box30328_20_gram186_run0 : Option (Grid 12) := box30328_20_gram186_run0Rows.map Grid.ofRows
private theorem box30328_20_gram186_run0_eq : (box30328_20_gram185_left.bind (run row30328Orientation.signs 29 0x72a0a25363a2a3726372a07272a0a253a372a07272a087b3a253a372a07272a0b3705310321053b7a072b271b07171b0b370317031b7b07171b0)) = box30328_20_gram186_run0 := by decide +kernel

private theorem box30328_20_gram186_run : box30328_20_gram185_left.bind (run row30328Orientation.signs 29 0x72a0a25363a2a3726372a07272a0a253a372a07272a087b3a253a372a07272a0b3705310321053b7a072b271b07171b0b370317031b7b07171b0) = box30328_20_gram186_run0 :=
  box30328_20_gram186_run0_eq

private def box30328_20_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram186_run0 0 0 5 7 (-175963075194442) false).map Grid.toRows)
private def box30328_20_gram186_left : Option (Grid 12) := box30328_20_gram186_leftRows.map Grid.ofRows
private theorem box30328_20_gram186_left_eq : splitChild? row30328Orientation.signs box30328_20_gram186_run0 0 0 5 7 (-175963075194442) false = box30328_20_gram186_left := by decide +kernel

private def box30328_20_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram186_run0 0 0 5 7 (-175963075194442) true).map Grid.toRows)
private def box30328_20_gram186_right : Option (Grid 12) := box30328_20_gram186_rightRows.map Grid.ofRows
private theorem box30328_20_gram186_right_eq : splitChild? row30328Orientation.signs box30328_20_gram186_run0 0 0 5 7 (-175963075194442) true = box30328_20_gram186_right := by decide +kernel

private def box30328_20_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram186_left.bind (run row30328Orientation.signs 32 0x80b6608565838673807363728762605287326532b07171b072a05310321063b882b6658386738753a25382536572a3726372a072b071317063b853b772b571a5867382738753))).map Grid.toRows)
private def box30328_20_gram187_run0 : Option (Grid 12) := box30328_20_gram187_run0Rows.map Grid.ofRows
private theorem box30328_20_gram187_run0_eq : (box30328_20_gram186_left.bind (run row30328Orientation.signs 32 0x80b6608565838673807363728762605287326532b07171b072a05310321063b882b6658386738753a25382536572a3726372a072b071317063b853b772b571a5867382738753)) = box30328_20_gram187_run0 := by decide +kernel

private def box30328_20_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram187_run0.bind (run row30328Orientation.signs 3 0x80b660856583))).map Grid.toRows)
private def box30328_20_gram187_run32 : Option (Grid 12) := box30328_20_gram187_run32Rows.map Grid.ofRows
private theorem box30328_20_gram187_run32_eq : (box30328_20_gram187_run0.bind (run row30328Orientation.signs 3 0x80b660856583)) = box30328_20_gram187_run32 := by decide +kernel

private theorem box30328_20_gram187_run : box30328_20_gram186_left.bind (run row30328Orientation.signs 35 0x80b6608565838673807363728762605287326532b07171b072a05310321063b882b6658386738753a25382536572a3726372a072b071317063b853b772b571a5867382738753) = box30328_20_gram187_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x80b6608565838673807363728762605287326532b07171b072a05310321063b882b6658386738753a25382536572a3726372a072b071317063b853b772b571a5867382738753 box30328_20_gram187_run0_eq (box30328_20_gram187_run32_eq)

def box30328_20_gram187 : Tree 12 := .close 35 0x80b6608565838673807363728762605287326532b07171b072a05310321063b882b6658386738753a25382536572a3726372a072b071317063b853b772b571a5867382738753
private theorem box30328_20_gram187_checked : box30328_20_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram186_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram187_run (by decide +kernel)

private def box30328_20_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram186_right.bind (run row30328Orientation.signs 18 0x7683637287628732321063b882b686738753825363723170823053b772b571a580738753))).map Grid.toRows)
private def box30328_20_gram188_run0 : Option (Grid 12) := box30328_20_gram188_run0Rows.map Grid.ofRows
private theorem box30328_20_gram188_run0_eq : (box30328_20_gram186_right.bind (run row30328Orientation.signs 18 0x7683637287628732321063b882b686738753825363723170823053b772b571a580738753)) = box30328_20_gram188_run0 := by decide +kernel

private theorem box30328_20_gram188_run : box30328_20_gram186_right.bind (run row30328Orientation.signs 18 0x7683637287628732321063b882b686738753825363723170823053b772b571a580738753) = box30328_20_gram188_run0 :=
  box30328_20_gram188_run0_eq

def box30328_20_gram188 : Tree 12 := .close 18 0x7683637287628732321063b882b686738753825363723170823053b772b571a580738753
private theorem box30328_20_gram188_checked : box30328_20_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram186_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram188_run (by decide +kernel)

def box30328_20_gram186 : Tree 12 := .split 29 0x72a0a25363a2a3726372a07272a0a253a372a07272a087b3a253a372a07272a0b3705310321053b7a072b271b07171b0b370317031b7b07171b0 5 7 (-175963075194442) box30328_20_gram187 box30328_20_gram188
private theorem box30328_20_gram186_checked : box30328_20_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram185_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram186_run box30328_20_gram186_left_eq box30328_20_gram186_right_eq box30328_20_gram187_checked box30328_20_gram188_checked

private def box30328_20_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram185_right.bind (run row30328Orientation.signs 17 0x317232a0a372a072607272a032a053b7a372a07271b072a032a0b370b073a0727230))).map Grid.toRows)
private def box30328_20_gram189_run0 : Option (Grid 12) := box30328_20_gram189_run0Rows.map Grid.ofRows
private theorem box30328_20_gram189_run0_eq : (box30328_20_gram185_right.bind (run row30328Orientation.signs 17 0x317232a0a372a072607272a032a053b7a372a07271b072a032a0b370b073a0727230)) = box30328_20_gram189_run0 := by decide +kernel

private theorem box30328_20_gram189_run : box30328_20_gram185_right.bind (run row30328Orientation.signs 17 0x317232a0a372a072607272a032a053b7a372a07271b072a032a0b370b073a0727230) = box30328_20_gram189_run0 :=
  box30328_20_gram189_run0_eq

private def box30328_20_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram189_run0 0 0 5 7 (-175963075194442) false).map Grid.toRows)
private def box30328_20_gram189_left : Option (Grid 12) := box30328_20_gram189_leftRows.map Grid.ofRows
private theorem box30328_20_gram189_left_eq : splitChild? row30328Orientation.signs box30328_20_gram189_run0 0 0 5 7 (-175963075194442) false = box30328_20_gram189_left := by decide +kernel

private def box30328_20_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram189_run0 0 0 5 7 (-175963075194442) true).map Grid.toRows)
private def box30328_20_gram189_right : Option (Grid 12) := box30328_20_gram189_rightRows.map Grid.ofRows
private theorem box30328_20_gram189_right_eq : splitChild? row30328Orientation.signs box30328_20_gram189_run0 0 0 5 7 (-175963075194442) true = box30328_20_gram189_right := by decide +kernel

private def box30328_20_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram189_left.bind (run row30328Orientation.signs 32 0x807676b56085658380738762865260528732653263b882b665838253637286a0321063b88073a8538753a67272a0317086508230a3b753b7a8b5a0b571a5ba75807387536572))).map Grid.toRows)
private def box30328_20_gram190_run0 : Option (Grid 12) := box30328_20_gram190_run0Rows.map Grid.ofRows
private theorem box30328_20_gram190_run0_eq : (box30328_20_gram189_left.bind (run row30328Orientation.signs 32 0x807676b56085658380738762865260528732653263b882b665838253637286a0321063b88073a8538753a67272a0317086508230a3b753b7a8b5a0b571a5ba75807387536572)) = box30328_20_gram190_run0 := by decide +kernel

private def box30328_20_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram190_run0.bind (run row30328Orientation.signs 3 0x807676b56085))).map Grid.toRows)
private def box30328_20_gram190_run32 : Option (Grid 12) := box30328_20_gram190_run32Rows.map Grid.ofRows
private theorem box30328_20_gram190_run32_eq : (box30328_20_gram190_run0.bind (run row30328Orientation.signs 3 0x807676b56085)) = box30328_20_gram190_run32 := by decide +kernel

private theorem box30328_20_gram190_run : box30328_20_gram189_left.bind (run row30328Orientation.signs 35 0x807676b56085658380738762865260528732653263b882b665838253637286a0321063b88073a8538753a67272a0317086508230a3b753b7a8b5a0b571a5ba75807387536572) = box30328_20_gram190_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x807676b56085658380738762865260528732653263b882b665838253637286a0321063b88073a8538753a67272a0317086508230a3b753b7a8b5a0b571a5ba75807387536572 box30328_20_gram190_run0_eq (box30328_20_gram190_run32_eq)

def box30328_20_gram190 : Tree 12 := .close 35 0x807676b56085658380738762865260528732653263b882b665838253637286a0321063b88073a8538753a67272a0317086508230a3b753b7a8b5a0b571a5ba75807387536572
private theorem box30328_20_gram190_checked : box30328_20_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram189_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram190_run (by decide +kernel)

private def box30328_20_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram189_right.bind (run row30328Orientation.signs 24 0x80738762805272a082b6a253825386a08230531032108073a8538753a672a07260723170a3b753b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_20_gram191_run0 : Option (Grid 12) := box30328_20_gram191_run0Rows.map Grid.ofRows
private theorem box30328_20_gram191_run0_eq : (box30328_20_gram189_right.bind (run row30328Orientation.signs 24 0x80738762805272a082b6a253825386a08230531032108073a8538753a672a07260723170a3b753b7a8b572b571a5ba75)) = box30328_20_gram191_run0 := by decide +kernel

private theorem box30328_20_gram191_run : box30328_20_gram189_right.bind (run row30328Orientation.signs 24 0x80738762805272a082b6a253825386a08230531032108073a8538753a672a07260723170a3b753b7a8b572b571a5ba75) = box30328_20_gram191_run0 :=
  box30328_20_gram191_run0_eq

def box30328_20_gram191 : Tree 12 := .close 24 0x80738762805272a082b6a253825386a08230531032108073a8538753a672a07260723170a3b753b7a8b572b571a5ba75
private theorem box30328_20_gram191_checked : box30328_20_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram191_run (by decide +kernel)

def box30328_20_gram189 : Tree 12 := .split 17 0x317232a0a372a072607272a032a053b7a372a07271b072a032a0b370b073a0727230 5 7 (-175963075194442) box30328_20_gram190 box30328_20_gram191
private theorem box30328_20_gram189_checked : box30328_20_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram185_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram189_run box30328_20_gram189_left_eq box30328_20_gram189_right_eq box30328_20_gram190_checked box30328_20_gram191_checked

def box30328_20_gram185 : Tree 12 := .split 60 0xa051a1b0b3a072b5a0b571a5b073a372a172b052b271a05171b0b3a072a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a0312072b5a0b571a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (104582511931712) box30328_20_gram186 box30328_20_gram189
private theorem box30328_20_gram185_checked : box30328_20_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram185_run box30328_20_gram185_left_eq box30328_20_gram185_right_eq box30328_20_gram186_checked box30328_20_gram189_checked

def box30328_20_gram181 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (127490167093844) box30328_20_gram182 box30328_20_gram185
private theorem box30328_20_gram181_checked : box30328_20_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram181_run box30328_20_gram181_left_eq box30328_20_gram181_right_eq box30328_20_gram182_checked box30328_20_gram185_checked

def box30328_20_gram167 : Tree 12 := .split 2 0x80737230 5 7 (-186531036850064) box30328_20_gram168 box30328_20_gram181
theorem box30328_20_gram167_checked : box30328_20_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram167_run box30328_20_gram167_left_eq box30328_20_gram167_right_eq box30328_20_gram168_checked box30328_20_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
