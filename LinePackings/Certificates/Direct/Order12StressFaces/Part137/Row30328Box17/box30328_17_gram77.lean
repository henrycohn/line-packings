module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_17_gram77_run0 : Option (Grid 12) := box30328_17_gram77_run0Rows.map Grid.ofRows
private theorem box30328_17_gram77_run0_eq : (box30328_17_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_17_gram77_run0 := by decide +kernel

private theorem box30328_17_gram77_run : box30328_17_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_17_gram77_run0 :=
  box30328_17_gram77_run0_eq

private def box30328_17_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram77_run0 0 0 0 5 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram77_left : Option (Grid 12) := box30328_17_gram77_leftRows.map Grid.ofRows
private theorem box30328_17_gram77_left_eq : splitChild? row30328Orientation.signs box30328_17_gram77_run0 0 0 0 5 (91901038730146) false = box30328_17_gram77_left := by decide +kernel

private def box30328_17_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram77_run0 0 0 0 5 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram77_right : Option (Grid 12) := box30328_17_gram77_rightRows.map Grid.ofRows
private theorem box30328_17_gram77_right_eq : splitChild? row30328Orientation.signs box30328_17_gram77_run0 0 0 0 5 (91901038730146) true = box30328_17_gram77_right := by decide +kernel

private def box30328_17_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram77_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram78_run0 : Option (Grid 12) := box30328_17_gram78_run0Rows.map Grid.ofRows
private theorem box30328_17_gram78_run0_eq : (box30328_17_gram77_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram78_run0 := by decide +kernel

private theorem box30328_17_gram78_run : box30328_17_gram77_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram78_run0 :=
  box30328_17_gram78_run0_eq

private def box30328_17_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram78_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram78_left : Option (Grid 12) := box30328_17_gram78_leftRows.map Grid.ofRows
private theorem box30328_17_gram78_left_eq : splitChild? row30328Orientation.signs box30328_17_gram78_run0 0 0 0 7 (137985745758451) false = box30328_17_gram78_left := by decide +kernel

private def box30328_17_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram78_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram78_right : Option (Grid 12) := box30328_17_gram78_rightRows.map Grid.ofRows
private theorem box30328_17_gram78_right_eq : splitChild? row30328Orientation.signs box30328_17_gram78_run0 0 0 0 7 (137985745758451) true = box30328_17_gram78_right := by decide +kernel

private def box30328_17_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram78_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a372a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_17_gram79_run0 : Option (Grid 12) := box30328_17_gram79_run0Rows.map Grid.ofRows
private theorem box30328_17_gram79_run0_eq : (box30328_17_gram78_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a372a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a072)) = box30328_17_gram79_run0 := by decide +kernel

private theorem box30328_17_gram79_run : box30328_17_gram78_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a372a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a072) = box30328_17_gram79_run0 :=
  box30328_17_gram79_run0_eq

private def box30328_17_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram79_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram79_left : Option (Grid 12) := box30328_17_gram79_leftRows.map Grid.ofRows
private theorem box30328_17_gram79_left_eq : splitChild? row30328Orientation.signs box30328_17_gram79_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram79_left := by decide +kernel

private def box30328_17_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram79_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram79_right : Option (Grid 12) := box30328_17_gram79_rightRows.map Grid.ofRows
private theorem box30328_17_gram79_right_eq : splitChild? row30328Orientation.signs box30328_17_gram79_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram79_right := by decide +kernel

private def box30328_17_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram79_left.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5a37232705320721071a572a03120a1b771a5ba75a07272a07120))).map Grid.toRows)
private def box30328_17_gram80_run0 : Option (Grid 12) := box30328_17_gram80_run0Rows.map Grid.ofRows
private theorem box30328_17_gram80_run0_eq : (box30328_17_gram79_left.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5a37232705320721071a572a03120a1b771a5ba75a07272a07120)) = box30328_17_gram80_run0 := by decide +kernel

private theorem box30328_17_gram80_run : box30328_17_gram79_left.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5a37232705320721071a572a03120a1b771a5ba75a07272a07120) = box30328_17_gram80_run0 :=
  box30328_17_gram80_run0_eq

def box30328_17_gram80 : Tree 12 := .close 20 0x705353705320321053b731b7b3a5a37232705320721071a572a03120a1b771a5ba75a07272a07120
private theorem box30328_17_gram80_checked : box30328_17_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram79_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram80_run (by decide +kernel)

private def box30328_17_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram79_right.bind (run row30328Orientation.signs 11 0x53705320321053b731b7b3a7b3a571a5ba7553203120))).map Grid.toRows)
private def box30328_17_gram81_run0 : Option (Grid 12) := box30328_17_gram81_run0Rows.map Grid.ofRows
private theorem box30328_17_gram81_run0_eq : (box30328_17_gram79_right.bind (run row30328Orientation.signs 11 0x53705320321053b731b7b3a7b3a571a5ba7553203120)) = box30328_17_gram81_run0 := by decide +kernel

private theorem box30328_17_gram81_run : box30328_17_gram79_right.bind (run row30328Orientation.signs 11 0x53705320321053b731b7b3a7b3a571a5ba7553203120) = box30328_17_gram81_run0 :=
  box30328_17_gram81_run0_eq

def box30328_17_gram81 : Tree 12 := .close 11 0x53705320321053b731b7b3a7b3a571a5ba7553203120
private theorem box30328_17_gram81_checked : box30328_17_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram79_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram81_run (by decide +kernel)

def box30328_17_gram79 : Tree 12 := .split 19 0xa1b753a771a5a372a07272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a072 5 7 (-142641634079700) box30328_17_gram80 box30328_17_gram81
private theorem box30328_17_gram79_checked : box30328_17_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram79_run box30328_17_gram79_left_eq box30328_17_gram79_right_eq box30328_17_gram80_checked box30328_17_gram81_checked

private def box30328_17_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram78_right.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a580536572a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a0736372a07232707230))).map Grid.toRows)
private def box30328_17_gram82_run0 : Option (Grid 12) := box30328_17_gram82_run0Rows.map Grid.ofRows
private theorem box30328_17_gram82_run0_eq : (box30328_17_gram78_right.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a580536572a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a0736372a07232707230)) = box30328_17_gram82_run0 := by decide +kernel

private def box30328_17_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram82_run0.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a58053))).map Grid.toRows)
private def box30328_17_gram82_run32 : Option (Grid 12) := box30328_17_gram82_run32Rows.map Grid.ofRows
private theorem box30328_17_gram82_run32_eq : (box30328_17_gram82_run0.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a58053)) = box30328_17_gram82_run32 := by decide +kernel

private def box30328_17_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram82_run32.bind (run row30328Orientation.signs 4 0x5320321053b7b376))).map Grid.toRows)
private def box30328_17_gram82_run64 : Option (Grid 12) := box30328_17_gram82_run64Rows.map Grid.ofRows
private theorem box30328_17_gram82_run64_eq : (box30328_17_gram82_run32.bind (run row30328Orientation.signs 4 0x5320321053b7b376)) = box30328_17_gram82_run64 := by decide +kernel

private theorem box30328_17_gram82_run : box30328_17_gram78_right.bind (run row30328Orientation.signs 68 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a580536572a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a0736372a07232707230) = box30328_17_gram82_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a580536572a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a0736372a07232707230 box30328_17_gram82_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a58053 box30328_17_gram82_run32_eq (box30328_17_gram82_run64_eq))

def box30328_17_gram82 : Tree 12 := .close 68 0x5320321053b7b3763276317671a5a132637032707260762071206120312063b86073865032506520532063b853b7b3a560738053a37272a0637086503250532063b853b7b3a580536572a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a0736372a07232707230
private theorem box30328_17_gram82_checked : box30328_17_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram78_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram82_run (by decide +kernel)

def box30328_17_gram78 : Tree 12 := .split 1 0x2150 0 7 (137985745758451) box30328_17_gram79 box30328_17_gram82
private theorem box30328_17_gram78_checked : box30328_17_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram77_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram78_run box30328_17_gram78_left_eq box30328_17_gram78_right_eq box30328_17_gram79_checked box30328_17_gram82_checked

private def box30328_17_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram77_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_17_gram83_run0 : Option (Grid 12) := box30328_17_gram83_run0Rows.map Grid.ofRows
private theorem box30328_17_gram83_run0_eq : (box30328_17_gram77_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_17_gram83_run0 := by decide +kernel

private theorem box30328_17_gram83_run : box30328_17_gram77_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_17_gram83_run0 :=
  box30328_17_gram83_run0_eq

private def box30328_17_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram83_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram83_left : Option (Grid 12) := box30328_17_gram83_leftRows.map Grid.ofRows
private theorem box30328_17_gram83_left_eq : splitChild? row30328Orientation.signs box30328_17_gram83_run0 0 0 0 7 (137985745758451) false = box30328_17_gram83_left := by decide +kernel

private def box30328_17_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram83_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram83_right : Option (Grid 12) := box30328_17_gram83_rightRows.map Grid.ofRows
private theorem box30328_17_gram83_right_eq : splitChild? row30328Orientation.signs box30328_17_gram83_run0 0 0 0 7 (137985745758451) true = box30328_17_gram83_right := by decide +kernel

private def box30328_17_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram83_left.bind (run row30328Orientation.signs 4 0xa1b771a5a1b77120))).map Grid.toRows)
private def box30328_17_gram84_run0 : Option (Grid 12) := box30328_17_gram84_run0Rows.map Grid.ofRows
private theorem box30328_17_gram84_run0_eq : (box30328_17_gram83_left.bind (run row30328Orientation.signs 4 0xa1b771a5a1b77120)) = box30328_17_gram84_run0 := by decide +kernel

private theorem box30328_17_gram84_run : box30328_17_gram83_left.bind (run row30328Orientation.signs 4 0xa1b771a5a1b77120) = box30328_17_gram84_run0 :=
  box30328_17_gram84_run0_eq

private def box30328_17_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram84_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram84_left : Option (Grid 12) := box30328_17_gram84_leftRows.map Grid.ofRows
private theorem box30328_17_gram84_left_eq : splitChild? row30328Orientation.signs box30328_17_gram84_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram84_left := by decide +kernel

private def box30328_17_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram84_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram84_right : Option (Grid 12) := box30328_17_gram84_rightRows.map Grid.ofRows
private theorem box30328_17_gram84_right_eq : splitChild? row30328Orientation.signs box30328_17_gram84_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram84_right := by decide +kernel

private def box30328_17_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram84_left.bind (run row30328Orientation.signs 14 0x72a0a07272a0a07272a0a07272a071a5a07272a0a1b771a5ba75a072))).map Grid.toRows)
private def box30328_17_gram85_run0 : Option (Grid 12) := box30328_17_gram85_run0Rows.map Grid.ofRows
private theorem box30328_17_gram85_run0_eq : (box30328_17_gram84_left.bind (run row30328Orientation.signs 14 0x72a0a07272a0a07272a0a07272a071a5a07272a0a1b771a5ba75a072)) = box30328_17_gram85_run0 := by decide +kernel

private theorem box30328_17_gram85_run : box30328_17_gram84_left.bind (run row30328Orientation.signs 14 0x72a0a07272a0a07272a0a07272a071a5a07272a0a1b771a5ba75a072) = box30328_17_gram85_run0 :=
  box30328_17_gram85_run0_eq

private def box30328_17_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram85_run0 0 0 0 5 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram85_left : Option (Grid 12) := box30328_17_gram85_leftRows.map Grid.ofRows
private theorem box30328_17_gram85_left_eq : splitChild? row30328Orientation.signs box30328_17_gram85_run0 0 0 0 5 (103422215487222) false = box30328_17_gram85_left := by decide +kernel

private def box30328_17_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram85_run0 0 0 0 5 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram85_right : Option (Grid 12) := box30328_17_gram85_rightRows.map Grid.ofRows
private theorem box30328_17_gram85_right_eq : splitChild? row30328Orientation.signs box30328_17_gram85_run0 0 0 0 5 (103422215487222) true = box30328_17_gram85_right := by decide +kernel

private def box30328_17_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram85_left.bind (run row30328Orientation.signs 32 0x50b7b08780b68675b075b0735073875370536072b352b05253705320321053b731b7b3a5b1a5a372b27132705320721053a771a5a175a372a1b73270712072102150))).map Grid.toRows)
private def box30328_17_gram86_run0 : Option (Grid 12) := box30328_17_gram86_run0Rows.map Grid.ofRows
private theorem box30328_17_gram86_run0_eq : (box30328_17_gram85_left.bind (run row30328Orientation.signs 32 0x50b7b08780b68675b075b0735073875370536072b352b05253705320321053b731b7b3a5b1a5a372b27132705320721053a771a5a175a372a1b73270712072102150)) = box30328_17_gram86_run0 := by decide +kernel

private def box30328_17_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram86_run0.bind (run row30328Orientation.signs 1 0x50b7))).map Grid.toRows)
private def box30328_17_gram86_run32 : Option (Grid 12) := box30328_17_gram86_run32Rows.map Grid.ofRows
private theorem box30328_17_gram86_run32_eq : (box30328_17_gram86_run0.bind (run row30328Orientation.signs 1 0x50b7)) = box30328_17_gram86_run32 := by decide +kernel

private theorem box30328_17_gram86_run : box30328_17_gram85_left.bind (run row30328Orientation.signs 33 0x50b7b08780b68675b075b0735073875370536072b352b05253705320321053b731b7b3a5b1a5a372b27132705320721053a771a5a175a372a1b73270712072102150) = box30328_17_gram86_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x50b7b08780b68675b075b0735073875370536072b352b05253705320321053b731b7b3a5b1a5a372b27132705320721053a771a5a175a372a1b73270712072102150 box30328_17_gram86_run0_eq (box30328_17_gram86_run32_eq)

def box30328_17_gram86 : Tree 12 := .close 33 0x50b7b08780b68675b075b0735073875370536072b352b05253705320321053b731b7b3a5b1a5a372b27132705320721053a771a5a175a372a1b73270712072102150
private theorem box30328_17_gram86_checked : box30328_17_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram85_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram86_run (by decide +kernel)

private def box30328_17_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram85_right.bind (run row30328Orientation.signs 32 0x8562853265328230321063b882b6658380536372865031505320b210321063b853b731b7b3a5b0738053a37286505320321053b731b7b3a56572a372607253207210321053a771a5a372a17231723270721071a5a1b771202150))).map Grid.toRows)
private def box30328_17_gram87_run0 : Option (Grid 12) := box30328_17_gram87_run0Rows.map Grid.ofRows
private theorem box30328_17_gram87_run0_eq : (box30328_17_gram85_right.bind (run row30328Orientation.signs 32 0x8562853265328230321063b882b6658380536372865031505320b210321063b853b731b7b3a5b0738053a37286505320321053b731b7b3a56572a372607253207210321053a771a5a372a17231723270721071a5a1b771202150)) = box30328_17_gram87_run0 := by decide +kernel

private def box30328_17_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram87_run0.bind (run row30328Orientation.signs 13 0x8562853265328230321063b882b6658380536372865031505320))).map Grid.toRows)
private def box30328_17_gram87_run32 : Option (Grid 12) := box30328_17_gram87_run32Rows.map Grid.ofRows
private theorem box30328_17_gram87_run32_eq : (box30328_17_gram87_run0.bind (run row30328Orientation.signs 13 0x8562853265328230321063b882b6658380536372865031505320)) = box30328_17_gram87_run32 := by decide +kernel

private theorem box30328_17_gram87_run : box30328_17_gram85_right.bind (run row30328Orientation.signs 45 0x8562853265328230321063b882b6658380536372865031505320b210321063b853b731b7b3a5b0738053a37286505320321053b731b7b3a56572a372607253207210321053a771a5a372a17231723270721071a5a1b771202150) = box30328_17_gram87_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8562853265328230321063b882b6658380536372865031505320b210321063b853b731b7b3a5b0738053a37286505320321053b731b7b3a56572a372607253207210321053a771a5a372a17231723270721071a5a1b771202150 box30328_17_gram87_run0_eq (box30328_17_gram87_run32_eq)

def box30328_17_gram87 : Tree 12 := .close 45 0x8562853265328230321063b882b6658380536372865031505320b210321063b853b731b7b3a5b0738053a37286505320321053b731b7b3a56572a372607253207210321053a771a5a372a17231723270721071a5a1b771202150
private theorem box30328_17_gram87_checked : box30328_17_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram85_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram87_run (by decide +kernel)

def box30328_17_gram85 : Tree 12 := .split 14 0x72a0a07272a0a07272a0a07272a071a5a07272a0a1b771a5ba75a072 0 5 (103422215487222) box30328_17_gram86 box30328_17_gram87
private theorem box30328_17_gram85_checked : box30328_17_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram84_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram85_run box30328_17_gram85_left_eq box30328_17_gram85_right_eq box30328_17_gram86_checked box30328_17_gram87_checked

private def box30328_17_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram84_right.bind (run row30328Orientation.signs 13 0x705353705320321053a7a37231723270721071a5a1b771a5ba75))).map Grid.toRows)
private def box30328_17_gram88_run0 : Option (Grid 12) := box30328_17_gram88_run0Rows.map Grid.ofRows
private theorem box30328_17_gram88_run0_eq : (box30328_17_gram84_right.bind (run row30328Orientation.signs 13 0x705353705320321053a7a37231723270721071a5a1b771a5ba75)) = box30328_17_gram88_run0 := by decide +kernel

private theorem box30328_17_gram88_run : box30328_17_gram84_right.bind (run row30328Orientation.signs 13 0x705353705320321053a7a37231723270721071a5a1b771a5ba75) = box30328_17_gram88_run0 :=
  box30328_17_gram88_run0_eq

def box30328_17_gram88 : Tree 12 := .close 13 0x705353705320321053a7a37231723270721071a5a1b771a5ba75
private theorem box30328_17_gram88_checked : box30328_17_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram88_run (by decide +kernel)

def box30328_17_gram84 : Tree 12 := .split 4 0xa1b771a5a1b77120 5 7 (-142641634079700) box30328_17_gram85 box30328_17_gram88
private theorem box30328_17_gram84_checked : box30328_17_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram84_run box30328_17_gram84_left_eq box30328_17_gram84_right_eq box30328_17_gram85_checked box30328_17_gram88_checked

private def box30328_17_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram83_right.bind (run row30328Orientation.signs 30 0x53a7a072607272a0a07272a03270a372a07272a0a07272a0a07272a0a07272a06572a07272a07120a07272a0a07272a0a07380736372a07232707230))).map Grid.toRows)
private def box30328_17_gram89_run0 : Option (Grid 12) := box30328_17_gram89_run0Rows.map Grid.ofRows
private theorem box30328_17_gram89_run0_eq : (box30328_17_gram83_right.bind (run row30328Orientation.signs 30 0x53a7a072607272a0a07272a03270a372a07272a0a07272a0a07272a0a07272a06572a07272a07120a07272a0a07272a0a07380736372a07232707230)) = box30328_17_gram89_run0 := by decide +kernel

private theorem box30328_17_gram89_run : box30328_17_gram83_right.bind (run row30328Orientation.signs 30 0x53a7a072607272a0a07272a03270a372a07272a0a07272a0a07272a0a07272a06572a07272a07120a07272a0a07272a0a07380736372a07232707230) = box30328_17_gram89_run0 :=
  box30328_17_gram89_run0_eq

private def box30328_17_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram89_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram89_left : Option (Grid 12) := box30328_17_gram89_leftRows.map Grid.ofRows
private theorem box30328_17_gram89_left_eq : splitChild? row30328Orientation.signs box30328_17_gram89_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram89_left := by decide +kernel

private def box30328_17_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram89_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram89_right : Option (Grid 12) := box30328_17_gram89_rightRows.map Grid.ofRows
private theorem box30328_17_gram89_right_eq : splitChild? row30328Orientation.signs box30328_17_gram89_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram89_right := by decide +kernel

private def box30328_17_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram89_left.bind (run row30328Orientation.signs 32 0x70626052703232707260762065878765607360728732325087306520532063b853b782b6607386528052b3a072a06370327082508230b21063b882b6b07380536572a372a072b052b3a072a032708650b21053b7b0738053b3a26572a372a0726072b05272a0532053b7b2a7b3a5b2a5ba75a372a07272a032705320))).map Grid.toRows)
private def box30328_17_gram90_run0 : Option (Grid 12) := box30328_17_gram90_run0Rows.map Grid.ofRows
private theorem box30328_17_gram90_run0_eq : (box30328_17_gram89_left.bind (run row30328Orientation.signs 32 0x70626052703232707260762065878765607360728732325087306520532063b853b782b6607386528052b3a072a06370327082508230b21063b882b6b07380536572a372a072b052b3a072a032708650b21053b7b0738053b3a26572a372a0726072b05272a0532053b7b2a7b3a5b2a5ba75a372a07272a032705320)) = box30328_17_gram90_run0 := by decide +kernel

private def box30328_17_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram90_run0.bind (run row30328Orientation.signs 30 0x70626052703232707260762065878765607360728732325087306520532063b853b782b6607386528052b3a072a06370327082508230b21063b882b6))).map Grid.toRows)
private def box30328_17_gram90_run32 : Option (Grid 12) := box30328_17_gram90_run32Rows.map Grid.ofRows
private theorem box30328_17_gram90_run32_eq : (box30328_17_gram90_run0.bind (run row30328Orientation.signs 30 0x70626052703232707260762065878765607360728732325087306520532063b853b782b6607386528052b3a072a06370327082508230b21063b882b6)) = box30328_17_gram90_run32 := by decide +kernel

private theorem box30328_17_gram90_run : box30328_17_gram89_left.bind (run row30328Orientation.signs 62 0x70626052703232707260762065878765607360728732325087306520532063b853b782b6607386528052b3a072a06370327082508230b21063b882b6b07380536572a372a072b052b3a072a032708650b21053b7b0738053b3a26572a372a0726072b05272a0532053b7b2a7b3a5b2a5ba75a372a07272a032705320) = box30328_17_gram90_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x70626052703232707260762065878765607360728732325087306520532063b853b782b6607386528052b3a072a06370327082508230b21063b882b6b07380536572a372a072b052b3a072a032708650b21053b7b0738053b3a26572a372a0726072b05272a0532053b7b2a7b3a5b2a5ba75a372a07272a032705320 box30328_17_gram90_run0_eq (box30328_17_gram90_run32_eq)

def box30328_17_gram90 : Tree 12 := .close 62 0x70626052703232707260762065878765607360728732325087306520532063b853b782b6607386528052b3a072a06370327082508230b21063b882b6b07380536572a372a072b052b3a072a032708650b21053b7b0738053b3a26572a372a0726072b05272a0532053b7b2a7b3a5b2a5ba75a372a07272a032705320
private theorem box30328_17_gram90_checked : box30328_17_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram89_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram90_run (by decide +kernel)

private def box30328_17_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram89_right.bind (run row30328Orientation.signs 31 0x652060b8658780b686758765b0736073875380536372b052653232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37286505320a120))).map Grid.toRows)
private def box30328_17_gram91_run0 : Option (Grid 12) := box30328_17_gram91_run0Rows.map Grid.ofRows
private theorem box30328_17_gram91_run0_eq : (box30328_17_gram89_right.bind (run row30328Orientation.signs 31 0x652060b8658780b686758765b0736073875380536372b052653232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37286505320a120)) = box30328_17_gram91_run0 := by decide +kernel

private theorem box30328_17_gram91_run : box30328_17_gram89_right.bind (run row30328Orientation.signs 31 0x652060b8658780b686758765b0736073875380536372b052653232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37286505320a120) = box30328_17_gram91_run0 :=
  box30328_17_gram91_run0_eq

def box30328_17_gram91 : Tree 12 := .close 31 0x652060b8658780b686758765b0736073875380536372b052653232505320b210321063b853b731b765a7b3a7b2a7b0a7b3a571a5ba75a37286505320a120
private theorem box30328_17_gram91_checked : box30328_17_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram89_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram91_run (by decide +kernel)

def box30328_17_gram89 : Tree 12 := .split 30 0x53a7a072607272a0a07272a03270a372a07272a0a07272a0a07272a0a07272a06572a07272a07120a07272a0a07272a0a07380736372a07232707230 5 7 (-142641634079700) box30328_17_gram90 box30328_17_gram91
private theorem box30328_17_gram89_checked : box30328_17_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram89_run box30328_17_gram89_left_eq box30328_17_gram89_right_eq box30328_17_gram90_checked box30328_17_gram91_checked

def box30328_17_gram83 : Tree 12 := .split 2 0x31202150 0 7 (137985745758451) box30328_17_gram84 box30328_17_gram89
private theorem box30328_17_gram83_checked : box30328_17_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram83_run box30328_17_gram83_left_eq box30328_17_gram83_right_eq box30328_17_gram84_checked box30328_17_gram89_checked

def box30328_17_gram77 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (91901038730146) box30328_17_gram78 box30328_17_gram83
theorem box30328_17_gram77_checked : box30328_17_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram77_run box30328_17_gram77_left_eq box30328_17_gram77_right_eq box30328_17_gram78_checked box30328_17_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
