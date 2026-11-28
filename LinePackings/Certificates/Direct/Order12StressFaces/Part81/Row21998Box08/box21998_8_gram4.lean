module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

/-! # Gram checks for row 21998 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram3_left.bind (run row21998Orientation.signs 5 0x84969460b09390838130))).map Grid.toRows)
private def box21998_8_gram4_run0 : Option (Grid 12) := box21998_8_gram4_run0Rows.map Grid.ofRows
private theorem box21998_8_gram4_run0_eq : (box21998_8_gram3_left.bind (run row21998Orientation.signs 5 0x84969460b09390838130)) = box21998_8_gram4_run0 := by decide +kernel

private theorem box21998_8_gram4_run : box21998_8_gram3_left.bind (run row21998Orientation.signs 5 0x84969460b09390838130) = box21998_8_gram4_run0 :=
  box21998_8_gram4_run0_eq

private def box21998_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram4_run0 0 0 2 8 (67009166706465) false).map Grid.toRows)
private def box21998_8_gram4_left : Option (Grid 12) := box21998_8_gram4_leftRows.map Grid.ofRows
private theorem box21998_8_gram4_left_eq : splitChild? row21998Orientation.signs box21998_8_gram4_run0 0 0 2 8 (67009166706465) false = box21998_8_gram4_left := by decide +kernel

private def box21998_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram4_run0 0 0 2 8 (67009166706465) true).map Grid.toRows)
private def box21998_8_gram4_right : Option (Grid 12) := box21998_8_gram4_rightRows.map Grid.ofRows
private theorem box21998_8_gram4_right_eq : splitChild? row21998Orientation.signs box21998_8_gram4_run0 0 0 2 8 (67009166706465) true = box21998_8_gram4_right := by decide +kernel

private def box21998_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram4_left.bind (run row21998Orientation.signs 7 0xb0517398b19897837382b182b832))).map Grid.toRows)
private def box21998_8_gram5_run0 : Option (Grid 12) := box21998_8_gram5_run0Rows.map Grid.ofRows
private theorem box21998_8_gram5_run0_eq : (box21998_8_gram4_left.bind (run row21998Orientation.signs 7 0xb0517398b19897837382b182b832)) = box21998_8_gram5_run0 := by decide +kernel

private theorem box21998_8_gram5_run : box21998_8_gram4_left.bind (run row21998Orientation.signs 7 0xb0517398b19897837382b182b832) = box21998_8_gram5_run0 :=
  box21998_8_gram5_run0_eq

private def box21998_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram5_run0 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box21998_8_gram5_left : Option (Grid 12) := box21998_8_gram5_leftRows.map Grid.ofRows
private theorem box21998_8_gram5_left_eq : splitChild? row21998Orientation.signs box21998_8_gram5_run0 0 0 0 8 (139403343787288) false = box21998_8_gram5_left := by decide +kernel

private def box21998_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram5_run0 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box21998_8_gram5_right : Option (Grid 12) := box21998_8_gram5_rightRows.map Grid.ofRows
private theorem box21998_8_gram5_right_eq : splitChild? row21998Orientation.signs box21998_8_gram5_run0 0 0 0 8 (139403343787288) true = box21998_8_gram5_right := by decide +kernel

private def box21998_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram5_left.bind (run row21998Orientation.signs 32 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b1909460b120321085b973989783b253215395b27382b05153219130b1209510851032107398b198b098978392839083b25321537382b83232515321918021808130))).map Grid.toRows)
private def box21998_8_gram6_run0 : Option (Grid 12) := box21998_8_gram6_run0Rows.map Grid.ofRows
private theorem box21998_8_gram6_run0_eq : (box21998_8_gram5_left.bind (run row21998Orientation.signs 32 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b1909460b120321085b973989783b253215395b27382b05153219130b1209510851032107398b198b098978392839083b25321537382b83232515321918021808130)) = box21998_8_gram6_run0 := by decide +kernel

private def box21998_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram6_run0.bind (run row21998Orientation.signs 32 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b190))).map Grid.toRows)
private def box21998_8_gram6_run32 : Option (Grid 12) := box21998_8_gram6_run32Rows.map Grid.ofRows
private theorem box21998_8_gram6_run32_eq : (box21998_8_gram6_run0.bind (run row21998Orientation.signs 32 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b190)) = box21998_8_gram6_run32 := by decide +kernel

private def box21998_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram6_run32.bind (run row21998Orientation.signs 4 0x8074708284728491))).map Grid.toRows)
private def box21998_8_gram6_run64 : Option (Grid 12) := box21998_8_gram6_run64Rows.map Grid.ofRows
private theorem box21998_8_gram6_run64_eq : (box21998_8_gram6_run32.bind (run row21998Orientation.signs 4 0x8074708284728491)) = box21998_8_gram6_run64 := by decide +kernel

private theorem box21998_8_gram6_run : box21998_8_gram5_left.bind (run row21998Orientation.signs 68 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b1909460b120321085b973989783b253215395b27382b05153219130b1209510851032107398b198b098978392839083b25321537382b83232515321918021808130) = box21998_8_gram6_run64 :=
  run_from_eq row21998Orientation.signs 32 36 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b1909460b120321085b973989783b253215395b27382b05153219130b1209510851032107398b198b098978392839083b25321537382b83232515321918021808130 box21998_8_gram6_run0_eq (run_from_eq row21998Orientation.signs 32 4 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b190 box21998_8_gram6_run32_eq (box21998_8_gram6_run64_eq))

def box21998_8_gram6 : Tree 12 := .close 68 0x807470828472849174914091978142b091b0b4909460b1508130b12074ba80b982b6429671859283b25360b2b682b73271324091b0515321502191b0b890b6908690b490b390b1909460b120321085b973989783b253215395b27382b05153219130b1209510851032107398b198b098978392839083b25321537382b83232515321918021808130
private theorem box21998_8_gram6_checked : box21998_8_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram6_run (by decide +kernel)

private def box21998_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram5_right.bind (run row21998Orientation.signs 32 0x9087709490744091978171909460974074ba71947094b7324091b4907490946074ba7398b73240919781b051b490719094607398b19840919781b0517190978094609130b198b09390837382b1827082b832328091808130))).map Grid.toRows)
private def box21998_8_gram7_run0 : Option (Grid 12) := box21998_8_gram7_run0Rows.map Grid.ofRows
private theorem box21998_8_gram7_run0_eq : (box21998_8_gram5_right.bind (run row21998Orientation.signs 32 0x9087709490744091978171909460974074ba71947094b7324091b4907490946074ba7398b73240919781b051b490719094607398b19840919781b0517190978094609130b198b09390837382b1827082b832328091808130)) = box21998_8_gram7_run0 := by decide +kernel

private def box21998_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram7_run0.bind (run row21998Orientation.signs 12 0x9087709490744091978171909460974074ba71947094b732))).map Grid.toRows)
private def box21998_8_gram7_run32 : Option (Grid 12) := box21998_8_gram7_run32Rows.map Grid.ofRows
private theorem box21998_8_gram7_run32_eq : (box21998_8_gram7_run0.bind (run row21998Orientation.signs 12 0x9087709490744091978171909460974074ba71947094b732)) = box21998_8_gram7_run32 := by decide +kernel

private theorem box21998_8_gram7_run : box21998_8_gram5_right.bind (run row21998Orientation.signs 44 0x9087709490744091978171909460974074ba71947094b7324091b4907490946074ba7398b73240919781b051b490719094607398b19840919781b0517190978094609130b198b09390837382b1827082b832328091808130) = box21998_8_gram7_run32 :=
  run_from_eq row21998Orientation.signs 32 12 0x9087709490744091978171909460974074ba71947094b7324091b4907490946074ba7398b73240919781b051b490719094607398b19840919781b0517190978094609130b198b09390837382b1827082b832328091808130 box21998_8_gram7_run0_eq (box21998_8_gram7_run32_eq)

def box21998_8_gram7 : Tree 12 := .close 44 0x9087709490744091978171909460974074ba71947094b7324091b4907490946074ba7398b73240919781b051b490719094607398b19840919781b0517190978094609130b198b09390837382b1827082b832328091808130
private theorem box21998_8_gram7_checked : box21998_8_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram7_run (by decide +kernel)

def box21998_8_gram5 : Tree 12 := .split 7 0xb0517398b19897837382b182b832 0 8 (139403343787288) box21998_8_gram6 box21998_8_gram7
private theorem box21998_8_gram5_checked : box21998_8_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram5_run box21998_8_gram5_left_eq box21998_8_gram5_right_eq box21998_8_gram6_checked box21998_8_gram7_checked

private def box21998_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram4_right.bind (run row21998Orientation.signs 21 0xb0513210b1989783b25321537382b132b89032102153b0513210b198b2532153b832b132321071522180))).map Grid.toRows)
private def box21998_8_gram8_run0 : Option (Grid 12) := box21998_8_gram8_run0Rows.map Grid.ofRows
private theorem box21998_8_gram8_run0_eq : (box21998_8_gram4_right.bind (run row21998Orientation.signs 21 0xb0513210b1989783b25321537382b132b89032102153b0513210b198b2532153b832b132321071522180)) = box21998_8_gram8_run0 := by decide +kernel

private theorem box21998_8_gram8_run : box21998_8_gram4_right.bind (run row21998Orientation.signs 21 0xb0513210b1989783b25321537382b132b89032102153b0513210b198b2532153b832b132321071522180) = box21998_8_gram8_run0 :=
  box21998_8_gram8_run0_eq

private def box21998_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram8_run0 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box21998_8_gram8_left : Option (Grid 12) := box21998_8_gram8_leftRows.map Grid.ofRows
private theorem box21998_8_gram8_left_eq : splitChild? row21998Orientation.signs box21998_8_gram8_run0 0 0 0 8 (139403343787288) false = box21998_8_gram8_left := by decide +kernel

private def box21998_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram8_run0 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box21998_8_gram8_right : Option (Grid 12) := box21998_8_gram8_rightRows.map Grid.ofRows
private theorem box21998_8_gram8_right_eq : splitChild? row21998Orientation.signs box21998_8_gram8_run0 0 0 0 8 (139403343787288) true = box21998_8_gram8_right := by decide +kernel

private def box21998_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram8_left.bind (run row21998Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21998_8_gram9_run0 : Option (Grid 12) := box21998_8_gram9_run0Rows.map Grid.ofRows
private theorem box21998_8_gram9_run0_eq : (box21998_8_gram8_left.bind (run row21998Orientation.signs 2 0x50212180)) = box21998_8_gram9_run0 := by decide +kernel

private theorem box21998_8_gram9_run : box21998_8_gram8_left.bind (run row21998Orientation.signs 2 0x50212180) = box21998_8_gram9_run0 :=
  box21998_8_gram9_run0_eq

def box21998_8_gram9 : Tree 12 := .close 2 0x50212180
private theorem box21998_8_gram9_checked : box21998_8_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram9_run (by decide +kernel)

private def box21998_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram8_right.bind (run row21998Orientation.signs 32 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182b732b132439140919781b0515321b8908690b49061909460913085103210b19873857185b0939083b253215371827082b132853185215321b890918021808130))).map Grid.toRows)
private def box21998_8_gram10_run0 : Option (Grid 12) := box21998_8_gram10_run0Rows.map Grid.ofRows
private theorem box21998_8_gram10_run0_eq : (box21998_8_gram8_right.bind (run row21998Orientation.signs 32 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182b732b132439140919781b0515321b8908690b49061909460913085103210b19873857185b0939083b253215371827082b132853185215321b890918021808130)) = box21998_8_gram10_run0 := by decide +kernel

private def box21998_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram10_run0.bind (run row21998Orientation.signs 32 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182))).map Grid.toRows)
private def box21998_8_gram10_run32 : Option (Grid 12) := box21998_8_gram10_run32Rows.map Grid.ofRows
private theorem box21998_8_gram10_run32_eq : (box21998_8_gram10_run0.bind (run row21998Orientation.signs 32 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182)) = box21998_8_gram10_run32 := by decide +kernel

private def box21998_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram10_run32.bind (run row21998Orientation.signs 9 0x80747064847240917681423142b07690b490))).map Grid.toRows)
private def box21998_8_gram10_run64 : Option (Grid 12) := box21998_8_gram10_run64Rows.map Grid.ofRows
private theorem box21998_8_gram10_run64_eq : (box21998_8_gram10_run32.bind (run row21998Orientation.signs 9 0x80747064847240917681423142b07690b490)) = box21998_8_gram10_run64 := by decide +kernel

private theorem box21998_8_gram10_run : box21998_8_gram8_right.bind (run row21998Orientation.signs 73 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182b732b132439140919781b0515321b8908690b49061909460913085103210b19873857185b0939083b253215371827082b132853185215321b890918021808130) = box21998_8_gram10_run64 :=
  run_from_eq row21998Orientation.signs 32 41 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182b732b132439140919781b0515321b8908690b49061909460913085103210b19873857185b0939083b253215371827082b132853185215321b890918021808130 box21998_8_gram10_run0_eq (run_from_eq row21998Orientation.signs 32 9 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182 box21998_8_gram10_run32_eq (box21998_8_gram10_run64_eq))

def box21998_8_gram10 : Tree 12 := .close 73 0x80747064847240917681423142b07690b490849074904390947094609740321074bab4a7b7a471947094b25321537182b73240919781b0515321b49074909460321074bab19873857185b253215373827182b732b132439140919781b0515321b8908690b49061909460913085103210b19873857185b0939083b253215371827082b132853185215321b890918021808130
private theorem box21998_8_gram10_checked : box21998_8_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram10_run (by decide +kernel)

def box21998_8_gram8 : Tree 12 := .split 21 0xb0513210b1989783b25321537382b132b89032102153b0513210b198b2532153b832b132321071522180 0 8 (139403343787288) box21998_8_gram9 box21998_8_gram10
private theorem box21998_8_gram8_checked : box21998_8_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram8_run box21998_8_gram8_left_eq box21998_8_gram8_right_eq box21998_8_gram9_checked box21998_8_gram10_checked

def box21998_8_gram4 : Tree 12 := .split 5 0x84969460b09390838130 2 8 (67009166706465) box21998_8_gram5 box21998_8_gram8
theorem box21998_8_gram4_checked : box21998_8_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram4_run box21998_8_gram4_left_eq box21998_8_gram4_right_eq box21998_8_gram5_checked box21998_8_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
