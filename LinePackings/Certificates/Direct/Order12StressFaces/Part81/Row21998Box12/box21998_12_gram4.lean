module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

/-! # Gram checks for row 21998 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram3_left.bind (run row21998Orientation.signs 2 0x84109083))).map Grid.toRows)
private def box21998_12_gram4_run0 : Option (Grid 12) := box21998_12_gram4_run0Rows.map Grid.ofRows
private theorem box21998_12_gram4_run0_eq : (box21998_12_gram3_left.bind (run row21998Orientation.signs 2 0x84109083)) = box21998_12_gram4_run0 := by decide +kernel

private theorem box21998_12_gram4_run : box21998_12_gram3_left.bind (run row21998Orientation.signs 2 0x84109083) = box21998_12_gram4_run0 :=
  box21998_12_gram4_run0_eq

private def box21998_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram4_run0 0 0 2 8 (71064207789455) false).map Grid.toRows)
private def box21998_12_gram4_left : Option (Grid 12) := box21998_12_gram4_leftRows.map Grid.ofRows
private theorem box21998_12_gram4_left_eq : splitChild? row21998Orientation.signs box21998_12_gram4_run0 0 0 2 8 (71064207789455) false = box21998_12_gram4_left := by decide +kernel

private def box21998_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram4_run0 0 0 2 8 (71064207789455) true).map Grid.toRows)
private def box21998_12_gram4_right : Option (Grid 12) := box21998_12_gram4_rightRows.map Grid.ofRows
private theorem box21998_12_gram4_right_eq : splitChild? row21998Orientation.signs box21998_12_gram4_run0 0 0 2 8 (71064207789455) true = box21998_12_gram4_right := by decide +kernel

private def box21998_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram4_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21998_12_gram5_run0 : Option (Grid 12) := box21998_12_gram5_run0Rows.map Grid.ofRows
private theorem box21998_12_gram5_run0_eq : (box21998_12_gram4_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_12_gram5_run0 := by decide +kernel

private theorem box21998_12_gram5_run : box21998_12_gram4_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_12_gram5_run0 :=
  box21998_12_gram5_run0_eq

private def box21998_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram5_run0 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box21998_12_gram5_left : Option (Grid 12) := box21998_12_gram5_leftRows.map Grid.ofRows
private theorem box21998_12_gram5_left_eq : splitChild? row21998Orientation.signs box21998_12_gram5_run0 0 0 0 8 (141863825270063) false = box21998_12_gram5_left := by decide +kernel

private def box21998_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram5_run0 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box21998_12_gram5_right : Option (Grid 12) := box21998_12_gram5_rightRows.map Grid.ofRows
private theorem box21998_12_gram5_right_eq : splitChild? row21998Orientation.signs box21998_12_gram5_run0 0 0 0 8 (141863825270063) true = box21998_12_gram5_right := by decide +kernel

private def box21998_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram5_left.bind (run row21998Orientation.signs 32 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b1982153b0515321b890b1203210b198b2532153b0515321b832b132869091303210b198b0989083b2532153b83232515321918021808130))).map Grid.toRows)
private def box21998_12_gram6_run0 : Option (Grid 12) := box21998_12_gram6_run0Rows.map Grid.ofRows
private theorem box21998_12_gram6_run0_eq : (box21998_12_gram5_left.bind (run row21998Orientation.signs 32 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b1982153b0515321b890b1203210b198b2532153b0515321b832b132869091303210b198b0989083b2532153b83232515321918021808130)) = box21998_12_gram6_run0 := by decide +kernel

private def box21998_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram6_run0.bind (run row21998Orientation.signs 32 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321))).map Grid.toRows)
private def box21998_12_gram6_run32 : Option (Grid 12) := box21998_12_gram6_run32Rows.map Grid.ofRows
private theorem box21998_12_gram6_run32_eq : (box21998_12_gram6_run0.bind (run row21998Orientation.signs 32 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321)) = box21998_12_gram6_run32 := by decide +kernel

private def box21998_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram6_run32.bind (run row21998Orientation.signs 3 0xb398b286b253))).map Grid.toRows)
private def box21998_12_gram6_run64 : Option (Grid 12) := box21998_12_gram6_run64Rows.map Grid.ofRows
private theorem box21998_12_gram6_run64_eq : (box21998_12_gram6_run32.bind (run row21998Orientation.signs 3 0xb398b286b253)) = box21998_12_gram6_run64 := by decide +kernel

private theorem box21998_12_gram6_run : box21998_12_gram5_left.bind (run row21998Orientation.signs 67 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b1982153b0515321b890b1203210b198b2532153b0515321b832b132869091303210b198b0989083b2532153b83232515321918021808130) = box21998_12_gram6_run64 :=
  run_from_eq row21998Orientation.signs 32 35 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b1982153b0515321b890b1203210b198b2532153b0515321b832b132869091303210b198b0989083b2532153b83232515321918021808130 box21998_12_gram6_run0_eq (run_from_eq row21998Orientation.signs 32 3 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321 box21998_12_gram6_run32_eq (box21998_12_gram6_run64_eq))

private def box21998_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram6_run64 0 0 2 8 (48826184636956) false).map Grid.toRows)
private def box21998_12_gram6_left : Option (Grid 12) := box21998_12_gram6_leftRows.map Grid.ofRows
private theorem box21998_12_gram6_left_eq : splitChild? row21998Orientation.signs box21998_12_gram6_run64 0 0 2 8 (48826184636956) false = box21998_12_gram6_left := by decide +kernel

private def box21998_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram6_run64 0 0 2 8 (48826184636956) true).map Grid.toRows)
private def box21998_12_gram6_right : Option (Grid 12) := box21998_12_gram6_rightRows.map Grid.ofRows
private theorem box21998_12_gram6_right_eq : splitChild? row21998Orientation.signs box21998_12_gram6_run64 0 0 2 8 (48826184636956) true = box21998_12_gram6_right := by decide +kernel

private def box21998_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram6_left.bind (run row21998Orientation.signs 14 0xb093b382b05232b9b39882b6b28692869283b25386b2b682b382b890))).map Grid.toRows)
private def box21998_12_gram7_run0 : Option (Grid 12) := box21998_12_gram7_run0Rows.map Grid.ofRows
private theorem box21998_12_gram7_run0_eq : (box21998_12_gram6_left.bind (run row21998Orientation.signs 14 0xb093b382b05232b9b39882b6b28692869283b25386b2b682b382b890)) = box21998_12_gram7_run0 := by decide +kernel

private theorem box21998_12_gram7_run : box21998_12_gram6_left.bind (run row21998Orientation.signs 14 0xb093b382b05232b9b39882b6b28692869283b25386b2b682b382b890) = box21998_12_gram7_run0 :=
  box21998_12_gram7_run0_eq

def box21998_12_gram7 : Tree 12 := .close 14 0xb093b382b05232b9b39882b6b28692869283b25386b2b682b382b890
private theorem box21998_12_gram7_checked : box21998_12_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram7_run (by decide +kernel)

private def box21998_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram6_right.bind (run row21998Orientation.signs 10 0x51b0b190b051b150b120b2532153532150212180))).map Grid.toRows)
private def box21998_12_gram8_run0 : Option (Grid 12) := box21998_12_gram8_run0Rows.map Grid.ofRows
private theorem box21998_12_gram8_run0_eq : (box21998_12_gram6_right.bind (run row21998Orientation.signs 10 0x51b0b190b051b150b120b2532153532150212180)) = box21998_12_gram8_run0 := by decide +kernel

private theorem box21998_12_gram8_run : box21998_12_gram6_right.bind (run row21998Orientation.signs 10 0x51b0b190b051b150b120b2532153532150212180) = box21998_12_gram8_run0 :=
  box21998_12_gram8_run0_eq

def box21998_12_gram8 : Tree 12 := .close 10 0x51b0b190b051b150b120b2532153532150212180
private theorem box21998_12_gram8_checked : box21998_12_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram8_run (by decide +kernel)

def box21998_12_gram6 : Tree 12 := .split 67 0xb398b286b253b051b890b690b120b398b198b051b890b120b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b198b2532153b0515321b890b1203210b398b1982153b0515321b890b1203210b198b2532153b0515321b832b132869091303210b198b0989083b2532153b83232515321918021808130 2 8 (48826184636956) box21998_12_gram7 box21998_12_gram8
private theorem box21998_12_gram6_checked : box21998_12_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram6_run box21998_12_gram6_left_eq box21998_12_gram6_right_eq box21998_12_gram7_checked box21998_12_gram8_checked

private def box21998_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram5_right.bind (run row21998Orientation.signs 14 0x73989781719097809130b09397839083b25373827082328091808130))).map Grid.toRows)
private def box21998_12_gram9_run0 : Option (Grid 12) := box21998_12_gram9_run0Rows.map Grid.ofRows
private theorem box21998_12_gram9_run0_eq : (box21998_12_gram5_right.bind (run row21998Orientation.signs 14 0x73989781719097809130b09397839083b25373827082328091808130)) = box21998_12_gram9_run0 := by decide +kernel

private theorem box21998_12_gram9_run : box21998_12_gram5_right.bind (run row21998Orientation.signs 14 0x73989781719097809130b09397839083b25373827082328091808130) = box21998_12_gram9_run0 :=
  box21998_12_gram9_run0_eq

private def box21998_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram9_run0 0 0 2 8 (48826184636956) false).map Grid.toRows)
private def box21998_12_gram9_left : Option (Grid 12) := box21998_12_gram9_leftRows.map Grid.ofRows
private theorem box21998_12_gram9_left_eq : splitChild? row21998Orientation.signs box21998_12_gram9_run0 0 0 2 8 (48826184636956) false = box21998_12_gram9_left := by decide +kernel

private def box21998_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram9_run0 0 0 2 8 (48826184636956) true).map Grid.toRows)
private def box21998_12_gram9_right : Option (Grid 12) := box21998_12_gram9_rightRows.map Grid.ofRows
private theorem box21998_12_gram9_right_eq : splitChild? row21998Orientation.signs box21998_12_gram9_run0 0 0 2 8 (48826184636956) true = box21998_12_gram9_right := by decide +kernel

private def box21998_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram9_left.bind (run row21998Orientation.signs 32 0xb064b09360b2b682b3824091b4a0869094603287a087b286b065b68265826072b83285324091b69086907690b290946085b97398a8979287328797839573607240919571b0517690719094607398b1989783b25376827382b1827082b832409132809460))).map Grid.toRows)
private def box21998_12_gram10_run0 : Option (Grid 12) := box21998_12_gram10_run0Rows.map Grid.ofRows
private theorem box21998_12_gram10_run0_eq : (box21998_12_gram9_left.bind (run row21998Orientation.signs 32 0xb064b09360b2b682b3824091b4a0869094603287a087b286b065b68265826072b83285324091b69086907690b290946085b97398a8979287328797839573607240919571b0517690719094607398b1989783b25376827382b1827082b832409132809460)) = box21998_12_gram10_run0 := by decide +kernel

private def box21998_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram10_run0.bind (run row21998Orientation.signs 18 0xb064b09360b2b682b3824091b4a0869094603287a087b286b065b68265826072b8328532))).map Grid.toRows)
private def box21998_12_gram10_run32 : Option (Grid 12) := box21998_12_gram10_run32Rows.map Grid.ofRows
private theorem box21998_12_gram10_run32_eq : (box21998_12_gram10_run0.bind (run row21998Orientation.signs 18 0xb064b09360b2b682b3824091b4a0869094603287a087b286b065b68265826072b8328532)) = box21998_12_gram10_run32 := by decide +kernel

private theorem box21998_12_gram10_run : box21998_12_gram9_left.bind (run row21998Orientation.signs 50 0xb064b09360b2b682b3824091b4a0869094603287a087b286b065b68265826072b83285324091b69086907690b290946085b97398a8979287328797839573607240919571b0517690719094607398b1989783b25376827382b1827082b832409132809460) = box21998_12_gram10_run32 :=
  run_from_eq row21998Orientation.signs 32 18 0xb064b09360b2b682b3824091b4a0869094603287a087b286b065b68265826072b83285324091b69086907690b290946085b97398a8979287328797839573607240919571b0517690719094607398b1989783b25376827382b1827082b832409132809460 box21998_12_gram10_run0_eq (box21998_12_gram10_run32_eq)

def box21998_12_gram10 : Tree 12 := .close 50 0xb064b09360b2b682b3824091b4a0869094603287a087b286b065b68265826072b83285324091b69086907690b290946085b97398a8979287328797839573607240919571b0517690719094607398b1989783b25376827382b1827082b832409132809460
private theorem box21998_12_gram10_checked : box21998_12_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram10_run (by decide +kernel)

private def box21998_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram9_right.bind (run row21998Orientation.signs 4 0x6082409186909460))).map Grid.toRows)
private def box21998_12_gram11_run0 : Option (Grid 12) := box21998_12_gram11_run0Rows.map Grid.ofRows
private theorem box21998_12_gram11_run0_eq : (box21998_12_gram9_right.bind (run row21998Orientation.signs 4 0x6082409186909460)) = box21998_12_gram11_run0 := by decide +kernel

private theorem box21998_12_gram11_run : box21998_12_gram9_right.bind (run row21998Orientation.signs 4 0x6082409186909460) = box21998_12_gram11_run0 :=
  box21998_12_gram11_run0_eq

private def box21998_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram11_run0 0 0 0 8 (152984946046492) false).map Grid.toRows)
private def box21998_12_gram11_left : Option (Grid 12) := box21998_12_gram11_leftRows.map Grid.ofRows
private theorem box21998_12_gram11_left_eq : splitChild? row21998Orientation.signs box21998_12_gram11_run0 0 0 0 8 (152984946046492) false = box21998_12_gram11_left := by decide +kernel

private def box21998_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram11_run0 0 0 0 8 (152984946046492) true).map Grid.toRows)
private def box21998_12_gram11_right : Option (Grid 12) := box21998_12_gram11_rightRows.map Grid.ofRows
private theorem box21998_12_gram11_right_eq : splitChild? row21998Orientation.signs box21998_12_gram11_run0 0 0 0 8 (152984946046492) true = box21998_12_gram11_right := by decide +kernel

private def box21998_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram11_left.bind (run row21998Orientation.signs 27 0x74bab732b490749094607398b253608240919781b05153218690719094609130b198b09391839083718270826082b832328021808130))).map Grid.toRows)
private def box21998_12_gram12_run0 : Option (Grid 12) := box21998_12_gram12_run0Rows.map Grid.ofRows
private theorem box21998_12_gram12_run0_eq : (box21998_12_gram11_left.bind (run row21998Orientation.signs 27 0x74bab732b490749094607398b253608240919781b05153218690719094609130b198b09391839083718270826082b832328021808130)) = box21998_12_gram12_run0 := by decide +kernel

private theorem box21998_12_gram12_run : box21998_12_gram11_left.bind (run row21998Orientation.signs 27 0x74bab732b490749094607398b253608240919781b05153218690719094609130b198b09391839083718270826082b832328021808130) = box21998_12_gram12_run0 :=
  box21998_12_gram12_run0_eq

def box21998_12_gram12 : Tree 12 := .close 27 0x74bab732b490749094607398b253608240919781b05153218690719094609130b198b09391839083718270826082b832328021808130
private theorem box21998_12_gram12_checked : box21998_12_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram12_run (by decide +kernel)

private def box21998_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram11_right.bind (run row21998Orientation.signs 32 0x421042baa28742872187408771947094a8748472409142b0b4a0b490849074909460a84074baa0876082b73240919781b0518690b4908490719094607398b198a897a09742966082b83240919781b0518690b290719094609130b198b093928391839083b2537382718270826082b832409186903280218094608130))).map Grid.toRows)
private def box21998_12_gram13_run0 : Option (Grid 12) := box21998_12_gram13_run0Rows.map Grid.ofRows
private theorem box21998_12_gram13_run0_eq : (box21998_12_gram11_right.bind (run row21998Orientation.signs 32 0x421042baa28742872187408771947094a8748472409142b0b4a0b490849074909460a84074baa0876082b73240919781b0518690b4908490719094607398b198a897a09742966082b83240919781b0518690b290719094609130b198b093928391839083b2537382718270826082b832409186903280218094608130)) = box21998_12_gram13_run0 := by decide +kernel

private def box21998_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram13_run0.bind (run row21998Orientation.signs 30 0x421042baa28742872187408771947094a8748472409142b0b4a0b490849074909460a84074baa0876082b73240919781b0518690b490849071909460))).map Grid.toRows)
private def box21998_12_gram13_run32 : Option (Grid 12) := box21998_12_gram13_run32Rows.map Grid.ofRows
private theorem box21998_12_gram13_run32_eq : (box21998_12_gram13_run0.bind (run row21998Orientation.signs 30 0x421042baa28742872187408771947094a8748472409142b0b4a0b490849074909460a84074baa0876082b73240919781b0518690b490849071909460)) = box21998_12_gram13_run32 := by decide +kernel

private theorem box21998_12_gram13_run : box21998_12_gram11_right.bind (run row21998Orientation.signs 62 0x421042baa28742872187408771947094a8748472409142b0b4a0b490849074909460a84074baa0876082b73240919781b0518690b4908490719094607398b198a897a09742966082b83240919781b0518690b290719094609130b198b093928391839083b2537382718270826082b832409186903280218094608130) = box21998_12_gram13_run32 :=
  run_from_eq row21998Orientation.signs 32 30 0x421042baa28742872187408771947094a8748472409142b0b4a0b490849074909460a84074baa0876082b73240919781b0518690b4908490719094607398b198a897a09742966082b83240919781b0518690b290719094609130b198b093928391839083b2537382718270826082b832409186903280218094608130 box21998_12_gram13_run0_eq (box21998_12_gram13_run32_eq)

def box21998_12_gram13 : Tree 12 := .close 62 0x421042baa28742872187408771947094a8748472409142b0b4a0b490849074909460a84074baa0876082b73240919781b0518690b4908490719094607398b198a897a09742966082b83240919781b0518690b290719094609130b198b093928391839083b2537382718270826082b832409186903280218094608130
private theorem box21998_12_gram13_checked : box21998_12_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram13_run (by decide +kernel)

def box21998_12_gram11 : Tree 12 := .split 4 0x6082409186909460 0 8 (152984946046492) box21998_12_gram12 box21998_12_gram13
private theorem box21998_12_gram11_checked : box21998_12_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram11_run box21998_12_gram11_left_eq box21998_12_gram11_right_eq box21998_12_gram12_checked box21998_12_gram13_checked

def box21998_12_gram9 : Tree 12 := .split 14 0x73989781719097809130b09397839083b25373827082328091808130 2 8 (48826184636956) box21998_12_gram10 box21998_12_gram11
private theorem box21998_12_gram9_checked : box21998_12_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram9_run box21998_12_gram9_left_eq box21998_12_gram9_right_eq box21998_12_gram10_checked box21998_12_gram11_checked

def box21998_12_gram5 : Tree 12 := .split 1 0x7120 0 8 (141863825270063) box21998_12_gram6 box21998_12_gram9
private theorem box21998_12_gram5_checked : box21998_12_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram5_run box21998_12_gram5_left_eq box21998_12_gram5_right_eq box21998_12_gram6_checked box21998_12_gram9_checked

private def box21998_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram4_right.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_12_gram14_run0 : Option (Grid 12) := box21998_12_gram14_run0Rows.map Grid.ofRows
private theorem box21998_12_gram14_run0_eq : (box21998_12_gram4_right.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_12_gram14_run0 := by decide +kernel

private theorem box21998_12_gram14_run : box21998_12_gram4_right.bind (run row21998Orientation.signs 2 0x97837382) = box21998_12_gram14_run0 :=
  box21998_12_gram14_run0_eq

private def box21998_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram14_run0 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box21998_12_gram14_left : Option (Grid 12) := box21998_12_gram14_leftRows.map Grid.ofRows
private theorem box21998_12_gram14_left_eq : splitChild? row21998Orientation.signs box21998_12_gram14_run0 0 0 0 8 (141863825270063) false = box21998_12_gram14_left := by decide +kernel

private def box21998_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram14_run0 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box21998_12_gram14_right : Option (Grid 12) := box21998_12_gram14_rightRows.map Grid.ofRows
private theorem box21998_12_gram14_right_eq : splitChild? row21998Orientation.signs box21998_12_gram14_run0 0 0 0 8 (141863825270063) true = box21998_12_gram14_right := by decide +kernel

private def box21998_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram14_left.bind (run row21998Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21998_12_gram15_run0 : Option (Grid 12) := box21998_12_gram15_run0Rows.map Grid.ofRows
private theorem box21998_12_gram15_run0_eq : (box21998_12_gram14_left.bind (run row21998Orientation.signs 2 0x50212180)) = box21998_12_gram15_run0 := by decide +kernel

private theorem box21998_12_gram15_run : box21998_12_gram14_left.bind (run row21998Orientation.signs 2 0x50212180) = box21998_12_gram15_run0 :=
  box21998_12_gram15_run0_eq

def box21998_12_gram15 : Tree 12 := .close 2 0x50212180
private theorem box21998_12_gram15_checked : box21998_12_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram15_run (by decide +kernel)

private def box21998_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram14_right.bind (run row21998Orientation.signs 7 0x2153913032109083918021808130))).map Grid.toRows)
private def box21998_12_gram16_run0 : Option (Grid 12) := box21998_12_gram16_run0Rows.map Grid.ofRows
private theorem box21998_12_gram16_run0_eq : (box21998_12_gram14_right.bind (run row21998Orientation.signs 7 0x2153913032109083918021808130)) = box21998_12_gram16_run0 := by decide +kernel

private theorem box21998_12_gram16_run : box21998_12_gram14_right.bind (run row21998Orientation.signs 7 0x2153913032109083918021808130) = box21998_12_gram16_run0 :=
  box21998_12_gram16_run0_eq

private def box21998_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram16_run0 0 0 2 8 (93302230941954) false).map Grid.toRows)
private def box21998_12_gram16_left : Option (Grid 12) := box21998_12_gram16_leftRows.map Grid.ofRows
private theorem box21998_12_gram16_left_eq : splitChild? row21998Orientation.signs box21998_12_gram16_run0 0 0 2 8 (93302230941954) false = box21998_12_gram16_left := by decide +kernel

private def box21998_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram16_run0 0 0 2 8 (93302230941954) true).map Grid.toRows)
private def box21998_12_gram16_right : Option (Grid 12) := box21998_12_gram16_rightRows.map Grid.ofRows
private theorem box21998_12_gram16_right_eq : splitChild? row21998Orientation.signs box21998_12_gram16_run0 0 0 2 8 (93302230941954) true = box21998_12_gram16_right := by decide +kernel

private def box21998_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram16_left.bind (run row21998Orientation.signs 4 0x4091946040919460))).map Grid.toRows)
private def box21998_12_gram17_run0 : Option (Grid 12) := box21998_12_gram17_run0Rows.map Grid.ofRows
private theorem box21998_12_gram17_run0_eq : (box21998_12_gram16_left.bind (run row21998Orientation.signs 4 0x4091946040919460)) = box21998_12_gram17_run0 := by decide +kernel

private theorem box21998_12_gram17_run : box21998_12_gram16_left.bind (run row21998Orientation.signs 4 0x4091946040919460) = box21998_12_gram17_run0 :=
  box21998_12_gram17_run0_eq

private def box21998_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram17_run0 0 0 0 8 (152984946046492) false).map Grid.toRows)
private def box21998_12_gram17_left : Option (Grid 12) := box21998_12_gram17_leftRows.map Grid.ofRows
private theorem box21998_12_gram17_left_eq : splitChild? row21998Orientation.signs box21998_12_gram17_run0 0 0 0 8 (152984946046492) false = box21998_12_gram17_left := by decide +kernel

private def box21998_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram17_run0 0 0 0 8 (152984946046492) true).map Grid.toRows)
private def box21998_12_gram17_right : Option (Grid 12) := box21998_12_gram17_rightRows.map Grid.ofRows
private theorem box21998_12_gram17_right_eq : splitChild? row21998Orientation.signs box21998_12_gram17_run0 0 0 0 8 (152984946046492) true = box21998_12_gram17_right := by decide +kernel

private def box21998_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram17_left.bind (run row21998Orientation.signs 4 0x8230325121808130))).map Grid.toRows)
private def box21998_12_gram18_run0 : Option (Grid 12) := box21998_12_gram18_run0Rows.map Grid.ofRows
private theorem box21998_12_gram18_run0_eq : (box21998_12_gram17_left.bind (run row21998Orientation.signs 4 0x8230325121808130)) = box21998_12_gram18_run0 := by decide +kernel

private theorem box21998_12_gram18_run : box21998_12_gram17_left.bind (run row21998Orientation.signs 4 0x8230325121808130) = box21998_12_gram18_run0 :=
  box21998_12_gram18_run0_eq

def box21998_12_gram18 : Tree 12 := .close 4 0x8230325121808130
private theorem box21998_12_gram18_checked : box21998_12_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram18_run (by decide +kernel)

private def box21998_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram17_right.bind (run row21998Orientation.signs 32 0x74bab732b490749094607382608240919781b05186907190978094609130b19873857185b0939083b25370826082b832b1323251852153218690218081308520))).map Grid.toRows)
private def box21998_12_gram19_run0 : Option (Grid 12) := box21998_12_gram19_run0Rows.map Grid.ofRows
private theorem box21998_12_gram19_run0_eq : (box21998_12_gram17_right.bind (run row21998Orientation.signs 32 0x74bab732b490749094607382608240919781b05186907190978094609130b19873857185b0939083b25370826082b832b1323251852153218690218081308520)) = box21998_12_gram19_run0 := by decide +kernel

private theorem box21998_12_gram19_run : box21998_12_gram17_right.bind (run row21998Orientation.signs 32 0x74bab732b490749094607382608240919781b05186907190978094609130b19873857185b0939083b25370826082b832b1323251852153218690218081308520) = box21998_12_gram19_run0 :=
  box21998_12_gram19_run0_eq

def box21998_12_gram19 : Tree 12 := .close 32 0x74bab732b490749094607382608240919781b05186907190978094609130b19873857185b0939083b25370826082b832b1323251852153218690218081308520
private theorem box21998_12_gram19_checked : box21998_12_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram19_run (by decide +kernel)

def box21998_12_gram17 : Tree 12 := .split 4 0x4091946040919460 0 8 (152984946046492) box21998_12_gram18 box21998_12_gram19
private theorem box21998_12_gram17_checked : box21998_12_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram17_run box21998_12_gram17_left_eq box21998_12_gram17_right_eq box21998_12_gram18_checked box21998_12_gram19_checked

private def box21998_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram16_right.bind (run row21998Orientation.signs 15 0x218521838152853281328251325185312180812021538132325153212180))).map Grid.toRows)
private def box21998_12_gram20_run0 : Option (Grid 12) := box21998_12_gram20_run0Rows.map Grid.ofRows
private theorem box21998_12_gram20_run0_eq : (box21998_12_gram16_right.bind (run row21998Orientation.signs 15 0x218521838152853281328251325185312180812021538132325153212180)) = box21998_12_gram20_run0 := by decide +kernel

private theorem box21998_12_gram20_run : box21998_12_gram16_right.bind (run row21998Orientation.signs 15 0x218521838152853281328251325185312180812021538132325153212180) = box21998_12_gram20_run0 :=
  box21998_12_gram20_run0_eq

def box21998_12_gram20 : Tree 12 := .close 15 0x218521838152853281328251325185312180812021538132325153212180
private theorem box21998_12_gram20_checked : box21998_12_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram20_run (by decide +kernel)

def box21998_12_gram16 : Tree 12 := .split 7 0x2153913032109083918021808130 2 8 (93302230941954) box21998_12_gram17 box21998_12_gram20
private theorem box21998_12_gram16_checked : box21998_12_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram16_run box21998_12_gram16_left_eq box21998_12_gram16_right_eq box21998_12_gram17_checked box21998_12_gram20_checked

def box21998_12_gram14 : Tree 12 := .split 2 0x97837382 0 8 (141863825270063) box21998_12_gram15 box21998_12_gram16
private theorem box21998_12_gram14_checked : box21998_12_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram14_run box21998_12_gram14_left_eq box21998_12_gram14_right_eq box21998_12_gram15_checked box21998_12_gram16_checked

def box21998_12_gram4 : Tree 12 := .split 2 0x84109083 2 8 (71064207789455) box21998_12_gram5 box21998_12_gram14
theorem box21998_12_gram4_checked : box21998_12_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram4_run box21998_12_gram4_left_eq box21998_12_gram4_right_eq box21998_12_gram5_checked box21998_12_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
