module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.Bounds

/-! # Gram checks for row 21998 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram3_left.bind (run row21998Orientation.signs 1 0x9083))).map Grid.toRows)
private def box21998_13_gram4_run0 : Option (Grid 12) := box21998_13_gram4_run0Rows.map Grid.ofRows
private theorem box21998_13_gram4_run0_eq : (box21998_13_gram3_left.bind (run row21998Orientation.signs 1 0x9083)) = box21998_13_gram4_run0 := by decide +kernel

private theorem box21998_13_gram4_run : box21998_13_gram3_left.bind (run row21998Orientation.signs 1 0x9083) = box21998_13_gram4_run0 :=
  box21998_13_gram4_run0_eq

private def box21998_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram4_run0 0 0 2 8 (71714814199507) false).map Grid.toRows)
private def box21998_13_gram4_left : Option (Grid 12) := box21998_13_gram4_leftRows.map Grid.ofRows
private theorem box21998_13_gram4_left_eq : splitChild? row21998Orientation.signs box21998_13_gram4_run0 0 0 2 8 (71714814199507) false = box21998_13_gram4_left := by decide +kernel

private def box21998_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram4_run0 0 0 2 8 (71714814199507) true).map Grid.toRows)
private def box21998_13_gram4_right : Option (Grid 12) := box21998_13_gram4_rightRows.map Grid.ofRows
private theorem box21998_13_gram4_right_eq : splitChild? row21998Orientation.signs box21998_13_gram4_run0 0 0 2 8 (71714814199507) true = box21998_13_gram4_right := by decide +kernel

private def box21998_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram4_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21998_13_gram5_run0 : Option (Grid 12) := box21998_13_gram5_run0Rows.map Grid.ofRows
private theorem box21998_13_gram5_run0_eq : (box21998_13_gram4_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_13_gram5_run0 := by decide +kernel

private theorem box21998_13_gram5_run : box21998_13_gram4_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_13_gram5_run0 :=
  box21998_13_gram5_run0_eq

private def box21998_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram5_run0 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box21998_13_gram5_left : Option (Grid 12) := box21998_13_gram5_leftRows.map Grid.ofRows
private theorem box21998_13_gram5_left_eq : splitChild? row21998Orientation.signs box21998_13_gram5_run0 0 0 0 8 (142481401950508) false = box21998_13_gram5_left := by decide +kernel

private def box21998_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram5_run0 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box21998_13_gram5_right : Option (Grid 12) := box21998_13_gram5_rightRows.map Grid.ofRows
private theorem box21998_13_gram5_right_eq : splitChild? row21998Orientation.signs box21998_13_gram5_run0 0 0 0 8 (142481401950508) true = box21998_13_gram5_right := by decide +kernel

private def box21998_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram5_left.bind (run row21998Orientation.signs 31 0xb051b120b198b25321537382b0515321b8903210b1982153b832b132b05153218690913085103210b198b0989083b2532153b832b1323251532121808130))).map Grid.toRows)
private def box21998_13_gram6_run0 : Option (Grid 12) := box21998_13_gram6_run0Rows.map Grid.ofRows
private theorem box21998_13_gram6_run0_eq : (box21998_13_gram5_left.bind (run row21998Orientation.signs 31 0xb051b120b198b25321537382b0515321b8903210b1982153b832b132b05153218690913085103210b198b0989083b2532153b832b1323251532121808130)) = box21998_13_gram6_run0 := by decide +kernel

private theorem box21998_13_gram6_run : box21998_13_gram5_left.bind (run row21998Orientation.signs 31 0xb051b120b198b25321537382b0515321b8903210b1982153b832b132b05153218690913085103210b198b0989083b2532153b832b1323251532121808130) = box21998_13_gram6_run0 :=
  box21998_13_gram6_run0_eq

private def box21998_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram6_run0 0 0 2 8 (49698553150917) false).map Grid.toRows)
private def box21998_13_gram6_left : Option (Grid 12) := box21998_13_gram6_leftRows.map Grid.ofRows
private theorem box21998_13_gram6_left_eq : splitChild? row21998Orientation.signs box21998_13_gram6_run0 0 0 2 8 (49698553150917) false = box21998_13_gram6_left := by decide +kernel

private def box21998_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram6_run0 0 0 2 8 (49698553150917) true).map Grid.toRows)
private def box21998_13_gram6_right : Option (Grid 12) := box21998_13_gram6_rightRows.map Grid.ofRows
private theorem box21998_13_gram6_right_eq : splitChild? row21998Orientation.signs box21998_13_gram6_run0 0 0 2 8 (49698553150917) true = box21998_13_gram6_right := by decide +kernel

private def box21998_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram6_left.bind (run row21998Orientation.signs 7 0x20b550b2b052b286b682b890b690))).map Grid.toRows)
private def box21998_13_gram7_run0 : Option (Grid 12) := box21998_13_gram7_run0Rows.map Grid.ofRows
private theorem box21998_13_gram7_run0_eq : (box21998_13_gram6_left.bind (run row21998Orientation.signs 7 0x20b550b2b052b286b682b890b690)) = box21998_13_gram7_run0 := by decide +kernel

private theorem box21998_13_gram7_run : box21998_13_gram6_left.bind (run row21998Orientation.signs 7 0x20b550b2b052b286b682b890b690) = box21998_13_gram7_run0 :=
  box21998_13_gram7_run0_eq

def box21998_13_gram7 : Tree 12 := .close 7 0x20b550b2b052b286b682b890b690
private theorem box21998_13_gram7_checked : box21998_13_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box21998_13_gram7_run (by decide +kernel)

private def box21998_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram6_right.bind (run row21998Orientation.signs 32 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b39270826082753240919781b051852153215021b69086909460b1209120812071208210b19891b57385718595839283b2532153708260827532325185215321b8902180))).map Grid.toRows)
private def box21998_13_gram8_run0 : Option (Grid 12) := box21998_13_gram8_run0Rows.map Grid.ofRows
private theorem box21998_13_gram8_run0_eq : (box21998_13_gram6_right.bind (run row21998Orientation.signs 32 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b39270826082753240919781b051852153215021b69086909460b1209120812071208210b19891b57385718595839283b2532153708260827532325185215321b8902180)) = box21998_13_gram8_run0 := by decide +kernel

private def box21998_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram8_run0.bind (run row21998Orientation.signs 32 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b3927082))).map Grid.toRows)
private def box21998_13_gram8_run32 : Option (Grid 12) := box21998_13_gram8_run32Rows.map Grid.ofRows
private theorem box21998_13_gram8_run32_eq : (box21998_13_gram8_run0.bind (run row21998Orientation.signs 32 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b3927082)) = box21998_13_gram8_run32 := by decide +kernel

private def box21998_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram8_run32.bind (run row21998Orientation.signs 15 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082))).map Grid.toRows)
private def box21998_13_gram8_run64 : Option (Grid 12) := box21998_13_gram8_run64Rows.map Grid.ofRows
private theorem box21998_13_gram8_run64_eq : (box21998_13_gram8_run32.bind (run row21998Orientation.signs 15 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082)) = box21998_13_gram8_run64 := by decide +kernel

private theorem box21998_13_gram8_run : box21998_13_gram6_right.bind (run row21998Orientation.signs 79 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b39270826082753240919781b051852153215021b69086909460b1209120812071208210b19891b57385718595839283b2532153708260827532325185215321b8902180) = box21998_13_gram8_run64 :=
  run_from_eq row21998Orientation.signs 32 47 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b39270826082753240919781b051852153215021b69086909460b1209120812071208210b19891b57385718595839283b2532153708260827532325185215321b8902180 box21998_13_gram8_run0_eq (run_from_eq row21998Orientation.signs 32 15 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b3927082 box21998_13_gram8_run32_eq (box21998_13_gram8_run64_eq))

def box21998_13_gram8 : Tree 12 := .close 79 0x974194b091b0b4a0b4609460b150712074baa0977185215360b2b6827082b7327532b29140919781b05153215021a9b091b08690b490b3909460b150a94081207120851082107398b198a097a08773857185a8759283b2532153b39270826082753240919781b051852153215021b69086909460b1209120812071208210b19891b57385718595839283b2532153708260827532325185215321b8902180
private theorem box21998_13_gram8_checked : box21998_13_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box21998_13_gram8_run (by decide +kernel)

def box21998_13_gram6 : Tree 12 := .split 31 0xb051b120b198b25321537382b0515321b8903210b1982153b832b132b05153218690913085103210b198b0989083b2532153b832b1323251532121808130 2 8 (49698553150917) box21998_13_gram7 box21998_13_gram8
private theorem box21998_13_gram6_checked : box21998_13_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram6_run box21998_13_gram6_left_eq box21998_13_gram6_right_eq box21998_13_gram7_checked box21998_13_gram8_checked

private def box21998_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram5_right.bind (run row21998Orientation.signs 21 0x40919460739840919781719094604091978186907190978094609130b093978390837382708291808130))).map Grid.toRows)
private def box21998_13_gram9_run0 : Option (Grid 12) := box21998_13_gram9_run0Rows.map Grid.ofRows
private theorem box21998_13_gram9_run0_eq : (box21998_13_gram5_right.bind (run row21998Orientation.signs 21 0x40919460739840919781719094604091978186907190978094609130b093978390837382708291808130)) = box21998_13_gram9_run0 := by decide +kernel

private theorem box21998_13_gram9_run : box21998_13_gram5_right.bind (run row21998Orientation.signs 21 0x40919460739840919781719094604091978186907190978094609130b093978390837382708291808130) = box21998_13_gram9_run0 :=
  box21998_13_gram9_run0_eq

private def box21998_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram9_run0 0 0 2 8 (49698553150917) false).map Grid.toRows)
private def box21998_13_gram9_left : Option (Grid 12) := box21998_13_gram9_leftRows.map Grid.ofRows
private theorem box21998_13_gram9_left_eq : splitChild? row21998Orientation.signs box21998_13_gram9_run0 0 0 2 8 (49698553150917) false = box21998_13_gram9_left := by decide +kernel

private def box21998_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram9_run0 0 0 2 8 (49698553150917) true).map Grid.toRows)
private def box21998_13_gram9_right : Option (Grid 12) := box21998_13_gram9_rightRows.map Grid.ofRows
private theorem box21998_13_gram9_right_eq : splitChild? row21998Orientation.signs box21998_13_gram9_run0 0 0 2 8 (49698553150917) true = box21998_13_gram9_right := by decide +kernel

private def box21998_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram9_left.bind (run row21998Orientation.signs 32 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371b6908690769074907190946085b97398a897328797839573607240919571b0517690719094607398b1989783b25376827382b18270826082b832409132809460))).map Grid.toRows)
private def box21998_13_gram10_run0 : Option (Grid 12) := box21998_13_gram10_run0Rows.map Grid.ofRows
private theorem box21998_13_gram10_run0_eq : (box21998_13_gram9_left.bind (run row21998Orientation.signs 32 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371b6908690769074907190946085b97398a897328797839573607240919571b0517690719094607398b1989783b25376827382b18270826082b832409132809460)) = box21998_13_gram10_run0 := by decide +kernel

private def box21998_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram10_run0.bind (run row21998Orientation.signs 32 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371))).map Grid.toRows)
private def box21998_13_gram10_run32 : Option (Grid 12) := box21998_13_gram10_run32Rows.map Grid.ofRows
private theorem box21998_13_gram10_run32_eq : (box21998_13_gram10_run0.bind (run row21998Orientation.signs 32 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371)) = box21998_13_gram10_run32 := by decide +kernel

private def box21998_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram10_run32.bind (run row21998Orientation.signs 32 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491))).map Grid.toRows)
private def box21998_13_gram10_run64 : Option (Grid 12) := box21998_13_gram10_run64Rows.map Grid.ofRows
private theorem box21998_13_gram10_run64_eq : (box21998_13_gram10_run32.bind (run row21998Orientation.signs 32 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491)) = box21998_13_gram10_run64 := by decide +kernel

private def box21998_13_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram10_run64.bind (run row21998Orientation.signs 11 0x9064409360b2b6824372b0524091947142b0b6a0b4a0))).map Grid.toRows)
private def box21998_13_gram10_run96 : Option (Grid 12) := box21998_13_gram10_run96Rows.map Grid.ofRows
private theorem box21998_13_gram10_run96_eq : (box21998_13_gram10_run64.bind (run row21998Orientation.signs 11 0x9064409360b2b6824372b0524091947142b0b6a0b4a0)) = box21998_13_gram10_run96 := by decide +kernel

private theorem box21998_13_gram10_run : box21998_13_gram9_left.bind (run row21998Orientation.signs 107 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371b6908690769074907190946085b97398a897328797839573607240919571b0517690719094607398b1989783b25376827382b18270826082b832409132809460) = box21998_13_gram10_run96 :=
  run_from_eq row21998Orientation.signs 32 75 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371b6908690769074907190946085b97398a897328797839573607240919571b0517690719094607398b1989783b25376827382b18270826082b832409132809460 box21998_13_gram10_run0_eq (run_from_eq row21998Orientation.signs 32 43 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371 box21998_13_gram10_run32_eq (run_from_eq row21998Orientation.signs 32 11 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491 box21998_13_gram10_run64_eq (box21998_13_gram10_run96_eq)))

def box21998_13_gram10 : Tree 12 := .close 107 0x9064409360b2b6824372b0524091947142b0b6a0b4a0869074907190b4609460a64074ba73983287a087a0b64296b065b293b0939783928382739173b25365b260b2b392b6826582b482b38273825382b052b7328491409142b0b4a08690b4909460a64085b9739884a7a897b3973287a0874296b065b793b293978392839573b2536582738250826072b73285327532409195715371b6908690769074907190946085b97398a897328797839573607240919571b0517690719094607398b1989783b25376827382b18270826082b832409132809460
private theorem box21998_13_gram10_checked : box21998_13_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box21998_13_gram10_run (by decide +kernel)

private def box21998_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram9_right.bind (run row21998Orientation.signs 10 0x4091b05171909460b198b25370826082b8323280))).map Grid.toRows)
private def box21998_13_gram11_run0 : Option (Grid 12) := box21998_13_gram11_run0Rows.map Grid.ofRows
private theorem box21998_13_gram11_run0_eq : (box21998_13_gram9_right.bind (run row21998Orientation.signs 10 0x4091b05171909460b198b25370826082b8323280)) = box21998_13_gram11_run0 := by decide +kernel

private theorem box21998_13_gram11_run : box21998_13_gram9_right.bind (run row21998Orientation.signs 10 0x4091b05171909460b198b25370826082b8323280) = box21998_13_gram11_run0 :=
  box21998_13_gram11_run0_eq

private def box21998_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram11_run0 0 0 0 8 (153561165931352) false).map Grid.toRows)
private def box21998_13_gram11_left : Option (Grid 12) := box21998_13_gram11_leftRows.map Grid.ofRows
private theorem box21998_13_gram11_left_eq : splitChild? row21998Orientation.signs box21998_13_gram11_run0 0 0 0 8 (153561165931352) false = box21998_13_gram11_left := by decide +kernel

private def box21998_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram11_run0 0 0 0 8 (153561165931352) true).map Grid.toRows)
private def box21998_13_gram11_right : Option (Grid 12) := box21998_13_gram11_rightRows.map Grid.ofRows
private theorem box21998_13_gram11_right_eq : splitChild? row21998Orientation.signs box21998_13_gram11_run0 0 0 0 8 (153561165931352) true = box21998_13_gram11_right := by decide +kernel

private def box21998_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram11_left.bind (run row21998Orientation.signs 32 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781b0518690b49071909460a94091307398b198a897a087b093928391839083b25321537382718270826082b832b132409197815321869032807180218094608130))).map Grid.toRows)
private def box21998_13_gram12_run0 : Option (Grid 12) := box21998_13_gram12_run0Rows.map Grid.ofRows
private theorem box21998_13_gram12_run0_eq : (box21998_13_gram11_left.bind (run row21998Orientation.signs 32 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781b0518690b49071909460a94091307398b198a897a087b093928391839083b25321537382718270826082b832b132409197815321869032807180218094608130)) = box21998_13_gram12_run0 := by decide +kernel

private def box21998_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram12_run0.bind (run row21998Orientation.signs 32 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781))).map Grid.toRows)
private def box21998_13_gram12_run32 : Option (Grid 12) := box21998_13_gram12_run32Rows.map Grid.ofRows
private theorem box21998_13_gram12_run32_eq : (box21998_13_gram12_run0.bind (run row21998Orientation.signs 32 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781)) = box21998_13_gram12_run32 := by decide +kernel

private def box21998_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram12_run32.bind (run row21998Orientation.signs 9 0x607470647493607276424091948142818471))).map Grid.toRows)
private def box21998_13_gram12_run64 : Option (Grid 12) := box21998_13_gram12_run64Rows.map Grid.ofRows
private theorem box21998_13_gram12_run64_eq : (box21998_13_gram12_run32.bind (run row21998Orientation.signs 9 0x607470647493607276424091948142818471)) = box21998_13_gram12_run64 := by decide +kernel

private theorem box21998_13_gram12_run : box21998_13_gram11_left.bind (run row21998Orientation.signs 73 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781b0518690b49071909460a94091307398b198a897a087b093928391839083b25321537382718270826082b832b132409197815321869032807180218094608130) = box21998_13_gram12_run64 :=
  run_from_eq row21998Orientation.signs 32 41 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781b0518690b49071909460a94091307398b198a897a087b093928391839083b25321537382718270826082b832b132409197815321869032807180218094608130 box21998_13_gram12_run0_eq (run_from_eq row21998Orientation.signs 32 9 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781 box21998_13_gram12_run32_eq (box21998_13_gram12_run64_eq))

def box21998_13_gram12 : Tree 12 := .close 73 0x6074706474936072764240919481428184718490439071909480438084709460974074ba84a7429676826082b732409186907690b4907490b390a8609460a64074ba7398a097a08771826082b73240919781b0518690b49071909460a94091307398b198a897a087b093928391839083b25321537382718270826082b832b132409197815321869032807180218094608130
private theorem box21998_13_gram12_checked : box21998_13_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box21998_13_gram12_run (by decide +kernel)

private def box21998_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram11_right.bind (run row21998Orientation.signs 32 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b0518690b490719094607398b19842966082b83240919781b0518690719094609130b198b093928391839083b253738270826082b832409197818690328094608130))).map Grid.toRows)
private def box21998_13_gram13_run0 : Option (Grid 12) := box21998_13_gram13_run0Rows.map Grid.ofRows
private theorem box21998_13_gram13_run0_eq : (box21998_13_gram11_right.bind (run row21998Orientation.signs 32 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b0518690b490719094607398b19842966082b83240919781b0518690719094609130b198b093928391839083b253738270826082b832409197818690328094608130)) = box21998_13_gram13_run0 := by decide +kernel

private def box21998_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram13_run0.bind (run row21998Orientation.signs 32 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b051))).map Grid.toRows)
private def box21998_13_gram13_run32 : Option (Grid 12) := box21998_13_gram13_run32Rows.map Grid.ofRows
private theorem box21998_13_gram13_run32_eq : (box21998_13_gram13_run0.bind (run row21998Orientation.signs 32 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b051)) = box21998_13_gram13_run32 := by decide +kernel

private def box21998_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram13_run32.bind (run row21998Orientation.signs 12 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094))).map Grid.toRows)
private def box21998_13_gram13_run64 : Option (Grid 12) := box21998_13_gram13_run64Rows.map Grid.ofRows
private theorem box21998_13_gram13_run64_eq : (box21998_13_gram13_run32.bind (run row21998Orientation.signs 12 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094)) = box21998_13_gram13_run64 := by decide +kernel

private theorem box21998_13_gram13_run : box21998_13_gram11_right.bind (run row21998Orientation.signs 76 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b0518690b490719094607398b19842966082b83240919781b0518690719094609130b198b093928391839083b253738270826082b832409197818690328094608130) = box21998_13_gram13_run64 :=
  run_from_eq row21998Orientation.signs 32 44 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b0518690b490719094607398b19842966082b83240919781b0518690719094609130b198b093928391839083b253738270826082b832409197818690328094608130 box21998_13_gram13_run0_eq (run_from_eq row21998Orientation.signs 32 12 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b051 box21998_13_gram13_run32_eq (box21998_13_gram13_run64_eq))

def box21998_13_gram13 : Tree 12 := .close 76 0xb4a24280b240a240b420b4a784a7a2874287a087b7a47094a874a84240919781b051b490849074904280946074bab198b4a784a7b7a47194a274b732409142b0b890b4907490946074ba7398a8976082b73240919781b0518690b490719094607398b19842966082b83240919781b0518690719094609130b198b093928391839083b253738270826082b832409197818690328094608130
private theorem box21998_13_gram13_checked : box21998_13_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box21998_13_gram13_run (by decide +kernel)

def box21998_13_gram11 : Tree 12 := .split 10 0x4091b05171909460b198b25370826082b8323280 0 8 (153561165931352) box21998_13_gram12 box21998_13_gram13
private theorem box21998_13_gram11_checked : box21998_13_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram11_run box21998_13_gram11_left_eq box21998_13_gram11_right_eq box21998_13_gram12_checked box21998_13_gram13_checked

def box21998_13_gram9 : Tree 12 := .split 21 0x40919460739840919781719094604091978186907190978094609130b093978390837382708291808130 2 8 (49698553150917) box21998_13_gram10 box21998_13_gram11
private theorem box21998_13_gram9_checked : box21998_13_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram9_run box21998_13_gram9_left_eq box21998_13_gram9_right_eq box21998_13_gram10_checked box21998_13_gram11_checked

def box21998_13_gram5 : Tree 12 := .split 1 0x7120 0 8 (142481401950508) box21998_13_gram6 box21998_13_gram9
private theorem box21998_13_gram5_checked : box21998_13_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram5_run box21998_13_gram5_left_eq box21998_13_gram5_right_eq box21998_13_gram6_checked box21998_13_gram9_checked

private def box21998_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram4_right.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_13_gram14_run0 : Option (Grid 12) := box21998_13_gram14_run0Rows.map Grid.ofRows
private theorem box21998_13_gram14_run0_eq : (box21998_13_gram4_right.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_13_gram14_run0 := by decide +kernel

private theorem box21998_13_gram14_run : box21998_13_gram4_right.bind (run row21998Orientation.signs 2 0x97837382) = box21998_13_gram14_run0 :=
  box21998_13_gram14_run0_eq

private def box21998_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram14_run0 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box21998_13_gram14_left : Option (Grid 12) := box21998_13_gram14_leftRows.map Grid.ofRows
private theorem box21998_13_gram14_left_eq : splitChild? row21998Orientation.signs box21998_13_gram14_run0 0 0 0 8 (142481401950508) false = box21998_13_gram14_left := by decide +kernel

private def box21998_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram14_run0 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box21998_13_gram14_right : Option (Grid 12) := box21998_13_gram14_rightRows.map Grid.ofRows
private theorem box21998_13_gram14_right_eq : splitChild? row21998Orientation.signs box21998_13_gram14_run0 0 0 0 8 (142481401950508) true = box21998_13_gram14_right := by decide +kernel

private def box21998_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram14_left.bind (run row21998Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21998_13_gram15_run0 : Option (Grid 12) := box21998_13_gram15_run0Rows.map Grid.ofRows
private theorem box21998_13_gram15_run0_eq : (box21998_13_gram14_left.bind (run row21998Orientation.signs 2 0x50212180)) = box21998_13_gram15_run0 := by decide +kernel

private theorem box21998_13_gram15_run : box21998_13_gram14_left.bind (run row21998Orientation.signs 2 0x50212180) = box21998_13_gram15_run0 :=
  box21998_13_gram15_run0_eq

def box21998_13_gram15 : Tree 12 := .close 2 0x50212180
private theorem box21998_13_gram15_checked : box21998_13_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box21998_13_gram15_run (by decide +kernel)

private def box21998_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram14_right.bind (run row21998Orientation.signs 12 0x215353213210215391303210908321535321918021808130))).map Grid.toRows)
private def box21998_13_gram16_run0 : Option (Grid 12) := box21998_13_gram16_run0Rows.map Grid.ofRows
private theorem box21998_13_gram16_run0_eq : (box21998_13_gram14_right.bind (run row21998Orientation.signs 12 0x215353213210215391303210908321535321918021808130)) = box21998_13_gram16_run0 := by decide +kernel

private theorem box21998_13_gram16_run : box21998_13_gram14_right.bind (run row21998Orientation.signs 12 0x215353213210215391303210908321535321918021808130) = box21998_13_gram16_run0 :=
  box21998_13_gram16_run0_eq

private def box21998_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram16_run0 0 0 2 8 (93731075248096) false).map Grid.toRows)
private def box21998_13_gram16_left : Option (Grid 12) := box21998_13_gram16_leftRows.map Grid.ofRows
private theorem box21998_13_gram16_left_eq : splitChild? row21998Orientation.signs box21998_13_gram16_run0 0 0 2 8 (93731075248096) false = box21998_13_gram16_left := by decide +kernel

private def box21998_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram16_run0 0 0 2 8 (93731075248096) true).map Grid.toRows)
private def box21998_13_gram16_right : Option (Grid 12) := box21998_13_gram16_rightRows.map Grid.ofRows
private theorem box21998_13_gram16_right_eq : splitChild? row21998Orientation.signs box21998_13_gram16_run0 0 0 2 8 (93731075248096) true = box21998_13_gram16_right := by decide +kernel

private def box21998_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram16_left.bind (run row21998Orientation.signs 8 0x40919460409194604091946040919460))).map Grid.toRows)
private def box21998_13_gram17_run0 : Option (Grid 12) := box21998_13_gram17_run0Rows.map Grid.ofRows
private theorem box21998_13_gram17_run0_eq : (box21998_13_gram16_left.bind (run row21998Orientation.signs 8 0x40919460409194604091946040919460)) = box21998_13_gram17_run0 := by decide +kernel

private theorem box21998_13_gram17_run : box21998_13_gram16_left.bind (run row21998Orientation.signs 8 0x40919460409194604091946040919460) = box21998_13_gram17_run0 :=
  box21998_13_gram17_run0_eq

private def box21998_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram17_run0 0 0 0 8 (153561165931352) false).map Grid.toRows)
private def box21998_13_gram17_left : Option (Grid 12) := box21998_13_gram17_leftRows.map Grid.ofRows
private theorem box21998_13_gram17_left_eq : splitChild? row21998Orientation.signs box21998_13_gram17_run0 0 0 0 8 (153561165931352) false = box21998_13_gram17_left := by decide +kernel

private def box21998_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram17_run0 0 0 0 8 (153561165931352) true).map Grid.toRows)
private def box21998_13_gram17_right : Option (Grid 12) := box21998_13_gram17_rightRows.map Grid.ofRows
private theorem box21998_13_gram17_right_eq : splitChild? row21998Orientation.signs box21998_13_gram17_run0 0 0 0 8 (153561165931352) true = box21998_13_gram17_right := by decide +kernel

private def box21998_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram17_left.bind (run row21998Orientation.signs 4 0x8230325121808130))).map Grid.toRows)
private def box21998_13_gram18_run0 : Option (Grid 12) := box21998_13_gram18_run0Rows.map Grid.ofRows
private theorem box21998_13_gram18_run0_eq : (box21998_13_gram17_left.bind (run row21998Orientation.signs 4 0x8230325121808130)) = box21998_13_gram18_run0 := by decide +kernel

private theorem box21998_13_gram18_run : box21998_13_gram17_left.bind (run row21998Orientation.signs 4 0x8230325121808130) = box21998_13_gram18_run0 :=
  box21998_13_gram18_run0_eq

def box21998_13_gram18 : Tree 12 := .close 4 0x8230325121808130
private theorem box21998_13_gram18_checked : box21998_13_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box21998_13_gram18_run (by decide +kernel)

private def box21998_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram17_right.bind (run row21998Orientation.signs 32 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b2532153768273826082b832409197817681b051532186907190619097809460913085103210b1987185b0939083b253215370826082b832b1323251852153218690218081308520))).map Grid.toRows)
private def box21998_13_gram19_run0 : Option (Grid 12) := box21998_13_gram19_run0Rows.map Grid.ofRows
private theorem box21998_13_gram19_run0_eq : (box21998_13_gram17_right.bind (run row21998Orientation.signs 32 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b2532153768273826082b832409197817681b051532186907190619097809460913085103210b1987185b0939083b253215370826082b832b1323251852153218690218081308520)) = box21998_13_gram19_run0 := by decide +kernel

private def box21998_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram19_run0.bind (run row21998Orientation.signs 32 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b253215376827382))).map Grid.toRows)
private def box21998_13_gram19_run32 : Option (Grid 12) := box21998_13_gram19_run32Rows.map Grid.ofRows
private theorem box21998_13_gram19_run32_eq : (box21998_13_gram19_run0.bind (run row21998Orientation.signs 32 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b253215376827382)) = box21998_13_gram19_run32 := by decide +kernel

private def box21998_13_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram19_run32.bind (run row21998Orientation.signs 3 0x10b5b175b7a4))).map Grid.toRows)
private def box21998_13_gram19_run64 : Option (Grid 12) := box21998_13_gram19_run64Rows.map Grid.ofRows
private theorem box21998_13_gram19_run64_eq : (box21998_13_gram19_run32.bind (run row21998Orientation.signs 3 0x10b5b175b7a4)) = box21998_13_gram19_run64 := by decide +kernel

private theorem box21998_13_gram19_run : box21998_13_gram17_right.bind (run row21998Orientation.signs 67 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b2532153768273826082b832409197817681b051532186907190619097809460913085103210b1987185b0939083b253215370826082b832b1323251852153218690218081308520) = box21998_13_gram19_run64 :=
  run_from_eq row21998Orientation.signs 32 35 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b2532153768273826082b832409197817681b051532186907190619097809460913085103210b1987185b0939083b253215370826082b832b1323251852153218690218081308520 box21998_13_gram19_run0_eq (run_from_eq row21998Orientation.signs 32 3 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b253215376827382 box21998_13_gram19_run32_eq (box21998_13_gram19_run64_eq))

def box21998_13_gram19 : Tree 12 := .close 67 0x10b5b175b7a4b0a47194a07475324091b4a0b4907490946074bab198a097a0876072b73240919781b0515021b890b490719094603210b198a89773857185b2532153768273826082b832409197817681b051532186907190619097809460913085103210b1987185b0939083b253215370826082b832b1323251852153218690218081308520
private theorem box21998_13_gram19_checked : box21998_13_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box21998_13_gram19_run (by decide +kernel)

def box21998_13_gram17 : Tree 12 := .split 8 0x40919460409194604091946040919460 0 8 (153561165931352) box21998_13_gram18 box21998_13_gram19
private theorem box21998_13_gram17_checked : box21998_13_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram17_run box21998_13_gram17_left_eq box21998_13_gram17_right_eq box21998_13_gram18_checked box21998_13_gram19_checked

private def box21998_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram16_right.bind (run row21998Orientation.signs 16 0x2185218381528532813282513251853153212180812021538132325153212180))).map Grid.toRows)
private def box21998_13_gram20_run0 : Option (Grid 12) := box21998_13_gram20_run0Rows.map Grid.ofRows
private theorem box21998_13_gram20_run0_eq : (box21998_13_gram16_right.bind (run row21998Orientation.signs 16 0x2185218381528532813282513251853153212180812021538132325153212180)) = box21998_13_gram20_run0 := by decide +kernel

private theorem box21998_13_gram20_run : box21998_13_gram16_right.bind (run row21998Orientation.signs 16 0x2185218381528532813282513251853153212180812021538132325153212180) = box21998_13_gram20_run0 :=
  box21998_13_gram20_run0_eq

def box21998_13_gram20 : Tree 12 := .close 16 0x2185218381528532813282513251853153212180812021538132325153212180
private theorem box21998_13_gram20_checked : box21998_13_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box21998_13_gram20_run (by decide +kernel)

def box21998_13_gram16 : Tree 12 := .split 12 0x215353213210215391303210908321535321918021808130 2 8 (93731075248096) box21998_13_gram17 box21998_13_gram20
private theorem box21998_13_gram16_checked : box21998_13_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram16_run box21998_13_gram16_left_eq box21998_13_gram16_right_eq box21998_13_gram17_checked box21998_13_gram20_checked

def box21998_13_gram14 : Tree 12 := .split 2 0x97837382 0 8 (142481401950508) box21998_13_gram15 box21998_13_gram16
private theorem box21998_13_gram14_checked : box21998_13_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram14_run box21998_13_gram14_left_eq box21998_13_gram14_right_eq box21998_13_gram15_checked box21998_13_gram16_checked

def box21998_13_gram4 : Tree 12 := .split 1 0x9083 2 8 (71714814199507) box21998_13_gram5 box21998_13_gram14
theorem box21998_13_gram4_checked : box21998_13_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram4_run box21998_13_gram4_left_eq box21998_13_gram4_right_eq box21998_13_gram5_checked box21998_13_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
