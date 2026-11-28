module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram105_right.bind (run row27758Orientation.signs 8 0x40818490408182718031819380919031))).map Grid.toRows)
private def box27758_15_gram137_run0 : Option (Grid 12) := box27758_15_gram137_run0Rows.map Grid.ofRows
private theorem box27758_15_gram137_run0_eq : (box27758_15_gram105_right.bind (run row27758Orientation.signs 8 0x40818490408182718031819380919031)) = box27758_15_gram137_run0 := by decide +kernel

private theorem box27758_15_gram137_run : box27758_15_gram105_right.bind (run row27758Orientation.signs 8 0x40818490408182718031819380919031) = box27758_15_gram137_run0 :=
  box27758_15_gram137_run0_eq

private def box27758_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram137_run0 0 0 4 6 (-99733248854098) false).map Grid.toRows)
private def box27758_15_gram137_left : Option (Grid 12) := box27758_15_gram137_leftRows.map Grid.ofRows
private theorem box27758_15_gram137_left_eq : splitChild? row27758Orientation.signs box27758_15_gram137_run0 0 0 4 6 (-99733248854098) false = box27758_15_gram137_left := by decide +kernel

private def box27758_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram137_run0 0 0 4 6 (-99733248854098) true).map Grid.toRows)
private def box27758_15_gram137_right : Option (Grid 12) := box27758_15_gram137_rightRows.map Grid.ofRows
private theorem box27758_15_gram137_right_eq : splitChild? row27758Orientation.signs box27758_15_gram137_run0 0 0 4 6 (-99733248854098) true = box27758_15_gram137_right := by decide +kernel

private theorem box27758_15_gram138_run : box27758_15_gram137_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram137_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram137_left

private def box27758_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram137_left 0 0 1 9 (190735248052028) false).map Grid.toRows)
private def box27758_15_gram138_left : Option (Grid 12) := box27758_15_gram138_leftRows.map Grid.ofRows
private theorem box27758_15_gram138_left_eq : splitChild? row27758Orientation.signs box27758_15_gram137_left 0 0 1 9 (190735248052028) false = box27758_15_gram138_left := by decide +kernel

private def box27758_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram137_left 0 0 1 9 (190735248052028) true).map Grid.toRows)
private def box27758_15_gram138_right : Option (Grid 12) := box27758_15_gram138_rightRows.map Grid.ofRows
private theorem box27758_15_gram138_right_eq : splitChild? row27758Orientation.signs box27758_15_gram137_left 0 0 1 9 (190735248052028) true = box27758_15_gram138_right := by decide +kernel

private def box27758_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram138_left.bind (run row27758Orientation.signs 31 0x5341b08343818261849021808640b3986094b984758461844081826185418490826442814081864180318490426021606194609482648193864343919031))).map Grid.toRows)
private def box27758_15_gram139_run0 : Option (Grid 12) := box27758_15_gram139_run0Rows.map Grid.ofRows
private theorem box27758_15_gram139_run0_eq : (box27758_15_gram138_left.bind (run row27758Orientation.signs 31 0x5341b08343818261849021808640b3986094b984758461844081826185418490826442814081864180318490426021606194609482648193864343919031)) = box27758_15_gram139_run0 := by decide +kernel

private theorem box27758_15_gram139_run : box27758_15_gram138_left.bind (run row27758Orientation.signs 31 0x5341b08343818261849021808640b3986094b984758461844081826185418490826442814081864180318490426021606194609482648193864343919031) = box27758_15_gram139_run0 :=
  box27758_15_gram139_run0_eq

private def box27758_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram139_run0 0 0 4 6 (-110729809733632) false).map Grid.toRows)
private def box27758_15_gram139_left : Option (Grid 12) := box27758_15_gram139_leftRows.map Grid.ofRows
private theorem box27758_15_gram139_left_eq : splitChild? row27758Orientation.signs box27758_15_gram139_run0 0 0 4 6 (-110729809733632) false = box27758_15_gram139_left := by decide +kernel

private def box27758_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram139_run0 0 0 4 6 (-110729809733632) true).map Grid.toRows)
private def box27758_15_gram139_right : Option (Grid 12) := box27758_15_gram139_rightRows.map Grid.ofRows
private theorem box27758_15_gram139_right_eq : splitChild? row27758Orientation.signs box27758_15_gram139_run0 0 0 4 6 (-110729809733632) true = box27758_15_gram139_right := by decide +kernel

private def box27758_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram139_left.bind (run row27758Orientation.signs 4 0xb398b984b480b082))).map Grid.toRows)
private def box27758_15_gram140_run0 : Option (Grid 12) := box27758_15_gram140_run0Rows.map Grid.ofRows
private theorem box27758_15_gram140_run0_eq : (box27758_15_gram139_left.bind (run row27758Orientation.signs 4 0xb398b984b480b082)) = box27758_15_gram140_run0 := by decide +kernel

private theorem box27758_15_gram140_run : box27758_15_gram139_left.bind (run row27758Orientation.signs 4 0xb398b984b480b082) = box27758_15_gram140_run0 :=
  box27758_15_gram140_run0_eq

private def box27758_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram140_run0 0 0 1 9 (181253443253322) false).map Grid.toRows)
private def box27758_15_gram140_left : Option (Grid 12) := box27758_15_gram140_leftRows.map Grid.ofRows
private theorem box27758_15_gram140_left_eq : splitChild? row27758Orientation.signs box27758_15_gram140_run0 0 0 1 9 (181253443253322) false = box27758_15_gram140_left := by decide +kernel

private def box27758_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram140_run0 0 0 1 9 (181253443253322) true).map Grid.toRows)
private def box27758_15_gram140_right : Option (Grid 12) := box27758_15_gram140_rightRows.map Grid.ofRows
private theorem box27758_15_gram140_right_eq : splitChild? row27758Orientation.signs box27758_15_gram140_run0 0 0 1 9 (181253443253322) true = box27758_15_gram140_right := by decide +kernel

private def box27758_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram140_left.bind (run row27758Orientation.signs 22 0x8541849085bab5634081b671a861a8418641534180318490b1a5a465a1656594639461948193439195419031))).map Grid.toRows)
private def box27758_15_gram141_run0 : Option (Grid 12) := box27758_15_gram141_run0Rows.map Grid.ofRows
private theorem box27758_15_gram141_run0_eq : (box27758_15_gram140_left.bind (run row27758Orientation.signs 22 0x8541849085bab5634081b671a861a8418641534180318490b1a5a465a1656594639461948193439195419031)) = box27758_15_gram141_run0 := by decide +kernel

private theorem box27758_15_gram141_run : box27758_15_gram140_left.bind (run row27758Orientation.signs 22 0x8541849085bab5634081b671a861a8418641534180318490b1a5a465a1656594639461948193439195419031) = box27758_15_gram141_run0 :=
  box27758_15_gram141_run0_eq

def box27758_15_gram141 : Tree 12 := .close 22 0x8541849085bab5634081b671a861a8418641534180318490b1a5a465a1656594639461948193439195419031
private theorem box27758_15_gram141_checked : box27758_15_gram141.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram141_run (by decide +kernel)

private def box27758_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram140_right.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541))).map Grid.toRows)
private def box27758_15_gram142_run0 : Option (Grid 12) := box27758_15_gram142_run0Rows.map Grid.ofRows
private theorem box27758_15_gram142_run0_eq : (box27758_15_gram140_right.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541)) = box27758_15_gram142_run0 := by decide +kernel

private theorem box27758_15_gram142_run : box27758_15_gram140_right.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541) = box27758_15_gram142_run0 :=
  box27758_15_gram142_run0_eq

def box27758_15_gram142 : Tree 12 := .close 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541
private theorem box27758_15_gram142_checked : box27758_15_gram142.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram142_run (by decide +kernel)

def box27758_15_gram140 : Tree 12 := .split 4 0xb398b984b480b082 1 9 (181253443253322) box27758_15_gram141 box27758_15_gram142
private theorem box27758_15_gram140_checked : box27758_15_gram140.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram140_run box27758_15_gram140_left_eq box27758_15_gram140_right_eq box27758_15_gram141_checked box27758_15_gram142_checked

private def box27758_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram139_right.bind (run row27758Orientation.signs 32 0x8094845185bab563a861b6a8b398a165b984a8616541a821b480b698a1656184b082a2618261864165412180b287a165639461946184657487648261864176212180))).map Grid.toRows)
private def box27758_15_gram143_run0 : Option (Grid 12) := box27758_15_gram143_run0Rows.map Grid.ofRows
private theorem box27758_15_gram143_run0_eq : (box27758_15_gram139_right.bind (run row27758Orientation.signs 32 0x8094845185bab563a861b6a8b398a165b984a8616541a821b480b698a1656184b082a2618261864165412180b287a165639461946184657487648261864176212180)) = box27758_15_gram143_run0 := by decide +kernel

private def box27758_15_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram143_run0.bind (run row27758Orientation.signs 1 0x8094))).map Grid.toRows)
private def box27758_15_gram143_run32 : Option (Grid 12) := box27758_15_gram143_run32Rows.map Grid.ofRows
private theorem box27758_15_gram143_run32_eq : (box27758_15_gram143_run0.bind (run row27758Orientation.signs 1 0x8094)) = box27758_15_gram143_run32 := by decide +kernel

private theorem box27758_15_gram143_run : box27758_15_gram139_right.bind (run row27758Orientation.signs 33 0x8094845185bab563a861b6a8b398a165b984a8616541a821b480b698a1656184b082a2618261864165412180b287a165639461946184657487648261864176212180) = box27758_15_gram143_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x8094845185bab563a861b6a8b398a165b984a8616541a821b480b698a1656184b082a2618261864165412180b287a165639461946184657487648261864176212180 box27758_15_gram143_run0_eq (box27758_15_gram143_run32_eq)

def box27758_15_gram143 : Tree 12 := .close 33 0x8094845185bab563a861b6a8b398a165b984a8616541a821b480b698a1656184b082a2618261864165412180b287a165639461946184657487648261864176212180
private theorem box27758_15_gram143_checked : box27758_15_gram143.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram143_run (by decide +kernel)

def box27758_15_gram139 : Tree 12 := .split 31 0x5341b08343818261849021808640b3986094b984758461844081826185418490826442814081864180318490426021606194609482648193864343919031 4 6 (-110729809733632) box27758_15_gram140 box27758_15_gram143
private theorem box27758_15_gram139_checked : box27758_15_gram139.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram138_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram139_run box27758_15_gram139_left_eq box27758_15_gram139_right_eq box27758_15_gram140_checked box27758_15_gram143_checked

private def box27758_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram138_right.bind (run row27758Orientation.signs 32 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b287826121808261874185415341504184902180216086406094b98461846084826443814281408180318490826042608640659461946094608481938093439195419031))).map Grid.toRows)
private def box27758_15_gram144_run0 : Option (Grid 12) := box27758_15_gram144_run0Rows.map Grid.ofRows
private theorem box27758_15_gram144_run0_eq : (box27758_15_gram138_right.bind (run row27758Orientation.signs 32 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b287826121808261874185415341504184902180216086406094b98461846084826443814281408180318490826042608640659461946094608481938093439195419031)) = box27758_15_gram144_run0 := by decide +kernel

private def box27758_15_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram144_run0.bind (run row27758Orientation.signs 32 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b2878261))).map Grid.toRows)
private def box27758_15_gram144_run32 : Option (Grid 12) := box27758_15_gram144_run32Rows.map Grid.ofRows
private theorem box27758_15_gram144_run32_eq : (box27758_15_gram144_run0.bind (run row27758Orientation.signs 32 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b2878261)) = box27758_15_gram144_run32 := by decide +kernel

private def box27758_15_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram144_run32.bind (run row27758Orientation.signs 32 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b980))).map Grid.toRows)
private def box27758_15_gram144_run64 : Option (Grid 12) := box27758_15_gram144_run64Rows.map Grid.ofRows
private theorem box27758_15_gram144_run64_eq : (box27758_15_gram144_run32.bind (run row27758Orientation.signs 32 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b980)) = box27758_15_gram144_run64 := by decide +kernel

private def box27758_15_gram144_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram144_run64.bind (run row27758Orientation.signs 18 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083))).map Grid.toRows)
private def box27758_15_gram144_run96 : Option (Grid 12) := box27758_15_gram144_run96Rows.map Grid.ofRows
private theorem box27758_15_gram144_run96_eq : (box27758_15_gram144_run64.bind (run row27758Orientation.signs 18 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083)) = box27758_15_gram144_run96 := by decide +kernel

private theorem box27758_15_gram144_run : box27758_15_gram138_right.bind (run row27758Orientation.signs 114 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b287826121808261874185415341504184902180216086406094b98461846084826443814281408180318490826042608640659461946094608481938093439195419031) = box27758_15_gram144_run96 :=
  run_from_eq row27758Orientation.signs 32 82 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b287826121808261874185415341504184902180216086406094b98461846084826443814281408180318490826042608640659461946094608481938093439195419031 box27758_15_gram144_run0_eq (run_from_eq row27758Orientation.signs 32 50 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b2878261 box27758_15_gram144_run32_eq (run_from_eq row27758Orientation.signs 32 18 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b980 box27758_15_gram144_run64_eq (box27758_15_gram144_run96_eq)))

private def box27758_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram144_run96 0 0 4 6 (-110729809733632) false).map Grid.toRows)
private def box27758_15_gram144_left : Option (Grid 12) := box27758_15_gram144_leftRows.map Grid.ofRows
private theorem box27758_15_gram144_left_eq : splitChild? row27758Orientation.signs box27758_15_gram144_run96 0 0 4 6 (-110729809733632) false = box27758_15_gram144_left := by decide +kernel

private def box27758_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram144_run96 0 0 4 6 (-110729809733632) true).map Grid.toRows)
private def box27758_15_gram144_right : Option (Grid 12) := box27758_15_gram144_rightRows.map Grid.ofRows
private theorem box27758_15_gram144_right_eq : splitChild? row27758Orientation.signs box27758_15_gram144_run96 0 0 4 6 (-110729809733632) true = box27758_15_gram144_right := by decide +kernel

private def box27758_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram144_left.bind (run row27758Orientation.signs 32 0x409660a5a085659480946094908450846593958350814081a861a0618451a051854180316031a821531085ba5398a1656594639461945084657481544381508140818451a8212180))).map Grid.toRows)
private def box27758_15_gram145_run0 : Option (Grid 12) := box27758_15_gram145_run0Rows.map Grid.ofRows
private theorem box27758_15_gram145_run0_eq : (box27758_15_gram144_left.bind (run row27758Orientation.signs 32 0x409660a5a085659480946094908450846593958350814081a861a0618451a051854180316031a821531085ba5398a1656594639461945084657481544381508140818451a8212180)) = box27758_15_gram145_run0 := by decide +kernel

private def box27758_15_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram145_run0.bind (run row27758Orientation.signs 4 0x409660a5a0856594))).map Grid.toRows)
private def box27758_15_gram145_run32 : Option (Grid 12) := box27758_15_gram145_run32Rows.map Grid.ofRows
private theorem box27758_15_gram145_run32_eq : (box27758_15_gram145_run0.bind (run row27758Orientation.signs 4 0x409660a5a0856594)) = box27758_15_gram145_run32 := by decide +kernel

private theorem box27758_15_gram145_run : box27758_15_gram144_left.bind (run row27758Orientation.signs 36 0x409660a5a085659480946094908450846593958350814081a861a0618451a051854180316031a821531085ba5398a1656594639461945084657481544381508140818451a8212180) = box27758_15_gram145_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x409660a5a085659480946094908450846593958350814081a861a0618451a051854180316031a821531085ba5398a1656594639461945084657481544381508140818451a8212180 box27758_15_gram145_run0_eq (box27758_15_gram145_run32_eq)

def box27758_15_gram145 : Tree 12 := .close 36 0x409660a5a085659480946094908450846593958350814081a861a0618451a051854180316031a821531085ba5398a1656594639461945084657481544381508140818451a8212180
private theorem box27758_15_gram145_checked : box27758_15_gram145.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram145_run (by decide +kernel)

private def box27758_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram144_right.bind (run row27758Orientation.signs 13 0xa86586946581a861845186418541654161946184815484518641))).map Grid.toRows)
private def box27758_15_gram146_run0 : Option (Grid 12) := box27758_15_gram146_run0Rows.map Grid.ofRows
private theorem box27758_15_gram146_run0_eq : (box27758_15_gram144_right.bind (run row27758Orientation.signs 13 0xa86586946581a861845186418541654161946184815484518641)) = box27758_15_gram146_run0 := by decide +kernel

private theorem box27758_15_gram146_run : box27758_15_gram144_right.bind (run row27758Orientation.signs 13 0xa86586946581a861845186418541654161946184815484518641) = box27758_15_gram146_run0 :=
  box27758_15_gram146_run0_eq

def box27758_15_gram146 : Tree 12 := .close 13 0xa86586946581a861845186418541654161946184815484518641
private theorem box27758_15_gram146_checked : box27758_15_gram146.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram146_run (by decide +kernel)

def box27758_15_gram144 : Tree 12 := .split 114 0x85baa2618231a821b580218032105081a261826182312180321085baa1656574b593b083b08282618231a8217621b98021803210b398b083b082a26182618231b98021803210b398b287b083b08282618231b98021803210b398b083b08282618231b98021803210b398b287a165b98465748764b083b082826182317621b48021803210b398b287b98475846184b083b08282618231b480218086403210b398b287826121808261874185415341504184902180216086406094b98461846084826443814281408180318490826042608640659461946094608481938093439195419031 4 6 (-110729809733632) box27758_15_gram145 box27758_15_gram146
private theorem box27758_15_gram144_checked : box27758_15_gram144.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram138_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram144_run box27758_15_gram144_left_eq box27758_15_gram144_right_eq box27758_15_gram145_checked box27758_15_gram146_checked

def box27758_15_gram138 : Tree 12 := .split 0 0x0 1 9 (190735248052028) box27758_15_gram139 box27758_15_gram144
private theorem box27758_15_gram138_checked : box27758_15_gram138.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram138_run box27758_15_gram138_left_eq box27758_15_gram138_right_eq box27758_15_gram139_checked box27758_15_gram144_checked

private def box27758_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram137_right.bind (run row27758Orientation.signs 21 0x826153412180826121804396a16582616541216061848264428143618261864142602160619460946084))).map Grid.toRows)
private def box27758_15_gram147_run0 : Option (Grid 12) := box27758_15_gram147_run0Rows.map Grid.ofRows
private theorem box27758_15_gram147_run0_eq : (box27758_15_gram137_right.bind (run row27758Orientation.signs 21 0x826153412180826121804396a16582616541216061848264428143618261864142602160619460946084)) = box27758_15_gram147_run0 := by decide +kernel

private theorem box27758_15_gram147_run : box27758_15_gram137_right.bind (run row27758Orientation.signs 21 0x826153412180826121804396a16582616541216061848264428143618261864142602160619460946084) = box27758_15_gram147_run0 :=
  box27758_15_gram147_run0_eq

private def box27758_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram147_run0 0 0 1 9 (190735248052028) false).map Grid.toRows)
private def box27758_15_gram147_left : Option (Grid 12) := box27758_15_gram147_leftRows.map Grid.ofRows
private theorem box27758_15_gram147_left_eq : splitChild? row27758Orientation.signs box27758_15_gram147_run0 0 0 1 9 (190735248052028) false = box27758_15_gram147_left := by decide +kernel

private def box27758_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram147_run0 0 0 1 9 (190735248052028) true).map Grid.toRows)
private def box27758_15_gram147_right : Option (Grid 12) := box27758_15_gram147_rightRows.map Grid.ofRows
private theorem box27758_15_gram147_right_eq : splitChild? row27758Orientation.signs box27758_15_gram147_run0 0 0 1 9 (190735248052028) true = box27758_15_gram147_right := by decide +kernel

private def box27758_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram147_left.bind (run row27758Orientation.signs 32 0x41a5a184a451a460a0846084a182a2618261a061a45184902180a186a165609461846593408182618641654153418031a821849021806184819380934391a2618261954190312180))).map Grid.toRows)
private def box27758_15_gram148_run0 : Option (Grid 12) := box27758_15_gram148_run0Rows.map Grid.ofRows
private theorem box27758_15_gram148_run0_eq : (box27758_15_gram147_left.bind (run row27758Orientation.signs 32 0x41a5a184a451a460a0846084a182a2618261a061a45184902180a186a165609461846593408182618641654153418031a821849021806184819380934391a2618261954190312180)) = box27758_15_gram148_run0 := by decide +kernel

private def box27758_15_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram148_run0.bind (run row27758Orientation.signs 4 0x41a5a184a451a460))).map Grid.toRows)
private def box27758_15_gram148_run32 : Option (Grid 12) := box27758_15_gram148_run32Rows.map Grid.ofRows
private theorem box27758_15_gram148_run32_eq : (box27758_15_gram148_run0.bind (run row27758Orientation.signs 4 0x41a5a184a451a460)) = box27758_15_gram148_run32 := by decide +kernel

private theorem box27758_15_gram148_run : box27758_15_gram147_left.bind (run row27758Orientation.signs 36 0x41a5a184a451a460a0846084a182a2618261a061a45184902180a186a165609461846593408182618641654153418031a821849021806184819380934391a2618261954190312180) = box27758_15_gram148_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x41a5a184a451a460a0846084a182a2618261a061a45184902180a186a165609461846593408182618641654153418031a821849021806184819380934391a2618261954190312180 box27758_15_gram148_run0_eq (box27758_15_gram148_run32_eq)

def box27758_15_gram148 : Tree 12 := .close 36 0x41a5a184a451a460a0846084a182a2618261a061a45184902180a186a165609461846593408182618641654153418031a821849021806184819380934391a2618261954190312180
private theorem box27758_15_gram148_checked : box27758_15_gram148.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram147_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram148_run (by decide +kernel)

private def box27758_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram147_right.bind (run row27758Orientation.signs 32 0xa085a0656094a0846084859365938493649386436543804350434081a4614361a061a84185416341534164314396a465a16565946394619465938193439195419031))).map Grid.toRows)
private def box27758_15_gram149_run0 : Option (Grid 12) := box27758_15_gram149_run0Rows.map Grid.ofRows
private theorem box27758_15_gram149_run0_eq : (box27758_15_gram147_right.bind (run row27758Orientation.signs 32 0xa085a0656094a0846084859365938493649386436543804350434081a4614361a061a84185416341534164314396a465a16565946394619465938193439195419031)) = box27758_15_gram149_run0 := by decide +kernel

private def box27758_15_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram149_run0.bind (run row27758Orientation.signs 1 0xa085))).map Grid.toRows)
private def box27758_15_gram149_run32 : Option (Grid 12) := box27758_15_gram149_run32Rows.map Grid.ofRows
private theorem box27758_15_gram149_run32_eq : (box27758_15_gram149_run0.bind (run row27758Orientation.signs 1 0xa085)) = box27758_15_gram149_run32 := by decide +kernel

private theorem box27758_15_gram149_run : box27758_15_gram147_right.bind (run row27758Orientation.signs 33 0xa085a0656094a0846084859365938493649386436543804350434081a4614361a061a84185416341534164314396a465a16565946394619465938193439195419031) = box27758_15_gram149_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0xa085a0656094a0846084859365938493649386436543804350434081a4614361a061a84185416341534164314396a465a16565946394619465938193439195419031 box27758_15_gram149_run0_eq (box27758_15_gram149_run32_eq)

def box27758_15_gram149 : Tree 12 := .close 33 0xa085a0656094a0846084859365938493649386436543804350434081a4614361a061a84185416341534164314396a465a16565946394619465938193439195419031
private theorem box27758_15_gram149_checked : box27758_15_gram149.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram149_run (by decide +kernel)

def box27758_15_gram147 : Tree 12 := .split 21 0x826153412180826121804396a16582616541216061848264428143618261864142602160619460946084 1 9 (190735248052028) box27758_15_gram148 box27758_15_gram149
private theorem box27758_15_gram147_checked : box27758_15_gram147.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram147_run box27758_15_gram147_left_eq box27758_15_gram147_right_eq box27758_15_gram148_checked box27758_15_gram149_checked

def box27758_15_gram137 : Tree 12 := .split 8 0x40818490408182718031819380919031 4 6 (-99733248854098) box27758_15_gram138 box27758_15_gram147
theorem box27758_15_gram137_checked : box27758_15_gram137.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram137_run box27758_15_gram137_left_eq box27758_15_gram137_right_eq box27758_15_gram138_checked box27758_15_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
