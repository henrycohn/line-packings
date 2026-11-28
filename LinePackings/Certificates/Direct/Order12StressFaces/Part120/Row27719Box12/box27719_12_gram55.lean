module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

/-! # Gram checks for row 27719 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_12_gram55_run : box27719_12_gram54_left.bind (run row27719Orientation.signs 0 0x0) = box27719_12_gram54_left :=
  run_from_zero row27719Orientation.signs 0 box27719_12_gram54_left

private def box27719_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram54_left 0 0 1 6 (164106066822922) false).map Grid.toRows)
private def box27719_12_gram55_left : Option (Grid 12) := box27719_12_gram55_leftRows.map Grid.ofRows
private theorem box27719_12_gram55_left_eq : splitChild? row27719Orientation.signs box27719_12_gram54_left 0 0 1 6 (164106066822922) false = box27719_12_gram55_left := by decide +kernel

private def box27719_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram54_left 0 0 1 6 (164106066822922) true).map Grid.toRows)
private def box27719_12_gram55_right : Option (Grid 12) := box27719_12_gram55_rightRows.map Grid.ofRows
private theorem box27719_12_gram55_right_eq : splitChild? row27719Orientation.signs box27719_12_gram54_left 0 0 1 6 (164106066822922) true = box27719_12_gram55_right := by decide +kernel

private def box27719_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram55_left.bind (run row27719Orientation.signs 8 0x84b954b1b4905490b410b165b0655061))).map Grid.toRows)
private def box27719_12_gram56_run0 : Option (Grid 12) := box27719_12_gram56_run0Rows.map Grid.ofRows
private theorem box27719_12_gram56_run0_eq : (box27719_12_gram55_left.bind (run row27719Orientation.signs 8 0x84b954b1b4905490b410b165b0655061)) = box27719_12_gram56_run0 := by decide +kernel

private theorem box27719_12_gram56_run : box27719_12_gram55_left.bind (run row27719Orientation.signs 8 0x84b954b1b4905490b410b165b0655061) = box27719_12_gram56_run0 :=
  box27719_12_gram56_run0_eq

private def box27719_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram56_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27719_12_gram56_left : Option (Grid 12) := box27719_12_gram56_leftRows.map Grid.ofRows
private theorem box27719_12_gram56_left_eq : splitChild? row27719Orientation.signs box27719_12_gram56_run0 0 0 0 6 (140339654262071) false = box27719_12_gram56_left := by decide +kernel

private def box27719_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram56_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27719_12_gram56_right : Option (Grid 12) := box27719_12_gram56_rightRows.map Grid.ofRows
private theorem box27719_12_gram56_right_eq : splitChild? row27719Orientation.signs box27719_12_gram56_run0 0 0 0 6 (140339654262071) true = box27719_12_gram56_right := by decide +kernel

private def box27719_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram56_left.bind (run row27719Orientation.signs 11 0x21303210a38664b16451b4905490b061506121606310))).map Grid.toRows)
private def box27719_12_gram57_run0 : Option (Grid 12) := box27719_12_gram57_run0Rows.map Grid.ofRows
private theorem box27719_12_gram57_run0_eq : (box27719_12_gram56_left.bind (run row27719Orientation.signs 11 0x21303210a38664b16451b4905490b061506121606310)) = box27719_12_gram57_run0 := by decide +kernel

private theorem box27719_12_gram57_run : box27719_12_gram56_left.bind (run row27719Orientation.signs 11 0x21303210a38664b16451b4905490b061506121606310) = box27719_12_gram57_run0 :=
  box27719_12_gram57_run0_eq

private def box27719_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram57_run0 0 0 1 6 (141863825270063) false).map Grid.toRows)
private def box27719_12_gram57_left : Option (Grid 12) := box27719_12_gram57_leftRows.map Grid.ofRows
private theorem box27719_12_gram57_left_eq : splitChild? row27719Orientation.signs box27719_12_gram57_run0 0 0 1 6 (141863825270063) false = box27719_12_gram57_left := by decide +kernel

private def box27719_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram57_run0 0 0 1 6 (141863825270063) true).map Grid.toRows)
private def box27719_12_gram57_right : Option (Grid 12) := box27719_12_gram57_rightRows.map Grid.ofRows
private theorem box27719_12_gram57_right_eq : splitChild? row27719Orientation.signs box27719_12_gram57_run0 0 0 1 6 (141863825270063) true = box27719_12_gram57_right := by decide +kernel

private def box27719_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram57_left.bind (run row27719Orientation.signs 27 0x642042a7a46340624031642043b942a7a486a26386b184b164b14231b321b49043503250a386b16540b1b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram58_run0 : Option (Grid 12) := box27719_12_gram58_run0Rows.map Grid.ofRows
private theorem box27719_12_gram58_run0_eq : (box27719_12_gram57_left.bind (run row27719Orientation.signs 27 0x642042a7a46340624031642043b942a7a486a26386b184b164b14231b321b49043503250a386b16540b1b2615261b061506121606310)) = box27719_12_gram58_run0 := by decide +kernel

private theorem box27719_12_gram58_run : box27719_12_gram57_left.bind (run row27719Orientation.signs 27 0x642042a7a46340624031642043b942a7a486a26386b184b164b14231b321b49043503250a386b16540b1b2615261b061506121606310) = box27719_12_gram58_run0 :=
  box27719_12_gram58_run0_eq

def box27719_12_gram58 : Tree 12 := .close 27 0x642042a7a46340624031642043b942a7a486a26386b184b164b14231b321b49043503250a386b16540b1b2615261b061506121606310
private theorem box27719_12_gram58_checked : box27719_12_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram58_run (by decide +kernel)

private def box27719_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram57_right.bind (run row27719Orientation.signs 25 0x64515460642042a7a463a26364b154b140b1b0615041b4906420321042a7a386b165a463a263a65340b1b061216064106310))).map Grid.toRows)
private def box27719_12_gram59_run0 : Option (Grid 12) := box27719_12_gram59_run0Rows.map Grid.ofRows
private theorem box27719_12_gram59_run0_eq : (box27719_12_gram57_right.bind (run row27719Orientation.signs 25 0x64515460642042a7a463a26364b154b140b1b0615041b4906420321042a7a386b165a463a263a65340b1b061216064106310)) = box27719_12_gram59_run0 := by decide +kernel

private theorem box27719_12_gram59_run : box27719_12_gram57_right.bind (run row27719Orientation.signs 25 0x64515460642042a7a463a26364b154b140b1b0615041b4906420321042a7a386b165a463a263a65340b1b061216064106310) = box27719_12_gram59_run0 :=
  box27719_12_gram59_run0_eq

def box27719_12_gram59 : Tree 12 := .close 25 0x64515460642042a7a463a26364b154b140b1b0615041b4906420321042a7a386b165a463a263a65340b1b061216064106310
private theorem box27719_12_gram59_checked : box27719_12_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram59_run (by decide +kernel)

def box27719_12_gram57 : Tree 12 := .split 11 0x21303210a38664b16451b4905490b061506121606310 1 6 (141863825270063) box27719_12_gram58 box27719_12_gram59
private theorem box27719_12_gram57_checked : box27719_12_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram57_run box27719_12_gram57_left_eq box27719_12_gram57_right_eq box27719_12_gram58_checked box27719_12_gram59_checked

private theorem box27719_12_gram60_run : box27719_12_gram56_right.bind (run row27719Orientation.signs 0 0x0) = box27719_12_gram56_right :=
  run_from_zero row27719Orientation.signs 0 box27719_12_gram56_right

private def box27719_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram56_right 0 0 1 6 (141863825270063) false).map Grid.toRows)
private def box27719_12_gram60_left : Option (Grid 12) := box27719_12_gram60_leftRows.map Grid.ofRows
private theorem box27719_12_gram60_left_eq : splitChild? row27719Orientation.signs box27719_12_gram56_right 0 0 1 6 (141863825270063) false = box27719_12_gram60_left := by decide +kernel

private def box27719_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram56_right 0 0 1 6 (141863825270063) true).map Grid.toRows)
private def box27719_12_gram60_right : Option (Grid 12) := box27719_12_gram60_rightRows.map Grid.ofRows
private theorem box27719_12_gram60_right_eq : splitChild? row27719Orientation.signs box27719_12_gram56_right 0 0 1 6 (141863825270063) true = box27719_12_gram60_right := by decide +kernel

private def box27719_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram60_left.bind (run row27719Orientation.signs 21 0xb461642042a7a486a26386b184b164b142b140b1b261b4903250a386b1655261b0615061645121606310))).map Grid.toRows)
private def box27719_12_gram61_run0 : Option (Grid 12) := box27719_12_gram61_run0Rows.map Grid.ofRows
private theorem box27719_12_gram61_run0_eq : (box27719_12_gram60_left.bind (run row27719Orientation.signs 21 0xb461642042a7a486a26386b184b164b142b140b1b261b4903250a386b1655261b0615061645121606310)) = box27719_12_gram61_run0 := by decide +kernel

private theorem box27719_12_gram61_run : box27719_12_gram60_left.bind (run row27719Orientation.signs 21 0xb461642042a7a486a26386b184b164b142b140b1b261b4903250a386b1655261b0615061645121606310) = box27719_12_gram61_run0 :=
  box27719_12_gram61_run0_eq

def box27719_12_gram61 : Tree 12 := .close 21 0xb461642042a7a486a26386b184b164b142b140b1b261b4903250a386b1655261b0615061645121606310
private theorem box27719_12_gram61_checked : box27719_12_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram61_run (by decide +kernel)

private def box27719_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram60_right.bind (run row27719Orientation.signs 32 0x42a7a486a476a263a472764284b164b1b46142603250642042a7a486a386a263526386b184b164b140b1b061b4903250a386b1655261b0615061645121606310))).map Grid.toRows)
private def box27719_12_gram62_run0 : Option (Grid 12) := box27719_12_gram62_run0Rows.map Grid.ofRows
private theorem box27719_12_gram62_run0_eq : (box27719_12_gram60_right.bind (run row27719Orientation.signs 32 0x42a7a486a476a263a472764284b164b1b46142603250642042a7a486a386a263526386b184b164b140b1b061b4903250a386b1655261b0615061645121606310)) = box27719_12_gram62_run0 := by decide +kernel

private theorem box27719_12_gram62_run : box27719_12_gram60_right.bind (run row27719Orientation.signs 32 0x42a7a486a476a263a472764284b164b1b46142603250642042a7a486a386a263526386b184b164b140b1b061b4903250a386b1655261b0615061645121606310) = box27719_12_gram62_run0 :=
  box27719_12_gram62_run0_eq

def box27719_12_gram62 : Tree 12 := .close 32 0x42a7a486a476a263a472764284b164b1b46142603250642042a7a486a386a263526386b184b164b140b1b061b4903250a386b1655261b0615061645121606310
private theorem box27719_12_gram62_checked : box27719_12_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram62_run (by decide +kernel)

def box27719_12_gram60 : Tree 12 := .split 0 0x0 1 6 (141863825270063) box27719_12_gram61 box27719_12_gram62
private theorem box27719_12_gram60_checked : box27719_12_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram60_run box27719_12_gram60_left_eq box27719_12_gram60_right_eq box27719_12_gram61_checked box27719_12_gram62_checked

def box27719_12_gram56 : Tree 12 := .split 8 0x84b954b1b4905490b410b165b0655061 0 6 (140339654262071) box27719_12_gram57 box27719_12_gram60
private theorem box27719_12_gram56_checked : box27719_12_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram56_run box27719_12_gram56_left_eq box27719_12_gram56_right_eq box27719_12_gram57_checked box27719_12_gram60_checked

private def box27719_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram55_right.bind (run row27719Orientation.signs 10 0x321084b9b490213054b1b041b165b06550612160))).map Grid.toRows)
private def box27719_12_gram63_run0 : Option (Grid 12) := box27719_12_gram63_run0Rows.map Grid.ofRows
private theorem box27719_12_gram63_run0_eq : (box27719_12_gram55_right.bind (run row27719Orientation.signs 10 0x321084b9b490213054b1b041b165b06550612160)) = box27719_12_gram63_run0 := by decide +kernel

private theorem box27719_12_gram63_run : box27719_12_gram55_right.bind (run row27719Orientation.signs 10 0x321084b9b490213054b1b041b165b06550612160) = box27719_12_gram63_run0 :=
  box27719_12_gram63_run0_eq

private def box27719_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram63_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27719_12_gram63_left : Option (Grid 12) := box27719_12_gram63_leftRows.map Grid.ofRows
private theorem box27719_12_gram63_left_eq : splitChild? row27719Orientation.signs box27719_12_gram63_run0 0 0 0 6 (140339654262071) false = box27719_12_gram63_left := by decide +kernel

private def box27719_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram63_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27719_12_gram63_right : Option (Grid 12) := box27719_12_gram63_rightRows.map Grid.ofRows
private theorem box27719_12_gram63_right_eq : splitChild? row27719Orientation.signs box27719_12_gram63_run0 0 0 0 6 (140339654262071) true = box27719_12_gram63_right := by decide +kernel

private def box27719_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram63_left.bind (run row27719Orientation.signs 27 0x43212130321042a7a463a2632130632064104310321064b9a386965340b1532196504350213063203210b06552635061216021306310))).map Grid.toRows)
private def box27719_12_gram64_run0 : Option (Grid 12) := box27719_12_gram64_run0Rows.map Grid.ofRows
private theorem box27719_12_gram64_run0_eq : (box27719_12_gram63_left.bind (run row27719Orientation.signs 27 0x43212130321042a7a463a2632130632064104310321064b9a386965340b1532196504350213063203210b06552635061216021306310)) = box27719_12_gram64_run0 := by decide +kernel

private theorem box27719_12_gram64_run : box27719_12_gram63_left.bind (run row27719Orientation.signs 27 0x43212130321042a7a463a2632130632064104310321064b9a386965340b1532196504350213063203210b06552635061216021306310) = box27719_12_gram64_run0 :=
  box27719_12_gram64_run0_eq

def box27719_12_gram64 : Tree 12 := .close 27 0x43212130321042a7a463a2632130632064104310321064b9a386965340b1532196504350213063203210b06552635061216021306310
private theorem box27719_12_gram64_checked : box27719_12_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram64_run (by decide +kernel)

private def box27719_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram63_right.bind (run row27719Orientation.signs 6 0x321021303210213032102160))).map Grid.toRows)
private def box27719_12_gram65_run0 : Option (Grid 12) := box27719_12_gram65_run0Rows.map Grid.ofRows
private theorem box27719_12_gram65_run0_eq : (box27719_12_gram63_right.bind (run row27719Orientation.signs 6 0x321021303210213032102160)) = box27719_12_gram65_run0 := by decide +kernel

private theorem box27719_12_gram65_run : box27719_12_gram63_right.bind (run row27719Orientation.signs 6 0x321021303210213032102160) = box27719_12_gram65_run0 :=
  box27719_12_gram65_run0_eq

private def box27719_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram65_run0 0 0 1 6 (186348308375781) false).map Grid.toRows)
private def box27719_12_gram65_left : Option (Grid 12) := box27719_12_gram65_leftRows.map Grid.ofRows
private theorem box27719_12_gram65_left_eq : splitChild? row27719Orientation.signs box27719_12_gram65_run0 0 0 1 6 (186348308375781) false = box27719_12_gram65_left := by decide +kernel

private def box27719_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram65_run0 0 0 1 6 (186348308375781) true).map Grid.toRows)
private def box27719_12_gram65_right : Option (Grid 12) := box27719_12_gram65_rightRows.map Grid.ofRows
private theorem box27719_12_gram65_right_eq : splitChild? row27719Orientation.signs box27719_12_gram65_run0 0 0 1 6 (186348308375781) true = box27719_12_gram65_right := by decide +kernel

private def box27719_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram65_left.bind (run row27719Orientation.signs 32 0x642042a7a4868463a263a472406284b16451546042603250642042a7a463a263526364b154b140b1b0616451325064105410a386b165526340b1b06150616310))).map Grid.toRows)
private def box27719_12_gram66_run0 : Option (Grid 12) := box27719_12_gram66_run0Rows.map Grid.ofRows
private theorem box27719_12_gram66_run0_eq : (box27719_12_gram65_left.bind (run row27719Orientation.signs 32 0x642042a7a4868463a263a472406284b16451546042603250642042a7a463a263526364b154b140b1b0616451325064105410a386b165526340b1b06150616310)) = box27719_12_gram66_run0 := by decide +kernel

private theorem box27719_12_gram66_run : box27719_12_gram65_left.bind (run row27719Orientation.signs 32 0x642042a7a4868463a263a472406284b16451546042603250642042a7a463a263526364b154b140b1b0616451325064105410a386b165526340b1b06150616310) = box27719_12_gram66_run0 :=
  box27719_12_gram66_run0_eq

def box27719_12_gram66 : Tree 12 := .close 32 0x642042a7a4868463a263a472406284b16451546042603250642042a7a463a263526364b154b140b1b0616451325064105410a386b165526340b1b06150616310
private theorem box27719_12_gram66_checked : box27719_12_gram66.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram66_run (by decide +kernel)

private def box27719_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram65_right.bind (run row27719Orientation.signs 32 0x4021214042a7a463a253a4724062645142515341213064205420632043b942a7a386b365a463a2635263645153413250632043103210a386526354b140b15321b49043502130632054103210b165b0655263506121606310))).map Grid.toRows)
private def box27719_12_gram67_run0 : Option (Grid 12) := box27719_12_gram67_run0Rows.map Grid.ofRows
private theorem box27719_12_gram67_run0_eq : (box27719_12_gram65_right.bind (run row27719Orientation.signs 32 0x4021214042a7a463a253a4724062645142515341213064205420632043b942a7a386b365a463a2635263645153413250632043103210a386526354b140b15321b49043502130632054103210b165b0655263506121606310)) = box27719_12_gram67_run0 := by decide +kernel

private def box27719_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram67_run0.bind (run row27719Orientation.signs 12 0x4021214042a7a463a253a472406264514251534121306420))).map Grid.toRows)
private def box27719_12_gram67_run32 : Option (Grid 12) := box27719_12_gram67_run32Rows.map Grid.ofRows
private theorem box27719_12_gram67_run32_eq : (box27719_12_gram67_run0.bind (run row27719Orientation.signs 12 0x4021214042a7a463a253a472406264514251534121306420)) = box27719_12_gram67_run32 := by decide +kernel

private theorem box27719_12_gram67_run : box27719_12_gram65_right.bind (run row27719Orientation.signs 44 0x4021214042a7a463a253a4724062645142515341213064205420632043b942a7a386b365a463a2635263645153413250632043103210a386526354b140b15321b49043502130632054103210b165b0655263506121606310) = box27719_12_gram67_run32 :=
  run_from_eq row27719Orientation.signs 32 12 0x4021214042a7a463a253a4724062645142515341213064205420632043b942a7a386b365a463a2635263645153413250632043103210a386526354b140b15321b49043502130632054103210b165b0655263506121606310 box27719_12_gram67_run0_eq (box27719_12_gram67_run32_eq)

def box27719_12_gram67 : Tree 12 := .close 44 0x4021214042a7a463a253a4724062645142515341213064205420632043b942a7a386b365a463a2635263645153413250632043103210a386526354b140b15321b49043502130632054103210b165b0655263506121606310
private theorem box27719_12_gram67_checked : box27719_12_gram67.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram67_run (by decide +kernel)

def box27719_12_gram65 : Tree 12 := .split 6 0x321021303210213032102160 1 6 (186348308375781) box27719_12_gram66 box27719_12_gram67
private theorem box27719_12_gram65_checked : box27719_12_gram65.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram65_run box27719_12_gram65_left_eq box27719_12_gram65_right_eq box27719_12_gram66_checked box27719_12_gram67_checked

def box27719_12_gram63 : Tree 12 := .split 10 0x321084b9b490213054b1b041b165b06550612160 0 6 (140339654262071) box27719_12_gram64 box27719_12_gram65
private theorem box27719_12_gram63_checked : box27719_12_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram63_run box27719_12_gram63_left_eq box27719_12_gram63_right_eq box27719_12_gram64_checked box27719_12_gram65_checked

def box27719_12_gram55 : Tree 12 := .split 0 0x0 1 6 (164106066822922) box27719_12_gram56 box27719_12_gram63
theorem box27719_12_gram55_checked : box27719_12_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram55_run box27719_12_gram55_left_eq box27719_12_gram55_right_eq box27719_12_gram56_checked box27719_12_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
