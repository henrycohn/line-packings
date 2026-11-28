module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1657_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_9_gram1695_run0 : Option (Grid 11) := box17503_9_gram1695_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1695_run0_eq : (box17503_9_gram1657_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_9_gram1695_run0 := by decide +kernel

private theorem box17503_9_gram1695_run : box17503_9_gram1657_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_9_gram1695_run0 :=
  box17503_9_gram1695_run0_eq

private def box17503_9_gram1695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1695_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram1695_left : Option (Grid 11) := box17503_9_gram1695_leftRows.map Grid.ofRows
private theorem box17503_9_gram1695_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1695_run0 0 0 1 8 (174126806918569) false = box17503_9_gram1695_left := by decide +kernel

private def box17503_9_gram1695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1695_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram1695_right : Option (Grid 11) := box17503_9_gram1695_rightRows.map Grid.ofRows
private theorem box17503_9_gram1695_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1695_run0 0 0 1 8 (174126806918569) true = box17503_9_gram1695_right := by decide +kernel

private def box17503_9_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1695_left.bind (run row17503Orientation.signs 2 0x91a49381))).map Grid.toRows)
private def box17503_9_gram1696_run0 : Option (Grid 11) := box17503_9_gram1696_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1696_run0_eq : (box17503_9_gram1695_left.bind (run row17503Orientation.signs 2 0x91a49381)) = box17503_9_gram1696_run0 := by decide +kernel

private theorem box17503_9_gram1696_run : box17503_9_gram1695_left.bind (run row17503Orientation.signs 2 0x91a49381) = box17503_9_gram1696_run0 :=
  box17503_9_gram1696_run0_eq

private def box17503_9_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1696_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1696_left : Option (Grid 11) := box17503_9_gram1696_leftRows.map Grid.ofRows
private theorem box17503_9_gram1696_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1696_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1696_left := by decide +kernel

private def box17503_9_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1696_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1696_right : Option (Grid 11) := box17503_9_gram1696_rightRows.map Grid.ofRows
private theorem box17503_9_gram1696_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1696_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1696_right := by decide +kernel

private def box17503_9_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1696_left.bind (run row17503Orientation.signs 4 0x9381918484a19031))).map Grid.toRows)
private def box17503_9_gram1697_run0 : Option (Grid 11) := box17503_9_gram1697_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1697_run0_eq : (box17503_9_gram1696_left.bind (run row17503Orientation.signs 4 0x9381918484a19031)) = box17503_9_gram1697_run0 := by decide +kernel

private theorem box17503_9_gram1697_run : box17503_9_gram1696_left.bind (run row17503Orientation.signs 4 0x9381918484a19031) = box17503_9_gram1697_run0 :=
  box17503_9_gram1697_run0_eq

private def box17503_9_gram1697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1697_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1697_left : Option (Grid 11) := box17503_9_gram1697_leftRows.map Grid.ofRows
private theorem box17503_9_gram1697_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1697_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1697_left := by decide +kernel

private def box17503_9_gram1697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1697_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1697_right : Option (Grid 11) := box17503_9_gram1697_rightRows.map Grid.ofRows
private theorem box17503_9_gram1697_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1697_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1697_right := by decide +kernel

private def box17503_9_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1697_left.bind (run row17503Orientation.signs 8 0x93a8a9419183a25193a851a454a1a94195a851a89183a381))).map Grid.toRows)
private def box17503_9_gram1698_run0 : Option (Grid 11) := box17503_9_gram1698_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1698_run0_eq : (box17503_9_gram1697_left.bind (run row17503Orientation.signs 8 0x93a8a9419183a25193a851a454a1a94195a851a89183a381)) = box17503_9_gram1698_run0 := by decide +kernel

private def box17503_9_gram1698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1698_run0.bind (run row17503Orientation.signs 4 0x93a8a9419183a251))).map Grid.toRows)
private def box17503_9_gram1698_run8 : Option (Grid 11) := box17503_9_gram1698_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1698_run8_eq : (box17503_9_gram1698_run0.bind (run row17503Orientation.signs 4 0x93a8a9419183a251)) = box17503_9_gram1698_run8 := by decide +kernel

private theorem box17503_9_gram1698_run : box17503_9_gram1697_left.bind (run row17503Orientation.signs 12 0x93a8a9419183a25193a851a454a1a94195a851a89183a381) = box17503_9_gram1698_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a9419183a25193a851a454a1a94195a851a89183a381 box17503_9_gram1698_run0_eq (box17503_9_gram1698_run8_eq)

private def box17503_9_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1698_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1698_left : Option (Grid 11) := box17503_9_gram1698_leftRows.map Grid.ofRows
private theorem box17503_9_gram1698_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1698_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1698_left := by decide +kernel

private def box17503_9_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1698_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1698_right : Option (Grid 11) := box17503_9_gram1698_rightRows.map Grid.ofRows
private theorem box17503_9_gram1698_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1698_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1698_right := by decide +kernel

private def box17503_9_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1698_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a851a890a8a94340a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1699_run0 : Option (Grid 11) := box17503_9_gram1699_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1699_run0_eq : (box17503_9_gram1698_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a851a890a8a94340a1a3814381a0818031)) = box17503_9_gram1699_run0 := by decide +kernel

private def box17503_9_gram1699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1699_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a8))).map Grid.toRows)
private def box17503_9_gram1699_run8 : Option (Grid 11) := box17503_9_gram1699_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1699_run8_eq : (box17503_9_gram1699_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a8)) = box17503_9_gram1699_run8 := by decide +kernel

private def box17503_9_gram1699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1699_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285))).map Grid.toRows)
private def box17503_9_gram1699_run16 : Option (Grid 11) := box17503_9_gram1699_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1699_run16_eq : (box17503_9_gram1699_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285)) = box17503_9_gram1699_run16 := by decide +kernel

private def box17503_9_gram1699_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1699_run16.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a0))).map Grid.toRows)
private def box17503_9_gram1699_run24 : Option (Grid 11) := box17503_9_gram1699_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1699_run24_eq : (box17503_9_gram1699_run16.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a09580324092a84298a285905282a042a0)) = box17503_9_gram1699_run24 := by decide +kernel

private def box17503_9_gram1699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1699_run24.bind (run row17503Orientation.signs 6 0x4210409821a44293905242a0))).map Grid.toRows)
private def box17503_9_gram1699_run32 : Option (Grid 11) := box17503_9_gram1699_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1699_run32_eq : (box17503_9_gram1699_run24.bind (run row17503Orientation.signs 6 0x4210409821a44293905242a0)) = box17503_9_gram1699_run32 := by decide +kernel

private theorem box17503_9_gram1699_run : box17503_9_gram1698_left.bind (run row17503Orientation.signs 38 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a851a890a8a94340a1a3814381a0818031) = box17503_9_gram1699_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a851a890a8a94340a1a3814381a0818031 box17503_9_gram1699_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a8 box17503_9_gram1699_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285 box17503_9_gram1699_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4210409821a44293905242a09580324092a84298a285905282a042a0 box17503_9_gram1699_run24_eq (box17503_9_gram1699_run32_eq))))

def box17503_9_gram1699 : Tree 11 := .close 38 0x4210409821a44293905242a09580324092a84298a285905282a042a092a8a28582a0a285928582a050a8a285954354a14381508184a082a093a853a851a890a8a94340a1a3814381a0818031
private theorem box17503_9_gram1699_checked : box17503_9_gram1699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1698_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1699_run (by decide +kernel)

private def box17503_9_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1698_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a851a89184a94384a1a38143818031))).map Grid.toRows)
private def box17503_9_gram1700_run0 : Option (Grid 11) := box17503_9_gram1700_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1700_run0_eq : (box17503_9_gram1698_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a851a89184a94384a1a38143818031)) = box17503_9_gram1700_run0 := by decide +kernel

private def box17503_9_gram1700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1700_run0.bind (run row17503Orientation.signs 3 0x51a4918354a1))).map Grid.toRows)
private def box17503_9_gram1700_run8 : Option (Grid 11) := box17503_9_gram1700_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1700_run8_eq : (box17503_9_gram1700_run0.bind (run row17503Orientation.signs 3 0x51a4918354a1)) = box17503_9_gram1700_run8 := by decide +kernel

private theorem box17503_9_gram1700_run : box17503_9_gram1698_right.bind (run row17503Orientation.signs 11 0x51a4918354a193a851a89184a94384a1a38143818031) = box17503_9_gram1700_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a4918354a193a851a89184a94384a1a38143818031 box17503_9_gram1700_run0_eq (box17503_9_gram1700_run8_eq)

private def box17503_9_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1700_run8 0 0 1 10 (154506796209730) false).map Grid.toRows)
private def box17503_9_gram1700_left : Option (Grid 11) := box17503_9_gram1700_leftRows.map Grid.ofRows
private theorem box17503_9_gram1700_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1700_run8 0 0 1 10 (154506796209730) false = box17503_9_gram1700_left := by decide +kernel

private def box17503_9_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1700_run8 0 0 1 10 (154506796209730) true).map Grid.toRows)
private def box17503_9_gram1700_right : Option (Grid 11) := box17503_9_gram1700_rightRows.map Grid.ofRows
private theorem box17503_9_gram1700_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1700_run8 0 0 1 10 (154506796209730) true = box17503_9_gram1700_right := by decide +kernel

private def box17503_9_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1700_left.bind (run row17503Orientation.signs 8 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a4918487a384a154a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_9_gram1701_run0 : Option (Grid 11) := box17503_9_gram1701_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1701_run0_eq : (box17503_9_gram1700_left.bind (run row17503Orientation.signs 8 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a4918487a384a154a140a1a381a081a251a941)) = box17503_9_gram1701_run0 := by decide +kernel

private def box17503_9_gram1701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1701_run0.bind (run row17503Orientation.signs 8 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a49184))).map Grid.toRows)
private def box17503_9_gram1701_run8 : Option (Grid 11) := box17503_9_gram1701_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1701_run8_eq : (box17503_9_gram1701_run0.bind (run row17503Orientation.signs 8 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a49184)) = box17503_9_gram1701_run8 := by decide +kernel

private def box17503_9_gram1701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1701_run8.bind (run row17503Orientation.signs 8 0x40988094906292a8a2856072a94182a07296a2859285954354a1))).map Grid.toRows)
private def box17503_9_gram1701_run16 : Option (Grid 11) := box17503_9_gram1701_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1701_run16_eq : (box17503_9_gram1701_run8.bind (run row17503Orientation.signs 8 0x40988094906292a8a2856072a94182a07296a2859285954354a1)) = box17503_9_gram1701_run16 := by decide +kernel

private def box17503_9_gram1701_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1701_run16.bind (run row17503Orientation.signs 5 0x40988094906292a8a285))).map Grid.toRows)
private def box17503_9_gram1701_run24 : Option (Grid 11) := box17503_9_gram1701_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1701_run24_eq : (box17503_9_gram1701_run16.bind (run row17503Orientation.signs 5 0x40988094906292a8a285)) = box17503_9_gram1701_run24 := by decide +kernel

private theorem box17503_9_gram1701_run : box17503_9_gram1700_left.bind (run row17503Orientation.signs 29 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a4918487a384a154a140a1a381a081a251a941) = box17503_9_gram1701_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a4918487a384a154a140a1a381a081a251a941 box17503_9_gram1701_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a49184 box17503_9_gram1701_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x40988094906292a8a2856072a94182a07296a2859285954354a1 box17503_9_gram1701_run16_eq (box17503_9_gram1701_run24_eq)))

def box17503_9_gram1701 : Tree 11 := .close 29 0x40988094906292a8a2856072a94182a07296a2859285954354a1438182a097a853a851a870a851a4918487a384a154a140a1a381a081a251a941
private theorem box17503_9_gram1701_checked : box17503_9_gram1701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1700_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1701_run (by decide +kernel)

private def box17503_9_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1700_right.bind (run row17503Orientation.signs 8 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a851a851a4918484a154a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1702_run0 : Option (Grid 11) := box17503_9_gram1702_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1702_run0_eq : (box17503_9_gram1700_right.bind (run row17503Orientation.signs 8 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a851a851a4918484a154a140a1a381a081)) = box17503_9_gram1702_run0 := by decide +kernel

private def box17503_9_gram1702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1702_run0.bind (run row17503Orientation.signs 8 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a8))).map Grid.toRows)
private def box17503_9_gram1702_run8 : Option (Grid 11) := box17503_9_gram1702_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1702_run8_eq : (box17503_9_gram1702_run0.bind (run row17503Orientation.signs 8 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a8)) = box17503_9_gram1702_run8 := by decide +kernel

private def box17503_9_gram1702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1702_run8.bind (run row17503Orientation.signs 8 0x431040989052954191809285905282a090a8a2859285954354a1a941))).map Grid.toRows)
private def box17503_9_gram1702_run16 : Option (Grid 11) := box17503_9_gram1702_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1702_run16_eq : (box17503_9_gram1702_run8.bind (run row17503Orientation.signs 8 0x431040989052954191809285905282a090a8a2859285954354a1a941)) = box17503_9_gram1702_run16 := by decide +kernel

private def box17503_9_gram1702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1702_run16.bind (run row17503Orientation.signs 6 0x431040989052954191809285))).map Grid.toRows)
private def box17503_9_gram1702_run24 : Option (Grid 11) := box17503_9_gram1702_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1702_run24_eq : (box17503_9_gram1702_run16.bind (run row17503Orientation.signs 6 0x431040989052954191809285)) = box17503_9_gram1702_run24 := by decide +kernel

private theorem box17503_9_gram1702_run : box17503_9_gram1700_right.bind (run row17503Orientation.signs 30 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a851a851a4918484a154a140a1a381a081) = box17503_9_gram1702_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a851a851a4918484a154a140a1a381a081 box17503_9_gram1702_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a8 box17503_9_gram1702_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x431040989052954191809285905282a090a8a2859285954354a1a941 box17503_9_gram1702_run16_eq (box17503_9_gram1702_run24_eq)))

def box17503_9_gram1702 : Tree 11 := .close 30 0x431040989052954191809285905282a090a8a2859285954354a1a94182a050a851a454a143815081a25153a851a851a4918484a154a140a1a381a081
private theorem box17503_9_gram1702_checked : box17503_9_gram1702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1700_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1702_run (by decide +kernel)

def box17503_9_gram1700 : Tree 11 := .split 11 0x51a4918354a193a851a89184a94384a1a38143818031 1 10 (154506796209730) box17503_9_gram1701 box17503_9_gram1702
private theorem box17503_9_gram1700_checked : box17503_9_gram1700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1698_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1700_run box17503_9_gram1700_left_eq box17503_9_gram1700_right_eq box17503_9_gram1701_checked box17503_9_gram1702_checked

def box17503_9_gram1698 : Tree 11 := .split 12 0x93a8a9419183a25193a851a454a1a94195a851a89183a381 1 8 (161932018082701) box17503_9_gram1699 box17503_9_gram1700
private theorem box17503_9_gram1698_checked : box17503_9_gram1698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1697_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1698_run box17503_9_gram1698_left_eq box17503_9_gram1698_right_eq box17503_9_gram1699_checked box17503_9_gram1700_checked

private def box17503_9_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1697_right.bind (run row17503Orientation.signs 8 0x93a854a16571a94151a4918354a195a875a851a887a3a381))).map Grid.toRows)
private def box17503_9_gram1703_run0 : Option (Grid 11) := box17503_9_gram1703_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1703_run0_eq : (box17503_9_gram1697_right.bind (run row17503Orientation.signs 8 0x93a854a16571a94151a4918354a195a875a851a887a3a381)) = box17503_9_gram1703_run0 := by decide +kernel

private def box17503_9_gram1703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1703_run0.bind (run row17503Orientation.signs 4 0x93a854a16571a941))).map Grid.toRows)
private def box17503_9_gram1703_run8 : Option (Grid 11) := box17503_9_gram1703_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1703_run8_eq : (box17503_9_gram1703_run0.bind (run row17503Orientation.signs 4 0x93a854a16571a941)) = box17503_9_gram1703_run8 := by decide +kernel

private theorem box17503_9_gram1703_run : box17503_9_gram1697_right.bind (run row17503Orientation.signs 12 0x93a854a16571a94151a4918354a195a875a851a887a3a381) = box17503_9_gram1703_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a854a16571a94151a4918354a195a875a851a887a3a381 box17503_9_gram1703_run0_eq (box17503_9_gram1703_run8_eq)

private def box17503_9_gram1703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1703_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1703_left : Option (Grid 11) := box17503_9_gram1703_leftRows.map Grid.ofRows
private theorem box17503_9_gram1703_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1703_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1703_left := by decide +kernel

private def box17503_9_gram1703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1703_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1703_right : Option (Grid 11) := box17503_9_gram1703_rightRows.map Grid.ofRows
private theorem box17503_9_gram1703_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1703_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1703_right := by decide +kernel

private def box17503_9_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1703_left.bind (run row17503Orientation.signs 8 0x8094906292314031213060a88694918432544381425184a0645093a853a850a8a94340a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1704_run0 : Option (Grid 11) := box17503_9_gram1704_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1704_run0_eq : (box17503_9_gram1703_left.bind (run row17503Orientation.signs 8 0x8094906292314031213060a88694918432544381425184a0645093a853a850a8a94340a1a3814381a0818031)) = box17503_9_gram1704_run0 := by decide +kernel

private def box17503_9_gram1704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1704_run0.bind (run row17503Orientation.signs 8 0x8094906292314031213060a88694918432544381425184a0645093a8))).map Grid.toRows)
private def box17503_9_gram1704_run8 : Option (Grid 11) := box17503_9_gram1704_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1704_run8_eq : (box17503_9_gram1704_run0.bind (run row17503Orientation.signs 8 0x8094906292314031213060a88694918432544381425184a0645093a8)) = box17503_9_gram1704_run8 := by decide +kernel

private def box17503_9_gram1704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1704_run8.bind (run row17503Orientation.signs 6 0x8094906292314031213060a8))).map Grid.toRows)
private def box17503_9_gram1704_run16 : Option (Grid 11) := box17503_9_gram1704_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1704_run16_eq : (box17503_9_gram1704_run8.bind (run row17503Orientation.signs 6 0x8094906292314031213060a8)) = box17503_9_gram1704_run16 := by decide +kernel

private theorem box17503_9_gram1704_run : box17503_9_gram1703_left.bind (run row17503Orientation.signs 22 0x8094906292314031213060a88694918432544381425184a0645093a853a850a8a94340a1a3814381a0818031) = box17503_9_gram1704_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094906292314031213060a88694918432544381425184a0645093a853a850a8a94340a1a3814381a0818031 box17503_9_gram1704_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094906292314031213060a88694918432544381425184a0645093a8 box17503_9_gram1704_run8_eq (box17503_9_gram1704_run16_eq))

def box17503_9_gram1704 : Tree 11 := .close 22 0x8094906292314031213060a88694918432544381425184a0645093a853a850a8a94340a1a3814381a0818031
private theorem box17503_9_gram1704_checked : box17503_9_gram1704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1703_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1704_run (by decide +kernel)

private def box17503_9_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1703_right.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a84398918487a3a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1705_run0 : Option (Grid 11) := box17503_9_gram1705_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1705_run0_eq : (box17503_9_gram1703_right.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a84398918487a3a94384a1a3814381a08150818031)) = box17503_9_gram1705_run0 := by decide +kernel

private def box17503_9_gram1705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1705_run0.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a843989184))).map Grid.toRows)
private def box17503_9_gram1705_run8 : Option (Grid 11) := box17503_9_gram1705_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1705_run8_eq : (box17503_9_gram1705_run0.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a843989184)) = box17503_9_gram1705_run8 := by decide +kernel

private def box17503_9_gram1705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1705_run8.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a1657142514051))).map Grid.toRows)
private def box17503_9_gram1705_run16 : Option (Grid 11) := box17503_9_gram1705_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1705_run16_eq : (box17503_9_gram1705_run8.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a1657142514051)) = box17503_9_gram1705_run16 := by decide +kernel

private def box17503_9_gram1705_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1705_run16.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231))).map Grid.toRows)
private def box17503_9_gram1705_run24 : Option (Grid 11) := box17503_9_gram1705_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1705_run24_eq : (box17503_9_gram1705_run16.bind (run row17503Orientation.signs 8 0x80944093906260329231324093a842966394925142514051a94195419231)) = box17503_9_gram1705_run24 := by decide +kernel

private def box17503_9_gram1705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1705_run24.bind (run row17503Orientation.signs 7 0x80944093906260329231324093a8))).map Grid.toRows)
private def box17503_9_gram1705_run32 : Option (Grid 11) := box17503_9_gram1705_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1705_run32_eq : (box17503_9_gram1705_run24.bind (run row17503Orientation.signs 7 0x80944093906260329231324093a8)) = box17503_9_gram1705_run32 := by decide +kernel

private theorem box17503_9_gram1705_run : box17503_9_gram1703_right.bind (run row17503Orientation.signs 39 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a84398918487a3a94384a1a3814381a08150818031) = box17503_9_gram1705_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a84398918487a3a94384a1a3814381a08150818031 box17503_9_gram1705_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a843989184 box17503_9_gram1705_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a1657142514051 box17503_9_gram1705_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093906260329231324093a842966394925142514051a94195419231 box17503_9_gram1705_run24_eq (box17503_9_gram1705_run32_eq))))

def box17503_9_gram1705 : Tree 11 := .close 39 0x80944093906260329231324093a842966394925142514051a94195419231645021303254918354a165714251405175a893a853a851a890a850a84398918487a3a94384a1a3814381a08150818031
private theorem box17503_9_gram1705_checked : box17503_9_gram1705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1703_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1705_run (by decide +kernel)

def box17503_9_gram1703 : Tree 11 := .split 12 0x93a854a16571a94151a4918354a195a875a851a887a3a381 1 8 (161932018082701) box17503_9_gram1704 box17503_9_gram1705
private theorem box17503_9_gram1703_checked : box17503_9_gram1703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1697_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1703_run box17503_9_gram1703_left_eq box17503_9_gram1703_right_eq box17503_9_gram1704_checked box17503_9_gram1705_checked

def box17503_9_gram1697 : Tree 11 := .split 4 0x9381918484a19031 8 10 (-9903862959274) box17503_9_gram1698 box17503_9_gram1703
private theorem box17503_9_gram1697_checked : box17503_9_gram1697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1696_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1697_run box17503_9_gram1697_left_eq box17503_9_gram1697_right_eq box17503_9_gram1698_checked box17503_9_gram1703_checked

private def box17503_9_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1696_right.bind (run row17503Orientation.signs 6 0x918484a19381a371a0419031))).map Grid.toRows)
private def box17503_9_gram1706_run0 : Option (Grid 11) := box17503_9_gram1706_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1706_run0_eq : (box17503_9_gram1696_right.bind (run row17503Orientation.signs 6 0x918484a19381a371a0419031)) = box17503_9_gram1706_run0 := by decide +kernel

private theorem box17503_9_gram1706_run : box17503_9_gram1696_right.bind (run row17503Orientation.signs 6 0x918484a19381a371a0419031) = box17503_9_gram1706_run0 :=
  box17503_9_gram1706_run0_eq

private def box17503_9_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1706_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1706_left : Option (Grid 11) := box17503_9_gram1706_leftRows.map Grid.ofRows
private theorem box17503_9_gram1706_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1706_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1706_left := by decide +kernel

private def box17503_9_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1706_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1706_right : Option (Grid 11) := box17503_9_gram1706_rightRows.map Grid.ofRows
private theorem box17503_9_gram1706_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1706_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1706_right := by decide +kernel

private def box17503_9_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1706_left.bind (run row17503Orientation.signs 6 0xa25151a4918354a195a851a8))).map Grid.toRows)
private def box17503_9_gram1707_run0 : Option (Grid 11) := box17503_9_gram1707_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1707_run0_eq : (box17503_9_gram1706_left.bind (run row17503Orientation.signs 6 0xa25151a4918354a195a851a8)) = box17503_9_gram1707_run0 := by decide +kernel

private theorem box17503_9_gram1707_run : box17503_9_gram1706_left.bind (run row17503Orientation.signs 6 0xa25151a4918354a195a851a8) = box17503_9_gram1707_run0 :=
  box17503_9_gram1707_run0_eq

private def box17503_9_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1707_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1707_left : Option (Grid 11) := box17503_9_gram1707_leftRows.map Grid.ofRows
private theorem box17503_9_gram1707_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1707_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1707_left := by decide +kernel

private def box17503_9_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1707_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1707_right : Option (Grid 11) := box17503_9_gram1707_rightRows.map Grid.ofRows
private theorem box17503_9_gram1707_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1707_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1707_right := by decide +kernel

private def box17503_9_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1707_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a94395434381408182a093a853a884a1a381a081a9418031))).map Grid.toRows)
private def box17503_9_gram1708_run0 : Option (Grid 11) := box17503_9_gram1708_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1708_run0_eq : (box17503_9_gram1707_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a94395434381408182a093a853a884a1a381a081a9418031)) = box17503_9_gram1708_run0 := by decide +kernel

private def box17503_9_gram1708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1708_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a943954343814081))).map Grid.toRows)
private def box17503_9_gram1708_run8 : Option (Grid 11) := box17503_9_gram1708_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1708_run8_eq : (box17503_9_gram1708_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a943954343814081)) = box17503_9_gram1708_run8 := by decide +kernel

private def box17503_9_gram1708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1708_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1708_run16 : Option (Grid 11) := box17503_9_gram1708_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1708_run16_eq : (box17503_9_gram1708_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285)) = box17503_9_gram1708_run16 := by decide +kernel

private def box17503_9_gram1708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1708_run16.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a03240))).map Grid.toRows)
private def box17503_9_gram1708_run24 : Option (Grid 11) := box17503_9_gram1708_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1708_run24_eq : (box17503_9_gram1708_run16.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a03240)) = box17503_9_gram1708_run24 := by decide +kernel

private theorem box17503_9_gram1708_run : box17503_9_gram1707_left.bind (run row17503Orientation.signs 32 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a94395434381408182a093a853a884a1a381a081a9418031) = box17503_9_gram1708_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a94395434381408182a093a853a884a1a381a081a9418031 box17503_9_gram1708_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a943954343814081 box17503_9_gram1708_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285 box17503_9_gram1708_run16_eq (box17503_9_gram1708_run24_eq)))

def box17503_9_gram1708 : Tree 11 := .close 32 0xa210a28521a4a293429382a042a032404298a28582a042a092a8a28582a0a285928582a093a8a285a94395434381408182a093a853a884a1a381a081a9418031
private theorem box17503_9_gram1708_checked : box17503_9_gram1708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1707_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1708_run (by decide +kernel)

private def box17503_9_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1707_right.bind (run row17503Orientation.signs 8 0x93a851a454a1438151a8a3815081a9418031))).map Grid.toRows)
private def box17503_9_gram1709_run0 : Option (Grid 11) := box17503_9_gram1709_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1709_run0_eq : (box17503_9_gram1707_right.bind (run row17503Orientation.signs 8 0x93a851a454a1438151a8a3815081a9418031)) = box17503_9_gram1709_run0 := by decide +kernel

private def box17503_9_gram1709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1709_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_9_gram1709_run8 : Option (Grid 11) := box17503_9_gram1709_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1709_run8_eq : (box17503_9_gram1709_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_9_gram1709_run8 := by decide +kernel

private theorem box17503_9_gram1709_run : box17503_9_gram1707_right.bind (run row17503Orientation.signs 9 0x93a851a454a1438151a8a3815081a9418031) = box17503_9_gram1709_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a851a454a1438151a8a3815081a9418031 box17503_9_gram1709_run0_eq (box17503_9_gram1709_run8_eq)

private def box17503_9_gram1709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1709_run8 0 0 1 10 (167080964318466) false).map Grid.toRows)
private def box17503_9_gram1709_left : Option (Grid 11) := box17503_9_gram1709_leftRows.map Grid.ofRows
private theorem box17503_9_gram1709_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1709_run8 0 0 1 10 (167080964318466) false = box17503_9_gram1709_left := by decide +kernel

private def box17503_9_gram1709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1709_run8 0 0 1 10 (167080964318466) true).map Grid.toRows)
private def box17503_9_gram1709_right : Option (Grid 11) := box17503_9_gram1709_rightRows.map Grid.ofRows
private theorem box17503_9_gram1709_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1709_run8 0 0 1 10 (167080964318466) true = box17503_9_gram1709_right := by decide +kernel

private def box17503_9_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1709_left.bind (run row17503Orientation.signs 8 0x54104098509290529285954354a182a093a853a851a890a850a851a4a94384a154a1a381a081a251))).map Grid.toRows)
private def box17503_9_gram1710_run0 : Option (Grid 11) := box17503_9_gram1710_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1710_run0_eq : (box17503_9_gram1709_left.bind (run row17503Orientation.signs 8 0x54104098509290529285954354a182a093a853a851a890a850a851a4a94384a154a1a381a081a251)) = box17503_9_gram1710_run0 := by decide +kernel

private def box17503_9_gram1710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1710_run0.bind (run row17503Orientation.signs 8 0x54104098509290529285954354a182a093a853a851a890a8))).map Grid.toRows)
private def box17503_9_gram1710_run8 : Option (Grid 11) := box17503_9_gram1710_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1710_run8_eq : (box17503_9_gram1710_run0.bind (run row17503Orientation.signs 8 0x54104098509290529285954354a182a093a853a851a890a8)) = box17503_9_gram1710_run8 := by decide +kernel

private def box17503_9_gram1710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1710_run8.bind (run row17503Orientation.signs 4 0x5410409850929052))).map Grid.toRows)
private def box17503_9_gram1710_run16 : Option (Grid 11) := box17503_9_gram1710_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1710_run16_eq : (box17503_9_gram1710_run8.bind (run row17503Orientation.signs 4 0x5410409850929052)) = box17503_9_gram1710_run16 := by decide +kernel

private theorem box17503_9_gram1710_run : box17503_9_gram1709_left.bind (run row17503Orientation.signs 20 0x54104098509290529285954354a182a093a853a851a890a850a851a4a94384a154a1a381a081a251) = box17503_9_gram1710_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x54104098509290529285954354a182a093a853a851a890a850a851a4a94384a154a1a381a081a251 box17503_9_gram1710_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x54104098509290529285954354a182a093a853a851a890a8 box17503_9_gram1710_run8_eq (box17503_9_gram1710_run16_eq))

def box17503_9_gram1710 : Tree 11 := .close 20 0x54104098509290529285954354a182a093a853a851a890a850a851a4a94384a154a1a381a081a251
private theorem box17503_9_gram1710_checked : box17503_9_gram1710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1709_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1710_run (by decide +kernel)

private def box17503_9_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1709_right.bind (run row17503Orientation.signs 8 0x8094409390525081928551a4954354a182a093a853a851a890a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_9_gram1711_run0 : Option (Grid 11) := box17503_9_gram1711_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1711_run0_eq : (box17503_9_gram1709_right.bind (run row17503Orientation.signs 8 0x8094409390525081928551a4954354a182a093a853a851a890a850a851a4a94384a154a140a1a381a081a251)) = box17503_9_gram1711_run0 := by decide +kernel

private def box17503_9_gram1711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1711_run0.bind (run row17503Orientation.signs 8 0x8094409390525081928551a4954354a182a093a853a851a890a850a8))).map Grid.toRows)
private def box17503_9_gram1711_run8 : Option (Grid 11) := box17503_9_gram1711_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1711_run8_eq : (box17503_9_gram1711_run0.bind (run row17503Orientation.signs 8 0x8094409390525081928551a4954354a182a093a853a851a890a850a8)) = box17503_9_gram1711_run8 := by decide +kernel

private def box17503_9_gram1711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1711_run8.bind (run row17503Orientation.signs 6 0x8094409390525081928551a4))).map Grid.toRows)
private def box17503_9_gram1711_run16 : Option (Grid 11) := box17503_9_gram1711_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1711_run16_eq : (box17503_9_gram1711_run8.bind (run row17503Orientation.signs 6 0x8094409390525081928551a4)) = box17503_9_gram1711_run16 := by decide +kernel

private theorem box17503_9_gram1711_run : box17503_9_gram1709_right.bind (run row17503Orientation.signs 22 0x8094409390525081928551a4954354a182a093a853a851a890a850a851a4a94384a154a140a1a381a081a251) = box17503_9_gram1711_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094409390525081928551a4954354a182a093a853a851a890a850a851a4a94384a154a140a1a381a081a251 box17503_9_gram1711_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094409390525081928551a4954354a182a093a853a851a890a850a8 box17503_9_gram1711_run8_eq (box17503_9_gram1711_run16_eq))

def box17503_9_gram1711 : Tree 11 := .close 22 0x8094409390525081928551a4954354a182a093a853a851a890a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_9_gram1711_checked : box17503_9_gram1711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1709_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1711_run (by decide +kernel)

def box17503_9_gram1709 : Tree 11 := .split 9 0x93a851a454a1438151a8a3815081a9418031 1 10 (167080964318466) box17503_9_gram1710 box17503_9_gram1711
private theorem box17503_9_gram1709_checked : box17503_9_gram1709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1707_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1709_run box17503_9_gram1709_left_eq box17503_9_gram1709_right_eq box17503_9_gram1710_checked box17503_9_gram1711_checked

def box17503_9_gram1707 : Tree 11 := .split 6 0xa25151a4918354a195a851a8 1 8 (161932018082701) box17503_9_gram1708 box17503_9_gram1709
private theorem box17503_9_gram1707_checked : box17503_9_gram1707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1706_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1707_run box17503_9_gram1707_left_eq box17503_9_gram1707_right_eq box17503_9_gram1708_checked box17503_9_gram1709_checked

private def box17503_9_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1706_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a94151a454a195a851a8a2859184918384a1))).map Grid.toRows)
private def box17503_9_gram1712_run0 : Option (Grid 11) := box17503_9_gram1712_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1712_run0_eq : (box17503_9_gram1706_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a94151a454a195a851a8a2859184918384a1)) = box17503_9_gram1712_run0 := by decide +kernel

private def box17503_9_gram1712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1712_run0.bind (run row17503Orientation.signs 4 0x93a851a454a1a941))).map Grid.toRows)
private def box17503_9_gram1712_run8 : Option (Grid 11) := box17503_9_gram1712_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1712_run8_eq : (box17503_9_gram1712_run0.bind (run row17503Orientation.signs 4 0x93a851a454a1a941)) = box17503_9_gram1712_run8 := by decide +kernel

private theorem box17503_9_gram1712_run : box17503_9_gram1706_right.bind (run row17503Orientation.signs 12 0x93a851a454a1a94151a454a195a851a8a2859184918384a1) = box17503_9_gram1712_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a851a454a1a94151a454a195a851a8a2859184918384a1 box17503_9_gram1712_run0_eq (box17503_9_gram1712_run8_eq)

private def box17503_9_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1712_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1712_left : Option (Grid 11) := box17503_9_gram1712_leftRows.map Grid.ofRows
private theorem box17503_9_gram1712_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1712_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1712_left := by decide +kernel

private def box17503_9_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1712_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1712_right : Option (Grid 11) := box17503_9_gram1712_rightRows.map Grid.ofRows
private theorem box17503_9_gram1712_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1712_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1712_right := by decide +kernel

private def box17503_9_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1712_left.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3a94384a1a3814381a0815081a2518031))).map Grid.toRows)
private def box17503_9_gram1713_run0 : Option (Grid 11) := box17503_9_gram1713_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1713_run0_eq : (box17503_9_gram1712_left.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3a94384a1a3814381a0815081a2518031)) = box17503_9_gram1713_run0 := by decide +kernel

private def box17503_9_gram1713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1713_run0.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3))).map Grid.toRows)
private def box17503_9_gram1713_run8 : Option (Grid 11) := box17503_9_gram1713_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1713_run8_eq : (box17503_9_gram1713_run0.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3)) = box17503_9_gram1713_run8 := by decide +kernel

private def box17503_9_gram1713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1713_run8.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130328554a143816571))).map Grid.toRows)
private def box17503_9_gram1713_run16 : Option (Grid 11) := box17503_9_gram1713_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1713_run16_eq : (box17503_9_gram1713_run8.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130328554a143816571)) = box17503_9_gram1713_run16 := by decide +kernel

private def box17503_9_gram1713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1713_run16.bind (run row17503Orientation.signs 7 0x8094906260329231213032106394))).map Grid.toRows)
private def box17503_9_gram1713_run24 : Option (Grid 11) := box17503_9_gram1713_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1713_run24_eq : (box17503_9_gram1713_run16.bind (run row17503Orientation.signs 7 0x8094906260329231213032106394)) = box17503_9_gram1713_run24 := by decide +kernel

private theorem box17503_9_gram1713_run : box17503_9_gram1712_left.bind (run row17503Orientation.signs 31 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3a94384a1a3814381a0815081a2518031) = box17503_9_gram1713_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3a94384a1a3814381a0815081a2518031 box17503_9_gram1713_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3 box17503_9_gram1713_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094906260329231213032106394219332a064502130328554a143816571 box17503_9_gram1713_run16_eq (box17503_9_gram1713_run24_eq)))

def box17503_9_gram1713 : Tree 11 := .close 31 0x8094906260329231213032106394219332a064502130328554a143816571405182a075a893a853a850a8918487a3a94384a1a3814381a0815081a2518031
private theorem box17503_9_gram1713_checked : box17503_9_gram1713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1712_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1713_run (by decide +kernel)

private def box17503_9_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1712_right.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8a94384a1a3814381a0815081a2518031))).map Grid.toRows)
private def box17503_9_gram1714_run0 : Option (Grid 11) := box17503_9_gram1714_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1714_run0_eq : (box17503_9_gram1712_right.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8a94384a1a3814381a0815081a2518031)) = box17503_9_gram1714_run0 := by decide +kernel

private def box17503_9_gram1714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1714_run0.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8))).map Grid.toRows)
private def box17503_9_gram1714_run8 : Option (Grid 11) := box17503_9_gram1714_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1714_run8_eq : (box17503_9_gram1714_run0.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8)) = box17503_9_gram1714_run8 := by decide +kernel

private def box17503_9_gram1714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1714_run8.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a8928551a49183954354a15381))).map Grid.toRows)
private def box17503_9_gram1714_run16 : Option (Grid 11) := box17503_9_gram1714_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1714_run16_eq : (box17503_9_gram1714_run8.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a8928551a49183954354a15381)) = box17503_9_gram1714_run16 := by decide +kernel

private def box17503_9_gram1714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1714_run16.bind (run row17503Orientation.signs 6 0xa84084104098905250814051))).map Grid.toRows)
private def box17503_9_gram1714_run24 : Option (Grid 11) := box17503_9_gram1714_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1714_run24_eq : (box17503_9_gram1714_run16.bind (run row17503Orientation.signs 6 0xa84084104098905250814051)) = box17503_9_gram1714_run24 := by decide +kernel

private theorem box17503_9_gram1714_run : box17503_9_gram1712_right.bind (run row17503Orientation.signs 30 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8a94384a1a3814381a0815081a2518031) = box17503_9_gram1714_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8a94384a1a3814381a0815081a2518031 box17503_9_gram1714_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8 box17503_9_gram1714_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa84084104098905250814051954192a8928551a49183954354a15381 box17503_9_gram1714_run16_eq (box17503_9_gram1714_run24_eq)))

def box17503_9_gram1714 : Tree 11 := .close 30 0xa84084104098905250814051954192a8928551a49183954354a15381a25182a0215093a891a851a890a850a8a94384a1a3814381a0815081a2518031
private theorem box17503_9_gram1714_checked : box17503_9_gram1714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1712_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1714_run (by decide +kernel)

def box17503_9_gram1712 : Tree 11 := .split 12 0x93a851a454a1a94151a454a195a851a8a2859184918384a1 1 8 (161932018082701) box17503_9_gram1713 box17503_9_gram1714
private theorem box17503_9_gram1712_checked : box17503_9_gram1712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1706_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1712_run box17503_9_gram1712_left_eq box17503_9_gram1712_right_eq box17503_9_gram1713_checked box17503_9_gram1714_checked

def box17503_9_gram1706 : Tree 11 := .split 6 0x918484a19381a371a0419031 8 10 (-9903862959274) box17503_9_gram1707 box17503_9_gram1712
private theorem box17503_9_gram1706_checked : box17503_9_gram1706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1696_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1706_run box17503_9_gram1706_left_eq box17503_9_gram1706_right_eq box17503_9_gram1707_checked box17503_9_gram1712_checked

def box17503_9_gram1696 : Tree 11 := .split 2 0x91a49381 1 10 (160793880264098) box17503_9_gram1697 box17503_9_gram1706
private theorem box17503_9_gram1696_checked : box17503_9_gram1696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1695_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1696_run box17503_9_gram1696_left_eq box17503_9_gram1696_right_eq box17503_9_gram1697_checked box17503_9_gram1706_checked

private def box17503_9_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1695_right.bind (run row17503Orientation.signs 8 0x9381438184a591a454a1a94151a891838031))).map Grid.toRows)
private def box17503_9_gram1715_run0 : Option (Grid 11) := box17503_9_gram1715_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1715_run0_eq : (box17503_9_gram1695_right.bind (run row17503Orientation.signs 8 0x9381438184a591a454a1a94151a891838031)) = box17503_9_gram1715_run0 := by decide +kernel

private def box17503_9_gram1715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1715_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_9_gram1715_run8 : Option (Grid 11) := box17503_9_gram1715_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1715_run8_eq : (box17503_9_gram1715_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_9_gram1715_run8 := by decide +kernel

private theorem box17503_9_gram1715_run : box17503_9_gram1695_right.bind (run row17503Orientation.signs 9 0x9381438184a591a454a1a94151a891838031) = box17503_9_gram1715_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9381438184a591a454a1a94151a891838031 box17503_9_gram1715_run0_eq (box17503_9_gram1715_run8_eq)

private def box17503_9_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1715_run8 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1715_left : Option (Grid 11) := box17503_9_gram1715_leftRows.map Grid.ofRows
private theorem box17503_9_gram1715_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1715_run8 0 0 1 10 (160793880264098) false = box17503_9_gram1715_left := by decide +kernel

private def box17503_9_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1715_run8 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1715_right : Option (Grid 11) := box17503_9_gram1715_rightRows.map Grid.ofRows
private theorem box17503_9_gram1715_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1715_run8 0 0 1 10 (160793880264098) true = box17503_9_gram1715_right := by decide +kernel

private def box17503_9_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1715_left.bind (run row17503Orientation.signs 4 0x51a4918354a1a371))).map Grid.toRows)
private def box17503_9_gram1716_run0 : Option (Grid 11) := box17503_9_gram1716_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1716_run0_eq : (box17503_9_gram1715_left.bind (run row17503Orientation.signs 4 0x51a4918354a1a371)) = box17503_9_gram1716_run0 := by decide +kernel

private theorem box17503_9_gram1716_run : box17503_9_gram1715_left.bind (run row17503Orientation.signs 4 0x51a4918354a1a371) = box17503_9_gram1716_run0 :=
  box17503_9_gram1716_run0_eq

private def box17503_9_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1716_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1716_left : Option (Grid 11) := box17503_9_gram1716_leftRows.map Grid.ofRows
private theorem box17503_9_gram1716_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1716_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1716_left := by decide +kernel

private def box17503_9_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1716_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1716_right : Option (Grid 11) := box17503_9_gram1716_rightRows.map Grid.ofRows
private theorem box17503_9_gram1716_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1716_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1716_right := by decide +kernel

private def box17503_9_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1716_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a941918393a8a94151a454a195a851a8a28591a4))).map Grid.toRows)
private def box17503_9_gram1717_run0 : Option (Grid 11) := box17503_9_gram1717_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1717_run0_eq : (box17503_9_gram1716_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a941918393a8a94151a454a195a851a8a28591a4)) = box17503_9_gram1717_run0 := by decide +kernel

private def box17503_9_gram1717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1717_run0.bind (run row17503Orientation.signs 7 0x93a8a94191a4918393a8a9419183))).map Grid.toRows)
private def box17503_9_gram1717_run8 : Option (Grid 11) := box17503_9_gram1717_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1717_run8_eq : (box17503_9_gram1717_run0.bind (run row17503Orientation.signs 7 0x93a8a94191a4918393a8a9419183)) = box17503_9_gram1717_run8 := by decide +kernel

private theorem box17503_9_gram1717_run : box17503_9_gram1716_left.bind (run row17503Orientation.signs 15 0x93a8a94191a4918393a8a941918393a8a94151a454a195a851a8a28591a4) = box17503_9_gram1717_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a94191a4918393a8a941918393a8a94151a454a195a851a8a28591a4 box17503_9_gram1717_run0_eq (box17503_9_gram1717_run8_eq)

private def box17503_9_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1717_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1717_left : Option (Grid 11) := box17503_9_gram1717_leftRows.map Grid.ofRows
private theorem box17503_9_gram1717_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1717_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1717_left := by decide +kernel

private def box17503_9_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1717_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1717_right : Option (Grid 11) := box17503_9_gram1717_rightRows.map Grid.ofRows
private theorem box17503_9_gram1717_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1717_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1717_right := by decide +kernel

private def box17503_9_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1717_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a89184a94384a1a3814381a08190318031))).map Grid.toRows)
private def box17503_9_gram1718_run0 : Option (Grid 11) := box17503_9_gram1718_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1718_run0_eq : (box17503_9_gram1717_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a89184a94384a1a3814381a08190318031)) = box17503_9_gram1718_run0 := by decide +kernel

private def box17503_9_gram1718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1718_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a8))).map Grid.toRows)
private def box17503_9_gram1718_run8 : Option (Grid 11) := box17503_9_gram1718_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1718_run8_eq : (box17503_9_gram1718_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a8)) = box17503_9_gram1718_run8 := by decide +kernel

private def box17503_9_gram1718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1718_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_9_gram1718_run16 : Option (Grid 11) := box17503_9_gram1718_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1718_run16_eq : (box17503_9_gram1718_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_9_gram1718_run16 := by decide +kernel

private def box17503_9_gram1718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1718_run16.bind (run row17503Orientation.signs 4 0x93a891a89183a941))).map Grid.toRows)
private def box17503_9_gram1718_run24 : Option (Grid 11) := box17503_9_gram1718_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1718_run24_eq : (box17503_9_gram1718_run16.bind (run row17503Orientation.signs 4 0x93a891a89183a941)) = box17503_9_gram1718_run24 := by decide +kernel

private theorem box17503_9_gram1718_run : box17503_9_gram1717_left.bind (run row17503Orientation.signs 28 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a89184a94384a1a3814381a08190318031) = box17503_9_gram1718_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a89184a94384a1a3814381a08190318031 box17503_9_gram1718_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a8 box17503_9_gram1718_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a89183a94193a891a89183a94193a891a89183a941 box17503_9_gram1718_run16_eq (box17503_9_gram1718_run24_eq)))

private def box17503_9_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1718_run24 0 0 1 10 (154506796209730) false).map Grid.toRows)
private def box17503_9_gram1718_left : Option (Grid 11) := box17503_9_gram1718_leftRows.map Grid.ofRows
private theorem box17503_9_gram1718_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1718_run24 0 0 1 10 (154506796209730) false = box17503_9_gram1718_left := by decide +kernel

private def box17503_9_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1718_run24 0 0 1 10 (154506796209730) true).map Grid.toRows)
private def box17503_9_gram1718_right : Option (Grid 11) := box17503_9_gram1718_rightRows.map Grid.ofRows
private theorem box17503_9_gram1718_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1718_run24 0 0 1 10 (154506796209730) true = box17503_9_gram1718_right := by decide +kernel

private def box17503_9_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1718_left.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4918384a154a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_9_gram1719_run0 : Option (Grid 11) := box17503_9_gram1719_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1719_run0_eq : (box17503_9_gram1718_left.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4918384a154a140a1a381a081a251a941)) = box17503_9_gram1719_run0 := by decide +kernel

private def box17503_9_gram1719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1719_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4))).map Grid.toRows)
private def box17503_9_gram1719_run8 : Option (Grid 11) := box17503_9_gram1719_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1719_run8_eq : (box17503_9_gram1719_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4)) = box17503_9_gram1719_run8 := by decide +kernel

private def box17503_9_gram1719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1719_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941))).map Grid.toRows)
private def box17503_9_gram1719_run16 : Option (Grid 11) := box17503_9_gram1719_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1719_run16_eq : (box17503_9_gram1719_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941)) = box17503_9_gram1719_run16 := by decide +kernel

private def box17503_9_gram1719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1719_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a8))).map Grid.toRows)
private def box17503_9_gram1719_run24 : Option (Grid 11) := box17503_9_gram1719_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1719_run24_eq : (box17503_9_gram1719_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a8)) = box17503_9_gram1719_run24 := by decide +kernel

private def box17503_9_gram1719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1719_run24.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a09840989285849350929052))).map Grid.toRows)
private def box17503_9_gram1719_run32 : Option (Grid 11) := box17503_9_gram1719_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1719_run32_eq : (box17503_9_gram1719_run24.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a890a850a8a09840989285849350929052)) = box17503_9_gram1719_run32 := by decide +kernel

private def box17503_9_gram1719_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1719_run32.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a8))).map Grid.toRows)
private def box17503_9_gram1719_run40 : Option (Grid 11) := box17503_9_gram1719_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1719_run40_eq : (box17503_9_gram1719_run32.bind (run row17503Orientation.signs 8 0xa932a251a941a34132902150914051409130431093a891a8)) = box17503_9_gram1719_run40 := by decide +kernel

private def box17503_9_gram1719_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1719_run40.bind (run row17503Orientation.signs 4 0xa932a251a941a341))).map Grid.toRows)
private def box17503_9_gram1719_run48 : Option (Grid 11) := box17503_9_gram1719_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1719_run48_eq : (box17503_9_gram1719_run40.bind (run row17503Orientation.signs 4 0xa932a251a941a341)) = box17503_9_gram1719_run48 := by decide +kernel

private theorem box17503_9_gram1719_run : box17503_9_gram1718_left.bind (run row17503Orientation.signs 52 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4918384a154a140a1a381a081a251a941) = box17503_9_gram1719_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4918384a154a140a1a381a081a251a941 box17503_9_gram1719_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4 box17503_9_gram1719_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941 box17503_9_gram1719_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a8 box17503_9_gram1719_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a251a941a34132902150914051409130431093a891a890a850a8a09840989285849350929052 box17503_9_gram1719_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a251a941a34132902150914051409130431093a891a8 box17503_9_gram1719_run40_eq (box17503_9_gram1719_run48_eq))))))

def box17503_9_gram1719 : Tree 11 := .close 52 0xa932a251a941a34132902150914051409130431093a891a890a850a8a0984098928584935092905254a143815081a941954182a093a891a890a8928551a48493918354a1a251a941954182a093a891a851a850a8439851a4918384a154a140a1a381a081a251a941
private theorem box17503_9_gram1719_checked : box17503_9_gram1719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1718_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1719_run (by decide +kernel)

private def box17503_9_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1718_right.bind (run row17503Orientation.signs 8 0x905250a19541a04191804098905254a15081954191a851a890a850a8928551a484a154a1a9419541))).map Grid.toRows)
private def box17503_9_gram1720_run0 : Option (Grid 11) := box17503_9_gram1720_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1720_run0_eq : (box17503_9_gram1718_right.bind (run row17503Orientation.signs 8 0x905250a19541a04191804098905254a15081954191a851a890a850a8928551a484a154a1a9419541)) = box17503_9_gram1720_run0 := by decide +kernel

private def box17503_9_gram1720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1720_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04191804098905254a15081954191a851a8))).map Grid.toRows)
private def box17503_9_gram1720_run8 : Option (Grid 11) := box17503_9_gram1720_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1720_run8_eq : (box17503_9_gram1720_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04191804098905254a15081954191a851a8)) = box17503_9_gram1720_run8 := by decide +kernel

private def box17503_9_gram1720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1720_run8.bind (run row17503Orientation.signs 4 0x905250a19541a041))).map Grid.toRows)
private def box17503_9_gram1720_run16 : Option (Grid 11) := box17503_9_gram1720_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1720_run16_eq : (box17503_9_gram1720_run8.bind (run row17503Orientation.signs 4 0x905250a19541a041)) = box17503_9_gram1720_run16 := by decide +kernel

private theorem box17503_9_gram1720_run : box17503_9_gram1718_right.bind (run row17503Orientation.signs 20 0x905250a19541a04191804098905254a15081954191a851a890a850a8928551a484a154a1a9419541) = box17503_9_gram1720_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905250a19541a04191804098905254a15081954191a851a890a850a8928551a484a154a1a9419541 box17503_9_gram1720_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905250a19541a04191804098905254a15081954191a851a8 box17503_9_gram1720_run8_eq (box17503_9_gram1720_run16_eq))

def box17503_9_gram1720 : Tree 11 := .close 20 0x905250a19541a04191804098905254a15081954191a851a890a850a8928551a484a154a1a9419541
private theorem box17503_9_gram1720_checked : box17503_9_gram1720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1718_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1720_run (by decide +kernel)

def box17503_9_gram1718 : Tree 11 := .split 28 0x93a891a89183a94193a891a89183a94193a891a89183a94182a093a891a8a251a941918393a851a89184a94384a1a3814381a08190318031 1 10 (154506796209730) box17503_9_gram1719 box17503_9_gram1720
private theorem box17503_9_gram1718_checked : box17503_9_gram1718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1717_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1718_run box17503_9_gram1718_left_eq box17503_9_gram1718_right_eq box17503_9_gram1719_checked box17503_9_gram1720_checked

private def box17503_9_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1717_right.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_9_gram1721_run0 : Option (Grid 11) := box17503_9_gram1721_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1721_run0_eq : (box17503_9_gram1717_right.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031)) = box17503_9_gram1721_run0 := by decide +kernel

private def box17503_9_gram1721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1721_run0.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a943))).map Grid.toRows)
private def box17503_9_gram1721_run8 : Option (Grid 11) := box17503_9_gram1721_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1721_run8_eq : (box17503_9_gram1721_run0.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a943)) = box17503_9_gram1721_run8 := by decide +kernel

private def box17503_9_gram1721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1721_run8.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a9419541))).map Grid.toRows)
private def box17503_9_gram1721_run16 : Option (Grid 11) := box17503_9_gram1721_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1721_run16_eq : (box17503_9_gram1721_run8.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a9419541)) = box17503_9_gram1721_run16 := by decide +kernel

private def box17503_9_gram1721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1721_run16.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8))).map Grid.toRows)
private def box17503_9_gram1721_run24 : Option (Grid 11) := box17503_9_gram1721_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1721_run24_eq : (box17503_9_gram1721_run16.bind (run row17503Orientation.signs 8 0x90844093905240a1438192519541a041504184909180913093a892a890a8)) = box17503_9_gram1721_run24 := by decide +kernel

private def box17503_9_gram1721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1721_run24.bind (run row17503Orientation.signs 7 0x90844093905240a1438192519541))).map Grid.toRows)
private def box17503_9_gram1721_run32 : Option (Grid 11) := box17503_9_gram1721_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1721_run32_eq : (box17503_9_gram1721_run24.bind (run row17503Orientation.signs 7 0x90844093905240a1438192519541)) = box17503_9_gram1721_run32 := by decide +kernel

private theorem box17503_9_gram1721_run : box17503_9_gram1717_right.bind (run row17503Orientation.signs 39 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031) = box17503_9_gram1721_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031 box17503_9_gram1721_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a943 box17503_9_gram1721_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a9419541 box17503_9_gram1721_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x90844093905240a1438192519541a041504184909180913093a892a890a8 box17503_9_gram1721_run24_eq (box17503_9_gram1721_run32_eq))))

def box17503_9_gram1721 : Tree 11 := .close 39 0x90844093905240a1438192519541a041504184909180913093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031
private theorem box17503_9_gram1721_checked : box17503_9_gram1721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1717_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1721_run (by decide +kernel)

def box17503_9_gram1717 : Tree 11 := .split 15 0x93a8a94191a4918393a8a941918393a8a94151a454a195a851a8a28591a4 1 8 (186321595754437) box17503_9_gram1718 box17503_9_gram1721
private theorem box17503_9_gram1717_checked : box17503_9_gram1717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1716_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1717_run box17503_9_gram1717_left_eq box17503_9_gram1717_right_eq box17503_9_gram1718_checked box17503_9_gram1721_checked

private def box17503_9_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1716_right.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a1657195a875a893a853a851a891a4a9419031))).map Grid.toRows)
private def box17503_9_gram1722_run0 : Option (Grid 11) := box17503_9_gram1722_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1722_run0_eq : (box17503_9_gram1716_right.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a1657195a875a893a853a851a891a4a9419031)) = box17503_9_gram1722_run0 := by decide +kernel

private def box17503_9_gram1722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1722_run0.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a16571))).map Grid.toRows)
private def box17503_9_gram1722_run8 : Option (Grid 11) := box17503_9_gram1722_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1722_run8_eq : (box17503_9_gram1722_run0.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a16571)) = box17503_9_gram1722_run8 := by decide +kernel

private def box17503_9_gram1722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1722_run8.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a15081))).map Grid.toRows)
private def box17503_9_gram1722_run16 : Option (Grid 11) := box17503_9_gram1722_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1722_run16_eq : (box17503_9_gram1722_run8.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a15081)) = box17503_9_gram1722_run16 := by decide +kernel

private def box17503_9_gram1722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1722_run16.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251))).map Grid.toRows)
private def box17503_9_gram1722_run24 : Option (Grid 11) := box17503_9_gram1722_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1722_run24_eq : (box17503_9_gram1722_run16.bind (run row17503Orientation.signs 8 0x80949062405160545092905290a884a59285a9419541503182a59183a251)) = box17503_9_gram1722_run24 := by decide +kernel

private def box17503_9_gram1722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1722_run24.bind (run row17503Orientation.signs 7 0x80949062405160545092905290a8))).map Grid.toRows)
private def box17503_9_gram1722_run32 : Option (Grid 11) := box17503_9_gram1722_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1722_run32_eq : (box17503_9_gram1722_run24.bind (run row17503Orientation.signs 7 0x80949062405160545092905290a8)) = box17503_9_gram1722_run32 := by decide +kernel

private theorem box17503_9_gram1722_run : box17503_9_gram1716_right.bind (run row17503Orientation.signs 39 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a1657195a875a893a853a851a891a4a9419031) = box17503_9_gram1722_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a1657195a875a893a853a851a891a4a9419031 box17503_9_gram1722_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a16571 box17503_9_gram1722_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a15081 box17503_9_gram1722_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x80949062405160545092905290a884a59285a9419541503182a59183a251 box17503_9_gram1722_run24_eq (box17503_9_gram1722_run32_eq))))

def box17503_9_gram1722 : Tree 11 := .close 39 0x80949062405160545092905290a884a59285a9419541503182a59183a251a051213093a891a451a4325454a1508142514051a941503151a4918354a1657195a875a893a853a851a891a4a9419031
private theorem box17503_9_gram1722_checked : box17503_9_gram1722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1716_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1722_run (by decide +kernel)

def box17503_9_gram1716 : Tree 11 := .split 4 0x51a4918354a1a371 8 10 (-9903862959274) box17503_9_gram1717 box17503_9_gram1722
private theorem box17503_9_gram1716_checked : box17503_9_gram1716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1715_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1716_run box17503_9_gram1716_left_eq box17503_9_gram1716_right_eq box17503_9_gram1717_checked box17503_9_gram1722_checked

private def box17503_9_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1715_right.bind (run row17503Orientation.signs 8 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a454a1a94151a891a451a49183a371a941))).map Grid.toRows)
private def box17503_9_gram1723_run0 : Option (Grid 11) := box17503_9_gram1723_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1723_run0_eq : (box17503_9_gram1715_right.bind (run row17503Orientation.signs 8 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a454a1a94151a891a451a49183a371a941)) = box17503_9_gram1723_run0 := by decide +kernel

private def box17503_9_gram1723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1723_run0.bind (run row17503Orientation.signs 8 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a4))).map Grid.toRows)
private def box17503_9_gram1723_run8 : Option (Grid 11) := box17503_9_gram1723_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1723_run8_eq : (box17503_9_gram1723_run0.bind (run row17503Orientation.signs 8 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a4)) = box17503_9_gram1723_run8 := by decide +kernel

private def box17503_9_gram1723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1723_run8.bind (run row17503Orientation.signs 8 0x93a85081a94191a451a4918354a1a94193a891a451a4))).map Grid.toRows)
private def box17503_9_gram1723_run16 : Option (Grid 11) := box17503_9_gram1723_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1723_run16_eq : (box17503_9_gram1723_run8.bind (run row17503Orientation.signs 8 0x93a85081a94191a451a4918354a1a94193a891a451a4)) = box17503_9_gram1723_run16 := by decide +kernel

private def box17503_9_gram1723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1723_run16.bind (run row17503Orientation.signs 3 0x93a85081a941))).map Grid.toRows)
private def box17503_9_gram1723_run24 : Option (Grid 11) := box17503_9_gram1723_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1723_run24_eq : (box17503_9_gram1723_run16.bind (run row17503Orientation.signs 3 0x93a85081a941)) = box17503_9_gram1723_run24 := by decide +kernel

private theorem box17503_9_gram1723_run : box17503_9_gram1715_right.bind (run row17503Orientation.signs 27 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a454a1a94151a891a451a49183a371a941) = box17503_9_gram1723_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a454a1a94151a891a451a49183a371a941 box17503_9_gram1723_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a4 box17503_9_gram1723_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x93a85081a94191a451a4918354a1a94193a891a451a4 box17503_9_gram1723_run16_eq (box17503_9_gram1723_run24_eq)))

private def box17503_9_gram1723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1723_run24 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1723_left : Option (Grid 11) := box17503_9_gram1723_leftRows.map Grid.ofRows
private theorem box17503_9_gram1723_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1723_run24 0 0 8 10 (-9903862959274) false = box17503_9_gram1723_left := by decide +kernel

private def box17503_9_gram1723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1723_run24 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1723_right : Option (Grid 11) := box17503_9_gram1723_rightRows.map Grid.ofRows
private theorem box17503_9_gram1723_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1723_run24 0 0 8 10 (-9903862959274) true = box17503_9_gram1723_right := by decide +kernel

private def box17503_9_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1723_left.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a9419031503195a893a853a851a891a49183))).map Grid.toRows)
private def box17503_9_gram1724_run0 : Option (Grid 11) := box17503_9_gram1724_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run0_eq : (box17503_9_gram1723_left.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a9419031503195a893a853a851a891a49183)) = box17503_9_gram1724_run0 := by decide +kernel

private def box17503_9_gram1724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a941))).map Grid.toRows)
private def box17503_9_gram1724_run8 : Option (Grid 11) := box17503_9_gram1724_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run8_eq : (box17503_9_gram1724_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a941)) = box17503_9_gram1724_run8 := by decide +kernel

private def box17503_9_gram1724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a941))).map Grid.toRows)
private def box17503_9_gram1724_run16 : Option (Grid 11) := box17503_9_gram1724_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run16_eq : (box17503_9_gram1724_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a941)) = box17503_9_gram1724_run16 := by decide +kernel

private def box17503_9_gram1724_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a8))).map Grid.toRows)
private def box17503_9_gram1724_run24 : Option (Grid 11) := box17503_9_gram1724_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run24_eq : (box17503_9_gram1724_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a8)) = box17503_9_gram1724_run24 := by decide +kernel

private def box17503_9_gram1724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4))).map Grid.toRows)
private def box17503_9_gram1724_run32 : Option (Grid 11) := box17503_9_gram1724_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run32_eq : (box17503_9_gram1724_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4)) = box17503_9_gram1724_run32 := by decide +kernel

private def box17503_9_gram1724_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run32.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a941))).map Grid.toRows)
private def box17503_9_gram1724_run40 : Option (Grid 11) := box17503_9_gram1724_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run40_eq : (box17503_9_gram1724_run32.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a941)) = box17503_9_gram1724_run40 := by decide +kernel

private def box17503_9_gram1724_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run40.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a59285))).map Grid.toRows)
private def box17503_9_gram1724_run48 : Option (Grid 11) := box17503_9_gram1724_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run48_eq : (box17503_9_gram1724_run40.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a59285)) = box17503_9_gram1724_run48 := by decide +kernel

private def box17503_9_gram1724_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run48.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052))).map Grid.toRows)
private def box17503_9_gram1724_run56 : Option (Grid 11) := box17503_9_gram1724_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run56_eq : (box17503_9_gram1724_run48.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052)) = box17503_9_gram1724_run56 := by decide +kernel

private def box17503_9_gram1724_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run56.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a041))).map Grid.toRows)
private def box17503_9_gram1724_run64 : Option (Grid 11) := box17503_9_gram1724_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run64_eq : (box17503_9_gram1724_run56.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a0519541a041)) = box17503_9_gram1724_run64 := by decide +kernel

private def box17503_9_gram1724_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1724_run64.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_9_gram1724_run72 : Option (Grid 11) := box17503_9_gram1724_run72Rows.map Grid.ofRows
private theorem box17503_9_gram1724_run72_eq : (box17503_9_gram1724_run64.bind (run row17503Orientation.signs 1 0x4098)) = box17503_9_gram1724_run72 := by decide +kernel

private theorem box17503_9_gram1724_run : box17503_9_gram1723_left.bind (run row17503Orientation.signs 73 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a9419031503195a893a853a851a891a49183) = box17503_9_gram1724_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a9419031503195a893a853a851a891a49183 box17503_9_gram1724_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a941 box17503_9_gram1724_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a941 box17503_9_gram1724_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a8 box17503_9_gram1724_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4 box17503_9_gram1724_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a941 box17503_9_gram1724_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a59285 box17503_9_gram1724_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052 box17503_9_gram1724_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x409880944093905250a14381a0519541a041 box17503_9_gram1724_run64_eq (box17503_9_gram1724_run72_eq)))))))))

def box17503_9_gram1724 : Tree 11 := .close 73 0x409880944093905250a14381a0519541a0418490913093a84098928591a490439052a9419541913093a8409884a582a5928591a49043905254a15081a2514051a94195415031215093a882a5928591a451a4918354a1a251a94195415031215093a882a591a451a4918354a15081a251a9415031215093a891a451a4918354a1a9419031503195a893a853a851a891a49183
private theorem box17503_9_gram1724_checked : box17503_9_gram1724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1723_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1724_run (by decide +kernel)

private def box17503_9_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1723_right.bind (run row17503Orientation.signs 5 0xa18551a4a15454a151a8))).map Grid.toRows)
private def box17503_9_gram1725_run0 : Option (Grid 11) := box17503_9_gram1725_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1725_run0_eq : (box17503_9_gram1723_right.bind (run row17503Orientation.signs 5 0xa18551a4a15454a151a8)) = box17503_9_gram1725_run0 := by decide +kernel

private theorem box17503_9_gram1725_run : box17503_9_gram1723_right.bind (run row17503Orientation.signs 5 0xa18551a4a15454a151a8) = box17503_9_gram1725_run0 :=
  box17503_9_gram1725_run0_eq

def box17503_9_gram1725 : Tree 11 := .close 5 0xa18551a4a15454a151a8
private theorem box17503_9_gram1725_checked : box17503_9_gram1725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1723_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1725_run (by decide +kernel)

def box17503_9_gram1723 : Tree 11 := .split 27 0x93a85081a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a193a891a451a454a1a94151a891a451a49183a371a941 8 10 (-9903862959274) box17503_9_gram1724 box17503_9_gram1725
private theorem box17503_9_gram1723_checked : box17503_9_gram1723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1715_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1723_run box17503_9_gram1723_left_eq box17503_9_gram1723_right_eq box17503_9_gram1724_checked box17503_9_gram1725_checked

def box17503_9_gram1715 : Tree 11 := .split 9 0x9381438184a591a454a1a94151a891838031 1 10 (160793880264098) box17503_9_gram1716 box17503_9_gram1723
private theorem box17503_9_gram1715_checked : box17503_9_gram1715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1695_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1715_run box17503_9_gram1715_left_eq box17503_9_gram1715_right_eq box17503_9_gram1716_checked box17503_9_gram1723_checked

def box17503_9_gram1695 : Tree 11 := .split 1 0x51a4 1 8 (174126806918569) box17503_9_gram1696 box17503_9_gram1715
theorem box17503_9_gram1695_checked : box17503_9_gram1695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1657_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1695_run box17503_9_gram1695_left_eq box17503_9_gram1695_right_eq box17503_9_gram1696_checked box17503_9_gram1715_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
