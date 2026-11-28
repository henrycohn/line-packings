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
private def box17503_13_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1682_right.bind (run row17503Orientation.signs 2 0xa081a083))).map Grid.toRows)
private def box17503_13_gram1714_run0 : Option (Grid 11) := box17503_13_gram1714_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1714_run0_eq : (box17503_13_gram1682_right.bind (run row17503Orientation.signs 2 0xa081a083)) = box17503_13_gram1714_run0 := by decide +kernel

private theorem box17503_13_gram1714_run : box17503_13_gram1682_right.bind (run row17503Orientation.signs 2 0xa081a083) = box17503_13_gram1714_run0 :=
  box17503_13_gram1714_run0_eq

private def box17503_13_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1714_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram1714_left : Option (Grid 11) := box17503_13_gram1714_leftRows.map Grid.ofRows
private theorem box17503_13_gram1714_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1714_run0 0 0 1 10 (125969007956762) false = box17503_13_gram1714_left := by decide +kernel

private def box17503_13_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1714_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram1714_right : Option (Grid 11) := box17503_13_gram1714_rightRows.map Grid.ofRows
private theorem box17503_13_gram1714_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1714_run0 0 0 1 10 (125969007956762) true = box17503_13_gram1714_right := by decide +kernel

private theorem box17503_13_gram1715_run : box17503_13_gram1714_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1714_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1714_left

private def box17503_13_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1714_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1715_left : Option (Grid 11) := box17503_13_gram1715_leftRows.map Grid.ofRows
private theorem box17503_13_gram1715_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1714_left 0 0 1 8 (128102879811978) false = box17503_13_gram1715_left := by decide +kernel

private def box17503_13_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1714_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1715_right : Option (Grid 11) := box17503_13_gram1715_rightRows.map Grid.ofRows
private theorem box17503_13_gram1715_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1714_left 0 0 1 8 (128102879811978) true = box17503_13_gram1715_right := by decide +kernel

private def box17503_13_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1715_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_13_gram1716_run0 : Option (Grid 11) := box17503_13_gram1716_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1716_run0_eq : (box17503_13_gram1715_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_13_gram1716_run0 := by decide +kernel

private theorem box17503_13_gram1716_run : box17503_13_gram1715_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_13_gram1716_run0 :=
  box17503_13_gram1716_run0_eq

def box17503_13_gram1716 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_13_gram1716_checked : box17503_13_gram1716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1715_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1716_run (by decide +kernel)

private def box17503_13_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1715_right.bind (run row17503Orientation.signs 5 0x938191a4a981a0818031))).map Grid.toRows)
private def box17503_13_gram1717_run0 : Option (Grid 11) := box17503_13_gram1717_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1717_run0_eq : (box17503_13_gram1715_right.bind (run row17503Orientation.signs 5 0x938191a4a981a0818031)) = box17503_13_gram1717_run0 := by decide +kernel

private theorem box17503_13_gram1717_run : box17503_13_gram1715_right.bind (run row17503Orientation.signs 5 0x938191a4a981a0818031) = box17503_13_gram1717_run0 :=
  box17503_13_gram1717_run0_eq

private def box17503_13_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1717_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram1717_left : Option (Grid 11) := box17503_13_gram1717_leftRows.map Grid.ofRows
private theorem box17503_13_gram1717_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1717_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1717_left := by decide +kernel

private def box17503_13_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1717_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram1717_right : Option (Grid 11) := box17503_13_gram1717_rightRows.map Grid.ofRows
private theorem box17503_13_gram1717_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1717_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1717_right := by decide +kernel

private def box17503_13_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1717_left.bind (run row17503Orientation.signs 3 0xa28587a3a381))).map Grid.toRows)
private def box17503_13_gram1718_run0 : Option (Grid 11) := box17503_13_gram1718_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1718_run0_eq : (box17503_13_gram1717_left.bind (run row17503Orientation.signs 3 0xa28587a3a381)) = box17503_13_gram1718_run0 := by decide +kernel

private theorem box17503_13_gram1718_run : box17503_13_gram1717_left.bind (run row17503Orientation.signs 3 0xa28587a3a381) = box17503_13_gram1718_run0 :=
  box17503_13_gram1718_run0_eq

private def box17503_13_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1718_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1718_left : Option (Grid 11) := box17503_13_gram1718_leftRows.map Grid.ofRows
private theorem box17503_13_gram1718_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1718_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1718_left := by decide +kernel

private def box17503_13_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1718_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1718_right : Option (Grid 11) := box17503_13_gram1718_rightRows.map Grid.ofRows
private theorem box17503_13_gram1718_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1718_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1718_right := by decide +kernel

private def box17503_13_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1718_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_13_gram1719_run0 : Option (Grid 11) := box17503_13_gram1719_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1719_run0_eq : (box17503_13_gram1718_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_13_gram1719_run0 := by decide +kernel

private theorem box17503_13_gram1719_run : box17503_13_gram1718_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_13_gram1719_run0 :=
  box17503_13_gram1719_run0_eq

def box17503_13_gram1719 : Tree 11 := .close 1 0x87a1
private theorem box17503_13_gram1719_checked : box17503_13_gram1719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1718_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1719_run (by decide +kernel)

private def box17503_13_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1718_right.bind (run row17503Orientation.signs 8 0x927672859781923121a0327072302130321075a8a08791a471837083817387a121a0))).map Grid.toRows)
private def box17503_13_gram1720_run0 : Option (Grid 11) := box17503_13_gram1720_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1720_run0_eq : (box17503_13_gram1718_right.bind (run row17503Orientation.signs 8 0x927672859781923121a0327072302130321075a8a08791a471837083817387a121a0)) = box17503_13_gram1720_run0 := by decide +kernel

private def box17503_13_gram1720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1720_run0.bind (run row17503Orientation.signs 8 0x927672859781923121a03270723021303210))).map Grid.toRows)
private def box17503_13_gram1720_run8 : Option (Grid 11) := box17503_13_gram1720_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1720_run8_eq : (box17503_13_gram1720_run0.bind (run row17503Orientation.signs 8 0x927672859781923121a03270723021303210)) = box17503_13_gram1720_run8 := by decide +kernel

private def box17503_13_gram1720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1720_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram1720_run16 : Option (Grid 11) := box17503_13_gram1720_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1720_run16_eq : (box17503_13_gram1720_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram1720_run16 := by decide +kernel

private theorem box17503_13_gram1720_run : box17503_13_gram1718_right.bind (run row17503Orientation.signs 17 0x927672859781923121a0327072302130321075a8a08791a471837083817387a121a0) = box17503_13_gram1720_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927672859781923121a0327072302130321075a8a08791a471837083817387a121a0 box17503_13_gram1720_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927672859781923121a03270723021303210 box17503_13_gram1720_run8_eq (box17503_13_gram1720_run16_eq))

def box17503_13_gram1720 : Tree 11 := .close 17 0x927672859781923121a0327072302130321075a8a08791a471837083817387a121a0
private theorem box17503_13_gram1720_checked : box17503_13_gram1720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1718_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1720_run (by decide +kernel)

def box17503_13_gram1718 : Tree 11 := .split 3 0xa28587a3a381 1 10 (113591201807175) box17503_13_gram1719 box17503_13_gram1720
private theorem box17503_13_gram1718_checked : box17503_13_gram1718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1717_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1718_run box17503_13_gram1718_left_eq box17503_13_gram1718_right_eq box17503_13_gram1719_checked box17503_13_gram1720_checked

private def box17503_13_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1717_right.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a38053a851a850a8a28591a4a981a381a081))).map Grid.toRows)
private def box17503_13_gram1721_run0 : Option (Grid 11) := box17503_13_gram1721_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run0_eq : (box17503_13_gram1717_right.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a38053a851a850a8a28591a4a981a381a081)) = box17503_13_gram1721_run0 := by decide +kernel

private def box17503_13_gram1721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run0.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a380))).map Grid.toRows)
private def box17503_13_gram1721_run8 : Option (Grid 11) := box17503_13_gram1721_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run8_eq : (box17503_13_gram1721_run0.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a380)) = box17503_13_gram1721_run8 := by decide +kernel

private def box17503_13_gram1721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run8.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a98061203210906260526571213061203210605265719231213061203210605265712130612032106052657121306120321021303210))).map Grid.toRows)
private def box17503_13_gram1721_run16 : Option (Grid 11) := box17503_13_gram1721_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run16_eq : (box17503_13_gram1721_run8.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a98061203210906260526571213061203210605265719231213061203210605265712130612032106052657121306120321021303210)) = box17503_13_gram1721_run16 := by decide +kernel

private def box17503_13_gram1721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run16.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a980612032109062605265712130612032106052657192312130612032106052657121306120))).map Grid.toRows)
private def box17503_13_gram1721_run24 : Option (Grid 11) := box17503_13_gram1721_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run24_eq : (box17503_13_gram1721_run16.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a980612032109062605265712130612032106052657192312130612032106052657121306120)) = box17503_13_gram1721_run24 := by decide +kernel

private def box17503_13_gram1721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run24.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571))).map Grid.toRows)
private def box17503_13_gram1721_run32 : Option (Grid 11) := box17503_13_gram1721_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run32_eq : (box17503_13_gram1721_run24.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571)) = box17503_13_gram1721_run32 := by decide +kernel

private def box17503_13_gram1721_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run32.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a98061203210))).map Grid.toRows)
private def box17503_13_gram1721_run40 : Option (Grid 11) := box17503_13_gram1721_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run40_eq : (box17503_13_gram1721_run32.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a98061203210)) = box17503_13_gram1721_run40 := by decide +kernel

private def box17503_13_gram1721_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run40.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a9806120))).map Grid.toRows)
private def box17503_13_gram1721_run48 : Option (Grid 11) := box17503_13_gram1721_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run48_eq : (box17503_13_gram1721_run40.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a9806120)) = box17503_13_gram1721_run48 := by decide +kernel

private def box17503_13_gram1721_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run48.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a9806120))).map Grid.toRows)
private def box17503_13_gram1721_run56 : Option (Grid 11) := box17503_13_gram1721_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run56_eq : (box17503_13_gram1721_run48.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a98091a490626052938165719231a9806120)) = box17503_13_gram1721_run56 := by decide +kernel

private def box17503_13_gram1721_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_run56.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a980))).map Grid.toRows)
private def box17503_13_gram1721_run64 : Option (Grid 11) := box17503_13_gram1721_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1721_run64_eq : (box17503_13_gram1721_run56.bind (run row17503Orientation.signs 8 0x91a421939381a98091a490629231a980)) = box17503_13_gram1721_run64 := by decide +kernel

private theorem box17503_13_gram1721_run : box17503_13_gram1717_right.bind (run row17503Orientation.signs 72 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a38053a851a850a8a28591a4a981a381a081) = box17503_13_gram1721_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a38053a851a850a8a28591a4a981a381a081 box17503_13_gram1721_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a380 box17503_13_gram1721_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a98061203210906260526571213061203210605265719231213061203210605265712130612032106052657121306120321021303210 box17503_13_gram1721_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a980612032109062605265712130612032106052657192312130612032106052657121306120 box17503_13_gram1721_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571 box17503_13_gram1721_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a98061203210 box17503_13_gram1721_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a9806120 box17503_13_gram1721_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x91a421939381a98091a490629231a98091a490626052938165719231a9806120 box17503_13_gram1721_run56_eq (box17503_13_gram1721_run64_eq))))))))

private def box17503_13_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1721_run64 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1721_left : Option (Grid 11) := box17503_13_gram1721_leftRows.map Grid.ofRows
private theorem box17503_13_gram1721_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1721_run64 0 0 1 10 (113591201807175) false = box17503_13_gram1721_left := by decide +kernel

private def box17503_13_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1721_run64 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1721_right : Option (Grid 11) := box17503_13_gram1721_rightRows.map Grid.ofRows
private theorem box17503_13_gram1721_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1721_run64 0 0 1 10 (113591201807175) true = box17503_13_gram1721_right := by decide +kernel

private def box17503_13_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_13_gram1722_run0 : Option (Grid 11) := box17503_13_gram1722_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1722_run0_eq : (box17503_13_gram1721_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_13_gram1722_run0 := by decide +kernel

private theorem box17503_13_gram1722_run : box17503_13_gram1721_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_13_gram1722_run0 :=
  box17503_13_gram1722_run0_eq

def box17503_13_gram1722 : Tree 11 := .close 1 0x87a1
private theorem box17503_13_gram1722_checked : box17503_13_gram1722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1721_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1722_run (by decide +kernel)

private def box17503_13_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1721_right.bind (run row17503Orientation.signs 7 0x9062603232919381903121303210))).map Grid.toRows)
private def box17503_13_gram1723_run0 : Option (Grid 11) := box17503_13_gram1723_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1723_run0_eq : (box17503_13_gram1721_right.bind (run row17503Orientation.signs 7 0x9062603232919381903121303210)) = box17503_13_gram1723_run0 := by decide +kernel

private theorem box17503_13_gram1723_run : box17503_13_gram1721_right.bind (run row17503Orientation.signs 7 0x9062603232919381903121303210) = box17503_13_gram1723_run0 :=
  box17503_13_gram1723_run0_eq

def box17503_13_gram1723 : Tree 11 := .close 7 0x9062603232919381903121303210
private theorem box17503_13_gram1723_checked : box17503_13_gram1723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1721_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1723_run (by decide +kernel)

def box17503_13_gram1721 : Tree 11 := .split 72 0x91a421939381a98091a490629231a98091a490626052938165719231a980612091a490626052938165719231a980612091a49062605265719231a9806120321090626052657121306120321060526571923121306120321060526571213061203210605265712130612032102130321075a871a887a351839381903121a0a38053a851a850a8a28591a4a981a381a081 1 10 (113591201807175) box17503_13_gram1722 box17503_13_gram1723
private theorem box17503_13_gram1721_checked : box17503_13_gram1721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1717_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1721_run box17503_13_gram1721_left_eq box17503_13_gram1721_right_eq box17503_13_gram1722_checked box17503_13_gram1723_checked

def box17503_13_gram1717 : Tree 11 := .split 5 0x938191a4a981a0818031 8 10 (-14568752610478) box17503_13_gram1718 box17503_13_gram1721
private theorem box17503_13_gram1717_checked : box17503_13_gram1717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1715_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1717_run box17503_13_gram1717_left_eq box17503_13_gram1717_right_eq box17503_13_gram1718_checked box17503_13_gram1721_checked

def box17503_13_gram1715 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram1716 box17503_13_gram1717
private theorem box17503_13_gram1715_checked : box17503_13_gram1715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1714_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1715_run box17503_13_gram1715_left_eq box17503_13_gram1715_right_eq box17503_13_gram1716_checked box17503_13_gram1717_checked

private def box17503_13_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1714_right.bind (run row17503Orientation.signs 6 0x904184a0918484a140a1a041))).map Grid.toRows)
private def box17503_13_gram1724_run0 : Option (Grid 11) := box17503_13_gram1724_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1724_run0_eq : (box17503_13_gram1714_right.bind (run row17503Orientation.signs 6 0x904184a0918484a140a1a041)) = box17503_13_gram1724_run0 := by decide +kernel

private theorem box17503_13_gram1724_run : box17503_13_gram1714_right.bind (run row17503Orientation.signs 6 0x904184a0918484a140a1a041) = box17503_13_gram1724_run0 :=
  box17503_13_gram1724_run0_eq

private def box17503_13_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1724_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1724_left : Option (Grid 11) := box17503_13_gram1724_leftRows.map Grid.ofRows
private theorem box17503_13_gram1724_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1724_run0 0 0 1 8 (128102879811978) false = box17503_13_gram1724_left := by decide +kernel

private def box17503_13_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1724_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1724_right : Option (Grid 11) := box17503_13_gram1724_rightRows.map Grid.ofRows
private theorem box17503_13_gram1724_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1724_run0 0 0 1 8 (128102879811978) true = box17503_13_gram1724_right := by decide +kernel

private def box17503_13_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1724_left.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a0431095a850a891a4a9814381a08140818031))).map Grid.toRows)
private def box17503_13_gram1725_run0 : Option (Grid 11) := box17503_13_gram1725_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1725_run0_eq : (box17503_13_gram1724_left.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a0431095a850a891a4a9814381a08140818031)) = box17503_13_gram1725_run0 := by decide +kernel

private def box17503_13_gram1725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1725_run0.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a04310))).map Grid.toRows)
private def box17503_13_gram1725_run8 : Option (Grid 11) := box17503_13_gram1725_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1725_run8_eq : (box17503_13_gram1725_run0.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a04310)) = box17503_13_gram1725_run8 := by decide +kernel

private def box17503_13_gram1725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1725_run8.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a09580213043103210))).map Grid.toRows)
private def box17503_13_gram1725_run16 : Option (Grid 11) := box17503_13_gram1725_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1725_run16_eq : (box17503_13_gram1725_run8.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a09580213043103210)) = box17503_13_gram1725_run16 := by decide +kernel

private def box17503_13_gram1725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1725_run16.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a341843164504310321072966592))).map Grid.toRows)
private def box17503_13_gram1725_run24 : Option (Grid 11) := box17503_13_gram1725_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1725_run24_eq : (box17503_13_gram1725_run16.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a32193a341843164504310321072966592)) = box17503_13_gram1725_run24 := by decide +kernel

private def box17503_13_gram1725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1725_run24.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a3))).map Grid.toRows)
private def box17503_13_gram1725_run32 : Option (Grid 11) := box17503_13_gram1725_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1725_run32_eq : (box17503_13_gram1725_run24.bind (run row17503Orientation.signs 8 0x7291978197617261923121306120321060a86198869487a3)) = box17503_13_gram1725_run32 := by decide +kernel

private def box17503_13_gram1725_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1725_run32.bind (run row17503Orientation.signs 4 0x7291978197617261))).map Grid.toRows)
private def box17503_13_gram1725_run40 : Option (Grid 11) := box17503_13_gram1725_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1725_run40_eq : (box17503_13_gram1725_run32.bind (run row17503Orientation.signs 4 0x7291978197617261)) = box17503_13_gram1725_run40 := by decide +kernel

private theorem box17503_13_gram1725_run : box17503_13_gram1724_left.bind (run row17503Orientation.signs 44 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a0431095a850a891a4a9814381a08140818031) = box17503_13_gram1725_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a0431095a850a891a4a9814381a08140818031 box17503_13_gram1725_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a04310 box17503_13_gram1725_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a09580213043103210 box17503_13_gram1725_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x7291978197617261923121306120321060a86198869487a32193a341843164504310321072966592 box17503_13_gram1725_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x7291978197617261923121306120321060a86198869487a3 box17503_13_gram1725_run32_eq (box17503_13_gram1725_run40_eq)))))

def box17503_13_gram1725 : Tree 11 := .close 44 0x7291978197617261923121306120321060a86198869487a32193a3418431645043103210729665929231403184a054a095802130431032109381438190819041403184a021a0431095a850a891a4a9814381a08140818031
private theorem box17503_13_gram1725_checked : box17503_13_gram1725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1724_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1725_run (by decide +kernel)

private def box17503_13_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1724_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_13_gram1726_run0 : Option (Grid 11) := box17503_13_gram1726_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1726_run0_eq : (box17503_13_gram1724_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_13_gram1726_run0 := by decide +kernel

private theorem box17503_13_gram1726_run : box17503_13_gram1724_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_13_gram1726_run0 :=
  box17503_13_gram1726_run0_eq

private def box17503_13_gram1726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1726_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1726_left : Option (Grid 11) := box17503_13_gram1726_leftRows.map Grid.ofRows
private theorem box17503_13_gram1726_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1726_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1726_left := by decide +kernel

private def box17503_13_gram1726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1726_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1726_right : Option (Grid 11) := box17503_13_gram1726_rightRows.map Grid.ofRows
private theorem box17503_13_gram1726_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1726_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1726_right := by decide +kernel

private def box17503_13_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1726_left.bind (run row17503Orientation.signs 2 0x40a1a081))).map Grid.toRows)
private def box17503_13_gram1727_run0 : Option (Grid 11) := box17503_13_gram1727_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1727_run0_eq : (box17503_13_gram1726_left.bind (run row17503Orientation.signs 2 0x40a1a081)) = box17503_13_gram1727_run0 := by decide +kernel

private theorem box17503_13_gram1727_run : box17503_13_gram1726_left.bind (run row17503Orientation.signs 2 0x40a1a081) = box17503_13_gram1727_run0 :=
  box17503_13_gram1727_run0_eq

private def box17503_13_gram1727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1727_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram1727_left : Option (Grid 11) := box17503_13_gram1727_leftRows.map Grid.ofRows
private theorem box17503_13_gram1727_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1727_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1727_left := by decide +kernel

private def box17503_13_gram1727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1727_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram1727_right : Option (Grid 11) := box17503_13_gram1727_rightRows.map Grid.ofRows
private theorem box17503_13_gram1727_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1727_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1727_right := by decide +kernel

private def box17503_13_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1727_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a2512130321051a8518321a053a8a2859184a38184a0))).map Grid.toRows)
private def box17503_13_gram1728_run0 : Option (Grid 11) := box17503_13_gram1728_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1728_run0_eq : (box17503_13_gram1727_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a2512130321051a8518321a053a8a2859184a38184a0)) = box17503_13_gram1728_run0 := by decide +kernel

private def box17503_13_gram1728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1728_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a25121303210))).map Grid.toRows)
private def box17503_13_gram1728_run8 : Option (Grid 11) := box17503_13_gram1728_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1728_run8_eq : (box17503_13_gram1728_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a25121303210)) = box17503_13_gram1728_run8 := by decide +kernel

private def box17503_13_gram1728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1728_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a25121303285))).map Grid.toRows)
private def box17503_13_gram1728_run16 : Option (Grid 11) := box17503_13_gram1728_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1728_run16_eq : (box17503_13_gram1728_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a25121303285)) = box17503_13_gram1728_run16 := by decide +kernel

private def box17503_13_gram1728_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1728_run16.bind (run row17503Orientation.signs 3 0xa25121303285))).map Grid.toRows)
private def box17503_13_gram1728_run24 : Option (Grid 11) := box17503_13_gram1728_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1728_run24_eq : (box17503_13_gram1728_run16.bind (run row17503Orientation.signs 3 0xa25121303285)) = box17503_13_gram1728_run24 := by decide +kernel

private theorem box17503_13_gram1728_run : box17503_13_gram1727_left.bind (run row17503Orientation.signs 27 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a2512130321051a8518321a053a8a2859184a38184a0) = box17503_13_gram1728_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a2512130321051a8518321a053a8a2859184a38184a0 box17503_13_gram1728_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a25121303210 box17503_13_gram1728_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa2512130328582a0a2512130328582a0a25121303285 box17503_13_gram1728_run16_eq (box17503_13_gram1728_run24_eq)))

private def box17503_13_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1728_run24 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1728_left : Option (Grid 11) := box17503_13_gram1728_leftRows.map Grid.ofRows
private theorem box17503_13_gram1728_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1728_run24 0 0 1 8 (140125040652363) false = box17503_13_gram1728_left := by decide +kernel

private def box17503_13_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1728_run24 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1728_right : Option (Grid 11) := box17503_13_gram1728_rightRows.map Grid.ofRows
private theorem box17503_13_gram1728_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1728_run24 0 0 1 8 (140125040652363) true = box17503_13_gram1728_right := by decide +kernel

private def box17503_13_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1728_left.bind (run row17503Orientation.signs 8 0x723070a87296927697a487a174a1923132a021a074307230431071a870a891a487a340a1a981a3819381a081))).map Grid.toRows)
private def box17503_13_gram1729_run0 : Option (Grid 11) := box17503_13_gram1729_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1729_run0_eq : (box17503_13_gram1728_left.bind (run row17503Orientation.signs 8 0x723070a87296927697a487a174a1923132a021a074307230431071a870a891a487a340a1a981a3819381a081)) = box17503_13_gram1729_run0 := by decide +kernel

private def box17503_13_gram1729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1729_run0.bind (run row17503Orientation.signs 8 0x723070a87296927697a487a174a1923132a021a074307230431071a8))).map Grid.toRows)
private def box17503_13_gram1729_run8 : Option (Grid 11) := box17503_13_gram1729_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1729_run8_eq : (box17503_13_gram1729_run0.bind (run row17503Orientation.signs 8 0x723070a87296927697a487a174a1923132a021a074307230431071a8)) = box17503_13_gram1729_run8 := by decide +kernel

private def box17503_13_gram1729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1729_run8.bind (run row17503Orientation.signs 6 0x723070a87296927697a487a1))).map Grid.toRows)
private def box17503_13_gram1729_run16 : Option (Grid 11) := box17503_13_gram1729_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1729_run16_eq : (box17503_13_gram1729_run8.bind (run row17503Orientation.signs 6 0x723070a87296927697a487a1)) = box17503_13_gram1729_run16 := by decide +kernel

private theorem box17503_13_gram1729_run : box17503_13_gram1728_left.bind (run row17503Orientation.signs 22 0x723070a87296927697a487a174a1923132a021a074307230431071a870a891a487a340a1a981a3819381a081) = box17503_13_gram1729_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x723070a87296927697a487a174a1923132a021a074307230431071a870a891a487a340a1a981a3819381a081 box17503_13_gram1729_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x723070a87296927697a487a174a1923132a021a074307230431071a8 box17503_13_gram1729_run8_eq (box17503_13_gram1729_run16_eq))

def box17503_13_gram1729 : Tree 11 := .close 22 0x723070a87296927697a487a174a1923132a021a074307230431071a870a891a487a340a1a981a3819381a081
private theorem box17503_13_gram1729_checked : box17503_13_gram1729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1728_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1729_run (by decide +kernel)

private def box17503_13_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1728_right.bind (run row17503Orientation.signs 8 0x9076908460729762978192317230213071a870a8729687a19781923184a032a021a0328587a3a3819381a081803182a0))).map Grid.toRows)
private def box17503_13_gram1730_run0 : Option (Grid 11) := box17503_13_gram1730_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1730_run0_eq : (box17503_13_gram1728_right.bind (run row17503Orientation.signs 8 0x9076908460729762978192317230213071a870a8729687a19781923184a032a021a0328587a3a3819381a081803182a0)) = box17503_13_gram1730_run0 := by decide +kernel

private def box17503_13_gram1730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1730_run0.bind (run row17503Orientation.signs 8 0x9076908460729762978192317230213071a870a8729687a19781923184a032a0))).map Grid.toRows)
private def box17503_13_gram1730_run8 : Option (Grid 11) := box17503_13_gram1730_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1730_run8_eq : (box17503_13_gram1730_run0.bind (run row17503Orientation.signs 8 0x9076908460729762978192317230213071a870a8729687a19781923184a032a0)) = box17503_13_gram1730_run8 := by decide +kernel

private def box17503_13_gram1730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1730_run8.bind (run row17503Orientation.signs 8 0x90769084607297629781923172302130))).map Grid.toRows)
private def box17503_13_gram1730_run16 : Option (Grid 11) := box17503_13_gram1730_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1730_run16_eq : (box17503_13_gram1730_run8.bind (run row17503Orientation.signs 8 0x90769084607297629781923172302130)) = box17503_13_gram1730_run16 := by decide +kernel

private theorem box17503_13_gram1730_run : box17503_13_gram1728_right.bind (run row17503Orientation.signs 24 0x9076908460729762978192317230213071a870a8729687a19781923184a032a021a0328587a3a3819381a081803182a0) = box17503_13_gram1730_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9076908460729762978192317230213071a870a8729687a19781923184a032a021a0328587a3a3819381a081803182a0 box17503_13_gram1730_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9076908460729762978192317230213071a870a8729687a19781923184a032a0 box17503_13_gram1730_run8_eq (box17503_13_gram1730_run16_eq))

def box17503_13_gram1730 : Tree 11 := .close 24 0x9076908460729762978192317230213071a870a8729687a19781923184a032a021a0328587a3a3819381a081803182a0
private theorem box17503_13_gram1730_checked : box17503_13_gram1730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1728_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1730_run (by decide +kernel)

def box17503_13_gram1728 : Tree 11 := .split 27 0xa2512130328582a0a2512130328582a0a2512130328582a0a2512130328582a0a2512130321051a8518321a053a8a2859184a38184a0 1 8 (140125040652363) box17503_13_gram1729 box17503_13_gram1730
private theorem box17503_13_gram1728_checked : box17503_13_gram1728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1727_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1728_run box17503_13_gram1728_left_eq box17503_13_gram1728_right_eq box17503_13_gram1729_checked box17503_13_gram1730_checked

private def box17503_13_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1727_right.bind (run row17503Orientation.signs 8 0x92769781923172302130321070a887a1938121a0a285918487a3a381a08184a0a380))).map Grid.toRows)
private def box17503_13_gram1731_run0 : Option (Grid 11) := box17503_13_gram1731_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1731_run0_eq : (box17503_13_gram1727_right.bind (run row17503Orientation.signs 8 0x92769781923172302130321070a887a1938121a0a285918487a3a381a08184a0a380)) = box17503_13_gram1731_run0 := by decide +kernel

private def box17503_13_gram1731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1731_run0.bind (run row17503Orientation.signs 8 0x92769781923172302130321070a887a19381))).map Grid.toRows)
private def box17503_13_gram1731_run8 : Option (Grid 11) := box17503_13_gram1731_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1731_run8_eq : (box17503_13_gram1731_run0.bind (run row17503Orientation.signs 8 0x92769781923172302130321070a887a19381)) = box17503_13_gram1731_run8 := by decide +kernel

private def box17503_13_gram1731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1731_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram1731_run16 : Option (Grid 11) := box17503_13_gram1731_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1731_run16_eq : (box17503_13_gram1731_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram1731_run16 := by decide +kernel

private theorem box17503_13_gram1731_run : box17503_13_gram1727_right.bind (run row17503Orientation.signs 17 0x92769781923172302130321070a887a1938121a0a285918487a3a381a08184a0a380) = box17503_13_gram1731_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x92769781923172302130321070a887a1938121a0a285918487a3a381a08184a0a380 box17503_13_gram1731_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x92769781923172302130321070a887a19381 box17503_13_gram1731_run8_eq (box17503_13_gram1731_run16_eq))

def box17503_13_gram1731 : Tree 11 := .close 17 0x92769781923172302130321070a887a1938121a0a285918487a3a381a08184a0a380
private theorem box17503_13_gram1731_checked : box17503_13_gram1731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1727_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1731_run (by decide +kernel)

def box17503_13_gram1727 : Tree 11 := .split 2 0x40a1a081 8 10 (-14568752610478) box17503_13_gram1728 box17503_13_gram1731
private theorem box17503_13_gram1727_checked : box17503_13_gram1727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1726_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1727_run box17503_13_gram1727_left_eq box17503_13_gram1727_right_eq box17503_13_gram1728_checked box17503_13_gram1731_checked

private def box17503_13_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1726_right.bind (run row17503Orientation.signs 5 0x918484a051a440a1a041))).map Grid.toRows)
private def box17503_13_gram1732_run0 : Option (Grid 11) := box17503_13_gram1732_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1732_run0_eq : (box17503_13_gram1726_right.bind (run row17503Orientation.signs 5 0x918484a051a440a1a041)) = box17503_13_gram1732_run0 := by decide +kernel

private theorem box17503_13_gram1732_run : box17503_13_gram1726_right.bind (run row17503Orientation.signs 5 0x918484a051a440a1a041) = box17503_13_gram1732_run0 :=
  box17503_13_gram1732_run0_eq

private def box17503_13_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1732_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram1732_left : Option (Grid 11) := box17503_13_gram1732_leftRows.map Grid.ofRows
private theorem box17503_13_gram1732_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1732_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1732_left := by decide +kernel

private def box17503_13_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1732_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram1732_right : Option (Grid 11) := box17503_13_gram1732_rightRows.map Grid.ofRows
private theorem box17503_13_gram1732_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1732_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1732_right := by decide +kernel

private def box17503_13_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1732_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_13_gram1733_run0 : Option (Grid 11) := box17503_13_gram1733_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1733_run0_eq : (box17503_13_gram1732_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_13_gram1733_run0 := by decide +kernel

private def box17503_13_gram1733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1733_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1733_run8 : Option (Grid 11) := box17503_13_gram1733_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1733_run8_eq : (box17503_13_gram1733_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram1733_run8 := by decide +kernel

private def box17503_13_gram1733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1733_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1733_run16 : Option (Grid 11) := box17503_13_gram1733_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1733_run16_eq : (box17503_13_gram1733_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_13_gram1733_run16 := by decide +kernel

private theorem box17503_13_gram1733_run : box17503_13_gram1732_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_13_gram1733_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 box17503_13_gram1733_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram1733_run8_eq (box17503_13_gram1733_run16_eq))

private def box17503_13_gram1733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1733_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1733_left : Option (Grid 11) := box17503_13_gram1733_leftRows.map Grid.ofRows
private theorem box17503_13_gram1733_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1733_run16 0 0 1 8 (140125040652363) false = box17503_13_gram1733_left := by decide +kernel

private def box17503_13_gram1733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1733_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1733_right : Option (Grid 11) := box17503_13_gram1733_rightRows.map Grid.ofRows
private theorem box17503_13_gram1733_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1733_run16 0 0 1 8 (140125040652363) true = box17503_13_gram1733_right := by decide +kernel

private def box17503_13_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1733_left.bind (run row17503Orientation.signs 8 0x8094906260324081923184a032a021a0a28591a440a1a981a3819381a081803182a0))).map Grid.toRows)
private def box17503_13_gram1734_run0 : Option (Grid 11) := box17503_13_gram1734_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1734_run0_eq : (box17503_13_gram1733_left.bind (run row17503Orientation.signs 8 0x8094906260324081923184a032a021a0a28591a440a1a981a3819381a081803182a0)) = box17503_13_gram1734_run0 := by decide +kernel

private def box17503_13_gram1734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1734_run0.bind (run row17503Orientation.signs 8 0x8094906260324081923184a032a021a0a285))).map Grid.toRows)
private def box17503_13_gram1734_run8 : Option (Grid 11) := box17503_13_gram1734_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1734_run8_eq : (box17503_13_gram1734_run0.bind (run row17503Orientation.signs 8 0x8094906260324081923184a032a021a0a285)) = box17503_13_gram1734_run8 := by decide +kernel

private def box17503_13_gram1734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1734_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1734_run16 : Option (Grid 11) := box17503_13_gram1734_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1734_run16_eq : (box17503_13_gram1734_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1734_run16 := by decide +kernel

private theorem box17503_13_gram1734_run : box17503_13_gram1733_left.bind (run row17503Orientation.signs 17 0x8094906260324081923184a032a021a0a28591a440a1a981a3819381a081803182a0) = box17503_13_gram1734_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094906260324081923184a032a021a0a28591a440a1a981a3819381a081803182a0 box17503_13_gram1734_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906260324081923184a032a021a0a285 box17503_13_gram1734_run8_eq (box17503_13_gram1734_run16_eq))

def box17503_13_gram1734 : Tree 11 := .close 17 0x8094906260324081923184a032a021a0a28591a440a1a981a3819381a081803182a0
private theorem box17503_13_gram1734_checked : box17503_13_gram1734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1733_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1734_run (by decide +kernel)

private def box17503_13_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1733_right.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a032a0a285a3819381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1735_run0 : Option (Grid 11) := box17503_13_gram1735_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1735_run0_eq : (box17503_13_gram1733_right.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a032a0a285a3819381a0814081803182a0)) = box17503_13_gram1735_run0 := by decide +kernel

private def box17503_13_gram1735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1735_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a0))).map Grid.toRows)
private def box17503_13_gram1735_run8 : Option (Grid 11) := box17503_13_gram1735_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1735_run8_eq : (box17503_13_gram1735_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a0)) = box17503_13_gram1735_run8 := by decide +kernel

private def box17503_13_gram1735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1735_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293938143819231403184a0324021304298))).map Grid.toRows)
private def box17503_13_gram1735_run16 : Option (Grid 11) := box17503_13_gram1735_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1735_run16_eq : (box17503_13_gram1735_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293938143819231403184a0324021304298)) = box17503_13_gram1735_run16 := by decide +kernel

private def box17503_13_gram1735_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1735_run16.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293))).map Grid.toRows)
private def box17503_13_gram1735_run24 : Option (Grid 11) := box17503_13_gram1735_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1735_run24_eq : (box17503_13_gram1735_run16.bind (run row17503Orientation.signs 8 0x9062603292312130321021a4918490844293)) = box17503_13_gram1735_run24 := by decide +kernel

private def box17503_13_gram1735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1735_run24.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_13_gram1735_run32 : Option (Grid 11) := box17503_13_gram1735_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1735_run32_eq : (box17503_13_gram1735_run24.bind (run row17503Orientation.signs 1 0x9062)) = box17503_13_gram1735_run32 := by decide +kernel

private theorem box17503_13_gram1735_run : box17503_13_gram1733_right.bind (run row17503Orientation.signs 33 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a032a0a285a3819381a0814081803182a0) = box17503_13_gram1735_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a032a0a285a3819381a0814081803182a0 box17503_13_gram1735_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a0 box17503_13_gram1735_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9062603292312130321021a4918490844293938143819231403184a0324021304298 box17503_13_gram1735_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9062603292312130321021a4918490844293 box17503_13_gram1735_run24_eq (box17503_13_gram1735_run32_eq))))

def box17503_13_gram1735 : Tree 11 := .close 33 0x9062603292312130321021a4918490844293938143819231403184a0324021304298a285918443814081923184a082a042a032a0a285a3819381a0814081803182a0
private theorem box17503_13_gram1735_checked : box17503_13_gram1735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1733_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1735_run (by decide +kernel)

def box17503_13_gram1733 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (140125040652363) box17503_13_gram1734 box17503_13_gram1735
private theorem box17503_13_gram1733_checked : box17503_13_gram1733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1732_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1733_run box17503_13_gram1733_left_eq box17503_13_gram1733_right_eq box17503_13_gram1734_checked box17503_13_gram1735_checked

private def box17503_13_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1732_right.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a0431075a851a850a8a28587a340a1a381a081))).map Grid.toRows)
private def box17503_13_gram1736_run0 : Option (Grid 11) := box17503_13_gram1736_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1736_run0_eq : (box17503_13_gram1732_right.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a0431075a851a850a8a28587a340a1a381a081)) = box17503_13_gram1736_run0 := by decide +kernel

private def box17503_13_gram1736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1736_run0.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a04310))).map Grid.toRows)
private def box17503_13_gram1736_run8 : Option (Grid 11) := box17503_13_gram1736_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1736_run8_eq : (box17503_13_gram1736_run0.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a04310)) = box17503_13_gram1736_run8 := by decide +kernel

private def box17503_13_gram1736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1736_run8.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a0))).map Grid.toRows)
private def box17503_13_gram1736_run16 : Option (Grid 11) := box17503_13_gram1736_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1736_run16_eq : (box17503_13_gram1736_run8.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a0)) = box17503_13_gram1736_run16 := by decide +kernel

private def box17503_13_gram1736_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1736_run16.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381))).map Grid.toRows)
private def box17503_13_gram1736_run24 : Option (Grid 11) := box17503_13_gram1736_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1736_run24_eq : (box17503_13_gram1736_run16.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381)) = box17503_13_gram1736_run24 := by decide +kernel

private def box17503_13_gram1736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1736_run24.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a06120))).map Grid.toRows)
private def box17503_13_gram1736_run32 : Option (Grid 11) := box17503_13_gram1736_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1736_run32_eq : (box17503_13_gram1736_run24.bind (run row17503Orientation.signs 8 0x9184403154a0431043816571a251403184a06120)) = box17503_13_gram1736_run32 := by decide +kernel

private def box17503_13_gram1736_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1736_run32.bind (run row17503Orientation.signs 2 0x91844031))).map Grid.toRows)
private def box17503_13_gram1736_run40 : Option (Grid 11) := box17503_13_gram1736_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1736_run40_eq : (box17503_13_gram1736_run32.bind (run row17503Orientation.signs 2 0x91844031)) = box17503_13_gram1736_run40 := by decide +kernel

private theorem box17503_13_gram1736_run : box17503_13_gram1732_right.bind (run row17503Orientation.signs 42 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a0431075a851a850a8a28587a340a1a381a081) = box17503_13_gram1736_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a0431075a851a850a8a28587a340a1a381a081 box17503_13_gram1736_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a04310 box17503_13_gram1736_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a0 box17503_13_gram1736_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381 box17503_13_gram1736_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9184403154a0431043816571a251403184a06120 box17503_13_gram1736_run32_eq (box17503_13_gram1736_run40_eq)))))

private def box17503_13_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1736_run40 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1736_left : Option (Grid 11) := box17503_13_gram1736_leftRows.map Grid.ofRows
private theorem box17503_13_gram1736_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1736_run40 0 0 1 8 (140125040652363) false = box17503_13_gram1736_left := by decide +kernel

private def box17503_13_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1736_run40 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1736_right : Option (Grid 11) := box17503_13_gram1736_rightRows.map Grid.ofRows
private theorem box17503_13_gram1736_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1736_run40 0 0 1 8 (140125040652363) true = box17503_13_gram1736_right := by decide +kernel

private def box17503_13_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1736_left.bind (run row17503Orientation.signs 8 0x9062605192319031612060a850a8619891a48694a9819381a08180316450))).map Grid.toRows)
private def box17503_13_gram1737_run0 : Option (Grid 11) := box17503_13_gram1737_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1737_run0_eq : (box17503_13_gram1736_left.bind (run row17503Orientation.signs 8 0x9062605192319031612060a850a8619891a48694a9819381a08180316450)) = box17503_13_gram1737_run0 := by decide +kernel

private def box17503_13_gram1737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1737_run0.bind (run row17503Orientation.signs 7 0x9062605192319031612060a850a8))).map Grid.toRows)
private def box17503_13_gram1737_run8 : Option (Grid 11) := box17503_13_gram1737_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1737_run8_eq : (box17503_13_gram1737_run0.bind (run row17503Orientation.signs 7 0x9062605192319031612060a850a8)) = box17503_13_gram1737_run8 := by decide +kernel

private theorem box17503_13_gram1737_run : box17503_13_gram1736_left.bind (run row17503Orientation.signs 15 0x9062605192319031612060a850a8619891a48694a9819381a08180316450) = box17503_13_gram1737_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9062605192319031612060a850a8619891a48694a9819381a08180316450 box17503_13_gram1737_run0_eq (box17503_13_gram1737_run8_eq)

def box17503_13_gram1737 : Tree 11 := .close 15 0x9062605192319031612060a850a8619891a48694a9819381a08180316450
private theorem box17503_13_gram1737_checked : box17503_13_gram1737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1736_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1737_run (by decide +kernel)

private def box17503_13_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1736_right.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694a38193814381a0814081803184a06450))).map Grid.toRows)
private def box17503_13_gram1738_run0 : Option (Grid 11) := box17503_13_gram1738_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1738_run0_eq : (box17503_13_gram1736_right.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694a38193814381a0814081803184a06450)) = box17503_13_gram1738_run0 := by decide +kernel

private def box17503_13_gram1738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1738_run0.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694))).map Grid.toRows)
private def box17503_13_gram1738_run8 : Option (Grid 11) := box17503_13_gram1738_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1738_run8_eq : (box17503_13_gram1738_run0.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694)) = box17503_13_gram1738_run8 := by decide +kernel

private def box17503_13_gram1738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1738_run8.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084605421936592906295819231403184a0))).map Grid.toRows)
private def box17503_13_gram1738_run16 : Option (Grid 11) := box17503_13_gram1738_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1738_run16_eq : (box17503_13_gram1738_run8.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084605421936592906295819231403184a0)) = box17503_13_gram1738_run16 := by decide +kernel

private def box17503_13_gram1738_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1738_run16.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084))).map Grid.toRows)
private def box17503_13_gram1738_run24 : Option (Grid 11) := box17503_13_gram1738_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1738_run24_eq : (box17503_13_gram1738_run16.bind (run row17503Orientation.signs 8 0x95619521652195809180213061203210619891849084)) = box17503_13_gram1738_run24 := by decide +kernel

private def box17503_13_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1738_run24.bind (run row17503Orientation.signs 3 0x956195216521))).map Grid.toRows)
private def box17503_13_gram1738_run32 : Option (Grid 11) := box17503_13_gram1738_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1738_run32_eq : (box17503_13_gram1738_run24.bind (run row17503Orientation.signs 3 0x956195216521)) = box17503_13_gram1738_run32 := by decide +kernel

private theorem box17503_13_gram1738_run : box17503_13_gram1736_right.bind (run row17503Orientation.signs 35 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694a38193814381a0814081803184a06450) = box17503_13_gram1738_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694a38193814381a0814081803184a06450 box17503_13_gram1738_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694 box17503_13_gram1738_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x95619521652195809180213061203210619891849084605421936592906295819231403184a0 box17503_13_gram1738_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x95619521652195809180213061203210619891849084 box17503_13_gram1738_run24_eq (box17503_13_gram1738_run32_eq))))

def box17503_13_gram1738 : Tree 11 := .close 35 0x95619521652195809180213061203210619891849084605421936592906295819231403184a054a032a021a095a851a860a850a88694a38193814381a0814081803184a06450
private theorem box17503_13_gram1738_checked : box17503_13_gram1738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1736_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1738_run (by decide +kernel)

def box17503_13_gram1736 : Tree 11 := .split 42 0x9184403154a0431043816571a251403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104031438184a021a0431075a851a850a8a28587a340a1a381a081 1 8 (140125040652363) box17503_13_gram1737 box17503_13_gram1738
private theorem box17503_13_gram1736_checked : box17503_13_gram1736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1732_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1736_run box17503_13_gram1736_left_eq box17503_13_gram1736_right_eq box17503_13_gram1737_checked box17503_13_gram1738_checked

def box17503_13_gram1732 : Tree 11 := .split 5 0x918484a051a440a1a041 8 10 (-14568752610478) box17503_13_gram1733 box17503_13_gram1736
private theorem box17503_13_gram1732_checked : box17503_13_gram1732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1726_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1732_run box17503_13_gram1732_left_eq box17503_13_gram1732_right_eq box17503_13_gram1733_checked box17503_13_gram1736_checked

def box17503_13_gram1726 : Tree 11 := .split 2 0xa0818031 1 10 (138346814106349) box17503_13_gram1727 box17503_13_gram1732
private theorem box17503_13_gram1726_checked : box17503_13_gram1726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1724_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1726_run box17503_13_gram1726_left_eq box17503_13_gram1726_right_eq box17503_13_gram1727_checked box17503_13_gram1732_checked

def box17503_13_gram1724 : Tree 11 := .split 6 0x904184a0918484a140a1a041 1 8 (128102879811978) box17503_13_gram1725 box17503_13_gram1726
private theorem box17503_13_gram1724_checked : box17503_13_gram1724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1714_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1724_run box17503_13_gram1724_left_eq box17503_13_gram1724_right_eq box17503_13_gram1725_checked box17503_13_gram1726_checked

def box17503_13_gram1714 : Tree 11 := .split 2 0xa081a083 1 10 (125969007956762) box17503_13_gram1715 box17503_13_gram1724
theorem box17503_13_gram1714_checked : box17503_13_gram1714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1682_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1714_run box17503_13_gram1714_left_eq box17503_13_gram1714_right_eq box17503_13_gram1715_checked box17503_13_gram1724_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
